(* Strict positivity, as Agda 2.8.0 checks it for a mutual group
   ([Agda.TypeChecking.Positivity]). Every datatype and record completed
   while some declaration of the group is still open joins the group, and
   so does every function created meanwhile that is linked to them by
   mentions. When nothing is open any more,
   [close] builds the occurrence graph of the group. Its nodes are the
   members and their argument positions; an edge says that its source
   occurs in the definition of its target, labelled with how it occurs.
   The label of a walk is the product of its edges, and that of a set of
   walks is their sum. A datatype is rejected when the walks from it back
   to itself are not all strictly positive. The walks from an argument
   position of a member to the member are how that argument occurs; they
   are stored for later groups. Arguments of functions outside any group
   are computed the same way, per strongly connected component of the
   functions, when an occurrence first passes through them. *)

(* The occurrence semiring ([Agda.TypeChecking.Positivity.Occurrence]):
   [plus] combines alternative walks and [times] the edges of a walk. *)
let plus left right =
  match (left, right) with
  | Session.Mixed, _ | _, Session.Mixed -> Session.Mixed
  | Session.Unused, other | other, Session.Unused -> other
  | Session.Just_neg, Session.Just_neg -> Session.Just_neg
  | Session.Just_neg, _ | _, Session.Just_neg -> Session.Mixed
  | Session.Guard_pos, other | other, Session.Guard_pos -> other
  | Session.Strict_pos, other | other, Session.Strict_pos -> other
  | Session.Just_pos, Session.Just_pos -> Session.Just_pos

let times left right =
  match (left, right) with
  | Session.Unused, _ | _, Session.Unused -> Session.Unused
  | Session.Mixed, _ | _, Session.Mixed -> Session.Mixed
  | Session.Just_neg, Session.Just_neg -> Session.Just_pos
  | Session.Just_neg, _ | _, Session.Just_neg -> Session.Just_neg
  | Session.Just_pos, _ | _, Session.Just_pos -> Session.Just_pos
  | Session.Guard_pos, _ | _, Session.Guard_pos -> Session.Guard_pos
  | Session.Strict_pos, Session.Strict_pos -> Session.Strict_pos

(* Not strictly positive: upstream's [o <= JustPos]. *)
let not_strictly_positive = function
  | Session.Mixed | Session.Just_neg | Session.Just_pos -> true
  | Session.Strict_pos | Session.Guard_pos | Session.Unused -> false

(* Where an occurrence stands, for diagnostics: upstream's [Where]. *)
type where_ =
  | Left_of_arrow
  | Def_arg of int * int
  | Under_inf
  | Var_arg of int
  | Meta_arg
  | Con_arg_type of int
  | Con_endpoint of int
  | Ind_arg_type of int
  | Matched
  | Is_index
  | In_def_of of int

(* What a variable of a scanned definition stands for: one of its
   arguments, a value bound in its case tree, which occurs wherever the
   variable does, or nothing that the graph tracks. *)
type entry = Argument of int | Alias of Core.term * entry list * int | Other

(* An edge of the graph. [before] and [after] are upstream's [OccursWhere]
   halves, innermost first: where the occurrence stands before and after
   its target was chosen. [site] is the constructor whose type holds it,
   or -1. *)
type edge = {
  source : int;
  target : int;
  mutable label : Session.occurrence;
  mutable before : where_ list;
  mutable after : where_ list;
  mutable site : int;
}

(* The occurrence graph of one block. Node keys are [(id, -1)] for a
   definition and [(id, i)] for its argument [i]. *)
type graph = {
  members : (int, unit) Hashtbl.t;
  nodes : (int * int, int) Hashtbl.t;
  mutable keys : (int * int) array;
  mutable count : int;
  edges : (int * int, edge) Hashtbl.t;
  infinity : int;
  first_open : int;
}

(* Where the scan stands: the target node, the label so far, the argument
   positions outside the block whose occurrences still multiply it, and the
   trail for diagnostics. The positions are looked up only when something
   occurs under them, so a function is analysed only if an occurrence
   passes through it. *)
type at = {
  target : int;
  known : Session.occurrence;
  unresolved : (int * int) list;
  trail_before : where_ list;
  trail_after : where_ list;
  site : int;
}

let node g key =
  match Hashtbl.find_opt g.nodes key with
  | Some index -> index
  | None ->
      let index = g.count in
      if index = Array.length g.keys then (
        let grown = Array.make (max 16 (2 * index)) (0, 0) in
        Array.blit g.keys 0 grown 0 index;
        g.keys <- grown);
      g.keys.(index) <- key;
      g.count <- index + 1;
      Hashtbl.replace g.nodes key index;
      index

(* Two edges between the same nodes: upstream's [mergeEdges], which keeps
   the trail of the edge that decides the label. *)
let merge edge label before after site =
  let take () =
    edge.label <- label;
    edge.before <- before;
    edge.after <- after;
    edge.site <- site
  in
  match (edge.label, label) with
  | Session.Mixed, _ -> ()
  | _, Session.Mixed -> take ()
  | _, Session.Unused -> ()
  | Session.Unused, _ -> take ()
  | Session.Just_neg, Session.Just_neg -> ()
  | _, Session.Just_neg ->
      take ();
      edge.label <- Session.Mixed
  | Session.Just_neg, _ -> edge.label <- Session.Mixed
  | _, Session.Just_pos -> take ()
  | Session.Just_pos, _ -> ()
  | _, Session.Strict_pos -> take ()
  | Session.Strict_pos, _ -> ()
  | Session.Guard_pos, Session.Guard_pos -> ()

let keep at where_ = { at with trail_after = where_ :: at.trail_after }

let mixed at where_ =
  {
    at with
    known = Session.Mixed;
    unresolved = [];
    trail_after = where_ :: at.trail_after;
  }

let factor at occurrence where_ =
  {
    at with
    known = times at.known occurrence;
    trail_after = where_ :: at.trail_after;
  }

let retarget at target known where_ =
  {
    at with
    target;
    known;
    unresolved = [];
    trail_before = at.trail_after @ at.trail_before;
    trail_after = [ where_ ];
  }

(* A datatype guards its arguments; a record or a function does not. *)
let guarding e id =
  match Session.datatype_of e id with
  | Some { Core.record = false; _ } -> Session.Guard_pos
  | _ -> Session.Strict_pos

let projection_owner e id =
  match Session.Ids.find_opt e.Session.session.fields id with
  | Some (owner, _) -> Some owner
  | None -> None

(* How many arguments a definition's type takes. The written binders are
   counted as they stand; only what follows them is evaluated, in case it
   unfolds to more. *)
let arity e id =
  let core = e.Session.core in
  let rec semantic level value =
    Core.tick core;
    match Core.force core value with
    | Core.VPi (_, _, closure) ->
        semantic (level + 1)
          (Core.instantiate core closure (Core.VRigid (level, [])))
    | _ -> level
  in
  let rec syntactic level env term =
    Core.tick core;
    match term with
    | Core.Pi (_, _, body) ->
        syntactic (level + 1)
          ({ Core.operand_raw = Core.VRigid (level, []) } :: env)
          body
    | _ -> semantic level (Core.eval core env term)
  in
  syntactic 0 [] (Core.global core id).Core.type_

(* A function whose occurrences can be computed, with its case tree: it
   has a definition in scope and is not a projection, whose occurrences
   are fixed. *)
let analysable_function e id =
  let global = Core.global e.Session.core id in
  match global.Core.definition with
  | Core.Function ({ Core.tree = Some tree; _ } as fn)
    when (not global.sealed) && projection_owner e id = None ->
      Some (fn, tree)
  | _ -> None

let analysable e id = Option.is_some (analysable_function e id)

(* The type of constructor [ordinal] to read occurrences from: the type as
   written when the member keeps it, else the stored one. *)
let constructor_type e written ordinal constructor =
  if ordinal < Array.length written then written.(ordinal)
  else (Core.global e.Session.core constructor).Core.type_

(* The definitions [term] mentions. *)
let rec iter_defs (on_def @ local) term =
  match term with
  | Core.Def id -> on_def id
  | Core.Var _ | Core.Con _ | Core.Meta _ | Core.Lit _ | Core.Sort _ -> ()
  | Core.Lam (_, body) -> iter_defs on_def body
  | Core.Pi (_, domain, codomain) ->
      iter_defs on_def domain;
      iter_defs on_def codomain
  | Core.App (fn, a) ->
      iter_defs on_def fn;
      iter_defs on_def a
  | Core.Proj (record, _, _) -> iter_defs on_def record

(* The terms of a function's definition, and the field functions of a
   definition by copatterns. *)
let iter_definition e id (on_term @ local) =
  let rec walk = function
    | Core.Body term -> on_term term
    | Core.Bind rest -> walk rest
    | Core.Bound (term, rest) ->
        on_term term;
        walk rest
    | Core.Split { branches; _ } ->
        Iarray.iter
          (function Some (_, subtree) -> walk subtree | None -> ())
          branches [@nontail]
    | Core.Split_literal { cases; fallback; _ } ->
        Iarray.iter (fun (_, subtree) -> walk subtree) cases;
        walk fallback
    | Core.Unreachable -> ()
    | Core.Copattern { fields; _ } ->
        Iarray.iter
          (fun field -> if field <> Core.erased then on_term (Core.Def field))
          fields [@nontail]
  in
  match analysable_function e id with
  | Some (_, tree) -> walk tree [@nontail]
  | None -> ()

(* A saturated INLINE clause that only applies its final two variables
   exposes the caller's function and operand. Earlier parameters cannot
   occur in this body. Both orders preserve trailing applications, and
   each step removes a call without duplicating either term. *)
let rec forwarded_application core tree terms =
  Core.tick core;
  match (tree, terms) with
  | ( Core.Bind (Core.Bind (Core.Body (Core.App (Core.Var 1, Core.Var 0)))),
      fn :: arg :: rest )
  | ( Core.Bind (Core.Bind (Core.Body (Core.App (Core.Var 0, Core.Var 1)))),
      arg :: fn :: rest ) ->
      Some (Core.spine_view (arg :: rest) fn)
  | Core.Bind tree, _ :: rest -> forwarded_application core tree rest
  | _ -> None

let rec constructor_head = function
  | Core.App (fn, _) -> constructor_head fn
  | Core.Con _ -> true
  | _ -> false

(* Agda's CompiledClause.Match returns a lambda for an underapplied
   Done clause. A predicate partially applied to a record can use its
   projections at different polarities. Normalise under the remaining binders
   before scanning a constructor type. Never cross a split or unfold a
   definition from the open block, including a signature introduced
   before the first datatype that is absent from the dependency graph. *)
let missing_clause_binders e g head args =
  let rec remaining count tree args =
    Core.tick e.Session.core;
    match (tree, args) with
    | Core.Bind tree, _ :: rest -> remaining count tree rest
    | Core.Bind (Core.Body _), [] -> count + 1
    | Core.Bind tree, [] -> remaining (count + 1) tree []
    | _ -> 0
  in
  match head with
  | Core.Def id
    when id >= 0 && id < g.first_open
         && List.exists constructor_head args
         && Core.rewrite_rules_for e.core id = [] -> (
      match analysable_function e id with
      | Some ({ Core.builtin = None; _ }, tree) -> remaining 0 tree args
      | _ -> 0)
  | _ -> 0

(* How argument [i] of [id] occurs in it, for a definition outside the
   block being scanned. Like upstream, a projection keeps its record value
   strictly positive, and anything without known occurrences, such as a postulate or an abstract definition
   outside its scope, uses them in arbitrary ways. *)
let rec argument_occurrence e id i =
  let global = Core.global e.Session.core id in
  if global.Core.sealed then Session.Mixed
  else if global.definition = Core.Primitive Core.Path_apply then
    (* Agda's IApply carries the endpoints and the coordinate, but no
       level or family. The path itself is the head of the application. *)
    match i with
    | 0 | 1 -> Session.Unused
    | 4 -> Session.Strict_pos
    | _ -> Session.Mixed
  else if
    match global.definition with
    | Core.Primitive (Core.Kan (Core.Homogeneous_composition, _)) ->
        i = 1 || i = 3 || i = 4
    | _ -> false
  then Session.Strict_pos
  else if projection_owner e id <> None then
    if i = 0 then Session.Strict_pos else Session.Mixed
  else
    let stored () = Session.Ids.find_opt e.session.occurrences id in
    let occurrences =
      match stored () with
      | Some occurrences -> Some occurrences
      | None when analysable e id ->
          analyse e id;
          stored ()
      | None -> None
    in
    match occurrences with
    | Some occurrences when i < Array.length occurrences -> occurrences.(i)
    | _ -> Session.Mixed

and resolve e at =
  List.fold_left
    (fun occurrence (id, i) ->
      match occurrence with
      | Session.Unused -> Session.Unused
      | _ -> times occurrence (argument_occurrence e id i))
    at.known at.unresolved

and emit e g source at =
  match resolve e at with
  | Session.Unused -> ()
  | label -> (
      let key = (source, at.target) in
      match Hashtbl.find_opt g.edges key with
      | Some edge -> merge edge label at.trail_before at.trail_after at.site
      | None ->
          Hashtbl.replace g.edges key
            {
              source;
              target = at.target;
              label;
              before = at.trail_before;
              after = at.trail_after;
              site = at.site;
            })

(* The occurrences in [term], a part of the definition of [owner], under
   the variables [ctx] of which there are [size]. *)
and scan e g owner ctx size at term =
  Core.tick e.Session.core;
  match term with
  | Core.Pi (_, domain, codomain) ->
      scan e g owner ctx size (factor at Session.Just_neg Left_of_arrow) domain;
      scan e g owner (Other :: ctx) (size + 1) at codomain
  | Core.Lam (_, body) -> scan e g owner (Other :: ctx) (size + 1) at body
  | Core.Sort _ | Core.Lit _ -> ()
  | Core.App
      ( Core.App
          ( Core.App
              (Core.App (Core.App (Core.App (Core.Def id, _), _), left), right),
            path ),
        point )
    when (Core.global e.core id).Core.definition
         = Core.Primitive Core.Path_apply
         && constructor_head path ->
      (* Agda represents this as IApply on the constructor. The hidden
         level and family annotate the elimination. Inspect the constructor
         arguments, both endpoints and the interval at the current polarity. *)
      scan e g owner ctx size at path;
      scan e g owner ctx size at left;
      scan e g owner ctx size at right;
      scan e g owner ctx size at point
  | Core.Var _ | Core.Def _ | Core.Con _ | Core.Meta _ | Core.App _
  | Core.Proj _ ->
      let head, arguments = Core.spine_view [] term in
      let missing =
        if at.site < 0 then 0 else missing_clause_binders e g head arguments
      in
      if missing > 0 then (
        let depth = Core.depth e.core in
        Core.enter e.core;
        Fun.protect
          ~finally:(fun () -> Core.restore_depth e.core depth)
          (fun () ->
            let env =
              List.init size (fun i ->
                  Core.tick e.core;
                  { Core.operand_raw = Core.VRigid (size - i - 1, []) })
            in
            (* Supply the whole suffix at once so the evaluator never
               replays a growing prefix of the same stuck application. *)
            let rest =
              List.init (missing - 1) (fun i ->
                  Core.enter e.core;
                  Core.VRigid (size + i + 1, []))
            in
            let body =
              Core.eval_application e.core env term
                (Core.VRigid (size, []))
                rest
            in
            let ctx =
              List.fold_left (fun ctx _ -> Other :: ctx) (Other :: ctx) rest
            in
            let level = size + missing in
            scan e g owner ctx level at (Core.quote e.core level body)))
      else spine e g owner ctx size at head arguments []

and occur e g owner at = function
  | Argument position -> emit e g (node g (owner, position)) at
  | Alias (term, ctx, size) -> scan e g owner ctx size at term
  | Other -> ()

and argument e g owner ctx size at = function
  | `Term term -> scan e g owner ctx size at term
  | `Entry entry -> occur e g owner at entry

(* [head] applied to the written [terms] and then to the arguments [extra]
   that eta-expansion added. *)
and spine e g owner ctx size at head terms extra =
  let expanded =
    match (head, terms) with
    | Core.Def id, _ :: _ :: _
      when Session.Ids.mem e.Session.session.inline id
           && (not (Hashtbl.mem g.members id))
           && Core.rewrite_rules_for e.core id = [] ->
        Option.bind (analysable_function e id) (fun (_, tree) ->
            forwarded_application e.core tree terms)
    | _ -> None
  in
  match expanded with
  | Some (Core.Lam (_, Core.App ((Core.Def _ as fn), Core.Var 0)), terms) ->
      (* In [fun x -> F x], the global F cannot capture x. Forward the
         operand once, retaining any trailing arguments. Charge the lambda,
         application and variable that the ordinary scan would visit. *)
      Core.charge e.core 3;
      spine e g owner ctx size at fn terms extra
  | Some (Core.Lam (_, body), [ (Core.Def id as operand) ])
    when extra = [] && id >= 0
         &&
         match (Core.global e.core id).Core.definition with
         | Core.Datatype { parameters = 0; indices = 0; _ } -> true
         | _ -> false ->
      (* A nullary datatype is a closed leaf. Follow it at each use of the
         binder without copying a term or unfolding a mutual definition. *)
      Core.tick e.core;
      scan e g owner (Alias (operand, [], 0) :: ctx) (size + 1) at body
  | Some (head, terms) -> spine e g owner ctx size at head terms extra
  | None -> ordinary_spine e g owner ctx size at head terms extra

and ordinary_spine e g owner ctx size at head terms extra =
  let arguments =
    List.map (fun a -> `Term a) terms @ List.map (fun a -> `Entry a) extra
  in
  let arguments_at f =
    List.iteri (fun i a -> argument e g owner ctx size (f i) a) arguments
  in
  match head with
  | Core.Var index ->
      Option.iter (occur e g owner at) (List.nth_opt ctx index);
      arguments_at (fun i -> mixed at (Var_arg i))
  | Core.Con _ -> arguments_at (fun _ -> at)
  | Core.Meta meta when Core.meta_solved e.Session.core meta ->
      (* Upstream instantiates metavariables before it computes occurrences. *)
      let applied = List.fold_left (fun fn a -> Core.App (fn, a)) head terms in
      let head, terms =
        Core.spine_view [] (Core.instantiate_solved e.core size applied)
      in
      spine e g owner ctx size at head terms extra
  | Core.Meta _ -> arguments_at (fun _ -> mixed at Meta_arg)
  | Core.Proj (record, _, projection) ->
      definition e g owner ctx size at projection (`Term record :: arguments)
  | Core.Def id
    when id >= 0
         &&
         match ((Core.global e.core id).Core.definition, terms) with
         | ( Core.Primitive (Core.Partial_union _),
             [ Core.Def level; _; _; Core.Lam _; Core.Lam _; _ ] ) ->
             level = Core.erased
         | _ -> false ->
      (* A checked system stores the result family solely for kernel
         replay. Its two clause bodies retain their enclosing polarity.
         A user-written primPOr has a real level and ordinary argument
         occurrences. *)
      List.iteri
        (fun i a ->
          match i with
          | 0 | 3 -> ()
          | 4 | 5 -> argument e g owner ctx size at a
          | _ -> argument e g owner ctx size (mixed at (Def_arg (id, i))) a)
        arguments
  | Core.Def id -> (
      match projection_owner e id with
      | Some owner_record ->
          (* Upstream applies a projection to its record value only. *)
          let parameters =
            (Option.get (Session.datatype_of e owner_record)).Core.parameters
          in
          let rec drop count = function
            | _ :: rest when count > 0 -> drop (count - 1) rest
            | rest -> rest
          in
          definition e g owner ctx size at id (drop parameters arguments)
      | None ->
          if Hashtbl.mem g.members id then emit e g (node g (id, -1)) at;
          definition e g owner ctx size at id arguments)
  | Core.Lam _ | Core.Pi _ | Core.Sort _ | Core.Lit _ | Core.App _ ->
      scan e g owner ctx size at head;
      arguments_at (fun i -> mixed at (Var_arg i))

(* The arguments of [id] applied in the definition of [owner]. *)
and definition e g owner ctx size at id arguments =
  let member = Hashtbl.mem g.members id in
  let guard = guarding e id in
  List.iteri
    (fun i a ->
      let at =
        if id = g.infinity && i = 1 then factor at Session.Guard_pos Under_inf
        else if member then retarget at (node g (id, i)) guard (Def_arg (id, i))
        else
          let at = factor at guard (Def_arg (id, i)) in
          { at with unresolved = (id, i) :: at.unresolved }
      in
      argument e g owner ctx size at a)
    arguments

(* The fields of a constructor after its datatype parameters, as de Bruijn
   domains in order, and its target, in normal form: upstream normalises
   the constructor telescope before it computes occurrences, so a field
   [Sel true D] is [D], and solved metavariables are replaced by their
   solutions. [type_] is the closed type to read, as [written] gives it. *)
and telescope e g constructor type_ =
  let info = Session.constructor_of e constructor in
  let rec skip count term =
    if count = 0 then term
    else
      match term with
      | Core.Pi (_, _, body) -> skip (count - 1) body
      | _ -> raise (Core.Internal "constructor parameter telescope")
  in
  let rec each remaining term acc =
    if remaining = 0 then (List.rev acc, term)
    else
      match term with
      | Core.Pi (_, domain, rest) -> each (remaining - 1) rest (domain :: acc)
      | _ -> raise (Core.Internal "constructor field telescope")
  in
  (* A field indexed by a closed record builder over levels cannot hide
     a recursive occurrence in that builder: the definition predates the
     open block and the only arguments are variables. Keep this application
     compact while normalising every other index and the rest of the type. *)
  let compact domain level env =
    match Core.spine_view [] domain with
    | Core.Def head, args when head >= 0 && head < g.first_open -> (
        match Core.observed e.core (Core.eval e.core env domain) with
        | Core.VDef (id, spine)
          when head = id
               && List.length args = List.length spine
               && List.exists
                    (function
                      | Core.EApp { Core.operand_raw = Core.VCon (_, _ :: _) }
                        ->
                          true
                      | _ -> false)
                    spine ->
            let preserve arg =
              match Core.spine_view [] arg with
              | Core.Def fn, xs when fn >= 0 && fn < g.first_open ->
                  List.for_all (function Core.Var _ -> true | _ -> false) xs
              | _ -> false
            in
            Some
              (List.fold_left
                 (fun fn arg ->
                   Core.tick e.core;
                   Core.App
                     ( fn,
                       if preserve arg then arg
                       else Core.quote e.core level (Core.eval e.core env arg)
                     ))
                 (Core.Def head) args)
        | _ -> None)
    | _ -> None
  in
  let rec first level env term =
    match term with
    | Core.Pi (_, domain, body) -> (
        Core.tick e.core;
        let env' = { Core.operand_raw = Core.VRigid (level, []) } :: env in
        if level = info.parameters then
          Option.map
            (fun field ->
              each (info.fields - 1)
                (Core.quote e.core (level + 1) (Core.eval e.core env' body))
                [ field ])
            (compact domain level env)
        else
          match Core.eval e.core env domain with
          | Core.VDef (id, []) when id = Core.level_type ->
              first (level + 1) env' body
          | _ -> None)
    | _ -> None
  in
  let fields =
    match Session.datatype_of e info.datatype with
    | Some { Core.record = true; _ }
      when info.fields > 0
           && e.core.operand_capture = None
           && not (Core.rewriting_active e.core) ->
        first 0 [] type_
    | _ -> None
  in
  match fields with
  | Some result -> result
  | None ->
      each info.Core.fields
        (skip info.parameters (Core.quote e.core 0 (Core.eval e.core [] type_)))
        []

(* The type of the first index of datatype [id]: [Size], [Size< j], or
   something else, as upstream's [isSizeType] tells them apart. *)
and first_index e id (info : Core.datatype) =
  let core = e.Session.core in
  let is name head = Session.builtin e name = Some head in
  let rec first level value =
    match Core.force core value with
    | Core.VPi (_, domain, _) when level = info.Core.parameters -> (
        match Core.force core domain with
        | Core.VDef (head, []) when is "SIZE" head -> `Size
        | Core.VDef (head, [ _ ]) when is "SIZELT" head -> `Bounded
        | _ -> `Other)
    | Core.VPi (_, _, closure) ->
        first (level + 1)
          (Core.instantiate core closure (Core.VRigid (level, [])))
    | _ -> `Other
  in
  if info.indices = 0 then `Other
  else first 0 (Core.global core id).Core.type_value

(* Upstream's [sizeIndex]: a first index of a size type counts as a
   parameter. *)
and size_index e id info =
  match first_index e id info with `Size | `Bounded -> 1 | `Other -> 0

(* The edges from the definition of datatype or record [id]. As upstream
   does, a sized index is a parameter: it occurs in the definition, and the
   first field of each constructor stands for it, unscanned. *)
and scan_datatype e g id (info : Core.datatype) written =
  let at =
    {
      target = node g (id, -1);
      known = guarding e id;
      unresolved = [];
      trail_before = [];
      trail_after = [ In_def_of id ];
      site = -1;
    }
  in
  let parameters = info.Core.parameters in
  let sized = size_index e id info in
  let count = parameters + sized in
  for i = parameters to count - 1 do
    emit e g (node g (id, i)) at
  done;
  for i = count to parameters + info.indices - 1 do
    emit e g (node g (id, i)) (mixed at Is_index)
  done;
  let initial = List.init parameters (fun k -> Argument (parameters - 1 - k)) in
  (* In cubical-compatible modules Agda also checks the generated index
     transport constructor. Its index paths use the datatype's index
     domains as fields, even when no written field mentions a parameter.
     The endpoint applications of the datatype add only the already-known
     index occurrences and a strictly positive recursive occurrence. *)
  (if info.indices > 0 && Options.cubical_compatible e.Session.options then
     let rec indices ctx size type_ =
       if size < parameters + info.indices then (
         Core.tick e.core;
         match Core.force e.core type_ with
         | Core.VPi (_, domain, closure) ->
             let ctx =
               if size < parameters then ctx
               else (
                 scan e g id ctx size at (Core.quote e.core size domain);
                 Other :: ctx)
             in
             indices ctx (size + 1)
               (Core.instantiate e.core closure (Core.VRigid (size, [])))
         | _ -> raise (Core.Internal "datatype index telescope"))
     in
     indices initial 0 (Core.global e.core id).Core.type_value);
  Array.iteri
    (fun ordinal constructor ->
      let at = { at with site = constructor } in
      let fields_at =
        if info.record then at else keep at (Con_arg_type constructor)
      in
      let domains, target =
        telescope e g constructor
          (constructor_type e written ordinal constructor)
      in
      let ctx, size =
        List.fold_left
          (fun (ctx, size) domain ->
            if size < count then (Argument size :: ctx, size + 1)
            else (
              scan e g id ctx size fields_at domain;
              (Other :: ctx, size + 1)))
          (initial, parameters) domains
      in
      match target with
      | Core.App
          ( Core.App (Core.App (Core.App (Core.Def path, _), family), left),
            right )
        when path <> id && Session.builtin e "PATHP" = Some path ->
          (* Path indices are fixed fields or projections and applications
             of earlier parameters to those fields. Their domains were
             scanned above. Inspect both endpoints in that context. *)
          (* A function-valued line introduces a field after its interval.
             Open even a named family before checking this field, just as
             the constructor target check does. *)
          let env =
            List.init size (fun i ->
                { Core.operand_raw = Core.VRigid (size - i - 1, []) })
          in
          let carrier =
            Core.apply e.core
              (Core.eval e.core env family)
              (Core.VRigid (size, []))
          in
          (match Core.force e.core carrier with
          | Core.VPi (_, domain, _) ->
              scan e g id (Other :: ctx) (size + 1) fields_at
                (Core.quote e.core (size + 1) domain)
          | _ -> ());
          let endpoint = keep at (Con_endpoint constructor) in
          scan e g id ctx size endpoint left;
          scan e g id ctx size endpoint right
      | _ when info.indices > 0 ->
          let _, arguments = Core.spine_view [] target in
          List.iteri
            (fun i index ->
              if i >= count then
                scan e g id ctx size (mixed at (Ind_arg_type constructor)) index)
            arguments
      | _ -> ())
    info.constructors

(* The edges from the definition of function [id], a clause at a time as
   its case tree holds them. Like upstream, which expands every clause to
   the arity of the type, a body that is a function takes the remaining
   arguments. *)
and scan_function e g id tree =
  let at =
    {
      target = node g (id, -1);
      known = Session.Strict_pos;
      unresolved = [];
      trail_before = [];
      trail_after = [ In_def_of id ];
      site = -1;
    }
  in
  let arity = arity e id in
  (* A split variable stands for the argument it came from. *)
  let split_entry ctx size slot =
    match List.nth_opt ctx (size - 1 - slot) with
    | Some (Argument _ as entry) -> entry
    | _ -> Other
  in
  let matched ctx size slot =
    occur e g id (mixed at Matched) (split_entry ctx size slot)
  in
  let rec body ctx size bound term =
    match term with
    | Core.Lam (_, rest) when bound < arity ->
        body (Argument bound :: ctx) (size + 1) (bound + 1) rest
    | _ ->
        let head, arguments = Core.spine_view [] term in
        let extra =
          List.init (max 0 (arity - bound)) (fun k -> Argument (bound + k))
        in
        spine e g id ctx size at head arguments extra
  in
  let rec walk ctx size bound tree =
    Core.tick e.Session.core;
    match tree with
    | Core.Body term -> body ctx size bound term
    | Core.Bind rest -> walk (Argument bound :: ctx) (size + 1) (bound + 1) rest
    | Core.Bound (term, rest) ->
        walk (Alias (term, ctx, size) :: ctx) (size + 1) bound rest
    | Core.Split { slot; data; branches; _ } ->
        (* Matching on an eta record is not a proper match. *)
        if not (Core.eta_record e.core data) then matched ctx size slot;
        let field = split_entry ctx size slot in
        Iarray.iter
          (function
            | Some (count, subtree) ->
                walk
                  (List.init count (fun _ -> field) @ ctx)
                  (size + count) bound subtree
            | None -> ())
          branches
    | Core.Split_literal { slot; cases; fallback } ->
        matched ctx size slot;
        Iarray.iter (fun (_, subtree) -> walk ctx size bound subtree) cases;
        walk ctx size bound fallback
    | Core.Unreachable -> ()
    | Core.Copattern { fields; _ } ->
        (* Each field function takes the same arguments. *)
        let arguments = List.init bound (fun k -> Argument k) in
        Iarray.iter
          (fun field ->
            if field <> Core.erased then
              spine e g id ctx size at (Core.Def field) [] arguments)
          fields
  in
  walk [] 0 0 tree

(* Agda's [isCoinductiveProjection] asks whether a field, after dropping
   the parameters and record argument, mentions a definition in the
   record's cyclic component. The backward search has already marked
   every node that can reach the record. Following outgoing edges within
   that set gives precisely its component. Keep only the field verdicts. *)
and mark_guarding_projections e g id goal outgoing value queue =
  let component = Hashtbl.create 8 in
  let enqueue v =
    if value.(v) <> Session.Unused && not (Hashtbl.mem component v) then (
      Hashtbl.add component v ();
      Queue.add v queue)
  in
  enqueue goal;
  while not (Queue.is_empty queue) do
    let v = Queue.pop queue in
    List.iter
      (fun (edge : edge) ->
        Core.tick e.Session.core;
        if edge.label <> Session.Unused then enqueue edge.target)
      outgoing.(v)
  done;
  let rec drop count = function
    | Core.Pi (_, _, body) when count > 0 -> drop (count - 1) body
    | term -> term
  in
  let info = Option.get (Session.datatype_of e id) in
  Array.iter
    (fun projection ->
      let field = (Core.global e.core projection).Core.type_ in
      iter_defs
        (fun other ->
          Core.tick e.core;
          match Hashtbl.find_opt g.nodes (other, -1) with
          | Some v when Hashtbl.mem component v ->
              Session.Ids.replace e.session.guarding_projections projection ()
          | _ -> ())
        (drop (info.Core.parameters + 1) field))
    info.projections

(* How each argument of each target occurs in it: the sum over the walks
   from the argument's node to the target's node. A backward search from
   each target labels the nodes with walks to the target; a label only
   grows, and each can grow four times. Also the walks from every target
   back to itself. The labels live in one array, and each search resets
   only the nodes it reached, so a search costs what it reaches. *)
and closure e g targets =
  let count = g.count in
  let incoming = Array.make count [] and outgoing = Array.make count [] in
  Hashtbl.iter
    (fun _ (edge : edge) ->
      incoming.(edge.target) <- edge :: incoming.(edge.target);
      outgoing.(edge.source) <- edge :: outgoing.(edge.source))
    g.edges;
  let value = Array.make count Session.Unused in
  let queue = Queue.create () in
  List.map
    (fun (id, arity) ->
      let goal = Hashtbl.find g.nodes (id, -1) in
      let reached = ref [ goal ] in
      value.(goal) <- Session.Strict_pos;
      Queue.add goal queue;
      while not (Queue.is_empty queue) do
        let w = Queue.pop queue in
        List.iter
          (fun (edge : edge) ->
            Core.tick e.Session.core;
            let v = edge.source in
            let candidate = plus value.(v) (times edge.label value.(w)) in
            if candidate <> value.(v) then (
              if value.(v) = Session.Unused then reached := v :: !reached;
              value.(v) <- candidate;
              Queue.add v queue))
          incoming.(w)
      done;
      let occurrences =
        Array.init arity (fun i ->
            match Hashtbl.find_opt g.nodes (id, i) with
            | Some index -> value.(index)
            | None -> Session.Unused)
      in
      let loop =
        List.fold_left
          (fun loop (edge : edge) ->
            plus loop (times edge.label value.(edge.target)))
          Session.Unused outgoing.(goal)
      in
      if loop <> Session.Unused && Session.Ids.mem e.session.coinductive id then
        mark_guarding_projections e g id goal outgoing value queue;
      List.iter (fun v -> value.(v) <- Session.Unused) !reached;
      (id, occurrences, loop))
    targets

(* Build the graph of the functions [members], which form a strongly
   connected component of the functions they mention, and store the
   occurrences of their arguments. *)
and solve e members =
  let g = graph e members in
  List.iter
    (fun id ->
      Option.iter
        (fun (_, tree) -> scan_function e g id tree)
        (analysable_function e id))
    members;
  List.iter
    (fun (id, occurrences, _) ->
      Session.Ids.replace e.Session.session.occurrences id occurrences)
    (closure e g (List.map (fun id -> (id, arity e id)) members))

and graph ?(first_open = 0) e members =
  let table = Hashtbl.create 16 in
  List.iter (fun id -> Hashtbl.replace table id ()) members;
  {
    members = table;
    first_open;
    nodes = Hashtbl.create 64;
    keys = [||];
    count = 0;
    edges = Hashtbl.create 64;
    infinity =
      (match Session.builtin e "INFINITY" with Some id -> id | None -> -1);
  }

(* The functions an analysable function mentions whose occurrences are
   still to be computed. *)
and dependencies e id =
  let found = Hashtbl.create 8 in
  iter_definition e id
    (iter_defs (fun other ->
         if
           (not (Hashtbl.mem found other))
           && (not (Session.Ids.mem e.Session.session.occurrences other))
           && analysable e other
         then Hashtbl.replace found other ()));
  Hashtbl.fold (fun other () acc -> other :: acc) found []

(* Compute the occurrences of analysable function [root] and of the
   functions it depends on, a strongly connected component at a time in
   dependency order, by Tarjan's algorithm with an explicit stack. *)
and analyse e root =
  let index = Hashtbl.create 16 and low = Hashtbl.create 16 in
  let on_stack = Hashtbl.create 16 in
  let stack = ref [] and counter = ref 0 in
  let visit id frames =
    Core.tick e.Session.core;
    Hashtbl.replace index id !counter;
    Hashtbl.replace low id !counter;
    incr counter;
    stack := id :: !stack;
    Hashtbl.replace on_stack id ();
    (id, dependencies e id) :: frames
  in
  let lower id value =
    if value < Hashtbl.find low id then Hashtbl.replace low id value
  in
  let rec run = function
    | [] -> ()
    | (id, next :: rest) :: frames ->
        let frames = (id, rest) :: frames in
        if not (Hashtbl.mem index next) then run (visit next frames)
        else (
          if Hashtbl.mem on_stack next then lower id (Hashtbl.find index next);
          run frames)
    | (id, []) :: frames ->
        (if Hashtbl.find low id = Hashtbl.find index id then
           let rec pop acc =
             match !stack with
             | member :: rest ->
                 stack := rest;
                 Hashtbl.remove on_stack member;
                 if member = id then member :: acc else pop (member :: acc)
             | [] -> acc
           in
           solve e (pop []));
        (match frames with
        | (parent, _) :: _ -> lower parent (Hashtbl.find low id)
        | [] -> ());
        run frames
  in
  run (visit root [])

let name e id = Core.short_name (Core.global e.Session.core id).Core.name

(* The occurrences a POLARITY pragma declares for postulate [id], after the
   [prefix] arguments of the enclosing context, which upstream's [abstract]
   makes [Mixed]. Upstream warns about polarities beyond the arguments of
   the type and keeps them; no occurrence reads them. *)
let declare_polarities e token id ~prefix occurrences =
  let given = List.length occurrences in
  let arguments = arity e id - prefix in
  if given > arguments then
    Session.warn e token TooManyPolarities
      (string_of_int (given - arguments)
      ^ " too many polarities given in the POLARITY pragma for " ^ name e id);
  Session.Ids.replace e.Session.session.occurrences id
    (Array.append (Array.make prefix Session.Mixed) (Array.of_list occurrences))

let nth = function
  | 0 -> "first"
  | 1 -> "second"
  | 2 -> "third"
  | n -> string_of_int (n + 1) ^ "th"

let describe e = function
  | Left_of_arrow -> "to the left of an arrow"
  | Def_arg (id, i) -> "in the " ^ nth i ^ " argument of " ^ name e id
  | Under_inf -> "under ∞"
  | Var_arg i ->
      "in an argument of a bound variable at position " ^ string_of_int i
      ^ " which uses its argument with polarity *"
  | Meta_arg -> "in an argument of a metavariable"
  | Con_arg_type c -> "in the type of the constructor " ^ name e c
  | Con_endpoint c ->
      "in an endpoint of the target of the higher constructor " ^ name e c
  | Ind_arg_type c ->
      "in an index of the target type of the constructor " ^ name e c
  | Matched -> "as matched against"
  | Is_index -> "as an index"
  | In_def_of id -> "in the definition of " ^ name e id

(* Upstream shows one arrow of a trail: the outermost after the target was
   chosen, and none before. Trails here are innermost first. *)
let without_arrows trail = List.filter (fun w -> w <> Left_of_arrow) trail

let outermost_arrow trail =
  let rec go = function
    | [] -> ([], false)
    | w :: rest ->
        let rest, seen = go rest in
        if w = Left_of_arrow then
          if seen then (rest, true) else (w :: rest, true)
        else (w :: rest, seen)
  in
  fst (go trail)

(* One edge of the reported walk: the verb that introduces it and its
   text. *)
let describe_edge e edge =
  let after = outermost_arrow edge.after in
  let verb, text =
    match List.rev after with
    | [ In_def_of id; Is_index ] -> ("is", "an index of " ^ name e id)
    | _ -> ("occurs", String.concat " " (List.map (describe e) after))
  in
  match without_arrows edge.before with
  | [] -> (verb, text)
  | before ->
      ( verb,
        text ^ " (" ^ String.concat " " (List.map (describe e) before) ^ ")" )

(* A shortest walk from [goal] back to itself through an edge that is not
   strictly positive, as upstream's [productOfEdgesInBoundedWalk]. *)
let reason g goal =
  let count = g.count in
  let outgoing = Array.make count [] and incoming = Array.make count [] in
  let edges =
    Hashtbl.fold (fun _ (edge : edge) acc -> edge :: acc) g.edges []
    |> List.sort (fun a b ->
           compare
             (g.keys.(a.source), g.keys.(a.target))
             (g.keys.(b.source), g.keys.(b.target)))
  in
  List.iter
    (fun (edge : edge) ->
      outgoing.(edge.source) <- edge :: outgoing.(edge.source);
      incoming.(edge.target) <- edge :: incoming.(edge.target))
    (List.rev edges);
  (* Breadth-first distances and the edge that reaches each node first. *)
  let search start next endpoint =
    let distance = Array.make count (-1) and via = Array.make count None in
    let queue = Queue.create () in
    distance.(start) <- 0;
    Queue.add start queue;
    while not (Queue.is_empty queue) do
      let w = Queue.pop queue in
      List.iter
        (fun (edge : edge) ->
          let v = endpoint edge in
          if distance.(v) < 0 then (
            distance.(v) <- distance.(w) + 1;
            via.(v) <- Some edge;
            Queue.add v queue))
        next.(w)
    done;
    (distance, via)
  in
  let from_goal, forward =
    search goal outgoing (fun (edge : edge) -> edge.target)
  in
  let to_goal, backward =
    search goal incoming (fun (edge : edge) -> edge.source)
  in
  let best =
    List.fold_left
      (fun best (edge : edge) ->
        if
          not_strictly_positive edge.label
          && from_goal.(edge.source) >= 0
          && to_goal.(edge.target) >= 0
        then
          let length = from_goal.(edge.source) + to_goal.(edge.target) in
          match best with
          | Some (shortest, _) when shortest <= length -> best
          | _ -> Some (length, edge)
        else best)
      None edges
  in
  match best with
  | None -> raise (Core.Internal "positivity walk")
  | Some (_, wrong) ->
      let rec into node acc =
        if node = goal then acc
        else
          match forward.(node) with
          | Some edge -> into edge.source (edge :: acc)
          | None -> raise (Core.Internal "positivity walk")
      in
      let rec out_of node acc =
        if node = goal then List.rev acc
        else
          match backward.(node) with
          | Some edge -> out_of edge.target (edge :: acc)
          | None -> raise (Core.Internal "positivity walk")
      in
      let walk = into wrong.source [] @ (wrong :: out_of wrong.target []) in
      (* Consecutive edges with the same trail read as one. *)
      let rec unique = function
        | a :: (b :: _ as rest) when a.after = b.after ->
            unique (a :: List.tl rest)
        | a :: rest -> a :: unique rest
        | [] -> []
      in
      (wrong, unique walk)

let inline_let e id =
  Session.Ids.find_opt e.Session.session.let_values id = Some Session.Inline_let

(* Record the completed datatype [id] in the open mutual group. [token]
   locates its definition and [origins] the type of each constructor for
   diagnostics. A record declared without [inductive] must not be
   recursive. [written] holds each constructor's closed type as elaboration
   produced it, before evaluation unfolded the functions in it, and the
   first global its elaboration created. Upstream keeps that type and
   normalises its fields without unfolding the functions of the block. A
   field that is a [Pi] only after unfolding, and the target, are read
   from the stored type, as upstream's [telView] reduces to expose them. So
   is a field with a local definition other than a simple let, and a
   field that mentions nothing created since the group opened. Keep a
   simple let in the written type so that it unfolds only after the
   functions of the block have become opaque. *)
let complete ?(inductive = true) ?(eta_policy = Session.Fixed_eta)
    ?(written = [||]) e token origins id =
  let info = Option.get (Session.datatype_of e id) in
  let combine ordinal (written, locals) =
    let constructor = info.Core.constructors.(ordinal) in
    (* Only a definition created since the group opened can be one of
       its functions; anything older unfolds in either type. Reading the
       stored domain otherwise saves normalising the written one. *)
    let start = e.Session.positivity_start in
    (* If the only globals since [start] are this datatype and its
       preceding constructors, no let can hide a mutual function.
       Reuse the stored substitution in that case. *)
    let standalone = id = start && locals = id + 1 + ordinal in
    let group = ref false and local = ref false in
    let written_matters term =
      group := false;
      local := false;
      iter_defs
        (fun other ->
          if other >= locals && (standalone || not (inline_let e other)) then
            local := true
          else if other >= start then group := true)
        term;
      !group && not !local
    in
    let rec go remaining written stored =
      if remaining = 0 then stored
      else
        match (written, stored) with
        | Core.Pi (binder, domain, written), Core.Pi (_, stored_domain, stored)
          ->
            let domain =
              if written_matters domain then domain else stored_domain
            in
            Core.Pi (binder, domain, go (remaining - 1) written stored)
        | _ -> stored
    in
    go
      (info.parameters + (Session.constructor_of e constructor).Core.fields)
      written (Core.global e.core constructor).Core.type_
  in
  e.positivity_group <-
    {
      Session.member = id;
      Session.member_token = token;
      Session.origins;
      Session.inductive;
      Session.eta_policy;
      Session.written = Array.mapi combine written;
    }
    :: e.positivity_group

(* Upstream's [sizePolarity] runs after the positivity check. When the
   first index of a datatype is [Size] and every constructor passes its
   check, the index is covariant, and as a side effect its occurrence
   becomes [JustPos] for later groups and those of the later indices are
   forgotten. *)
let sized_occurrences e id (info : Core.datatype) occurrences =
  let parameters = info.Core.parameters in
  if Sizes.active e && first_index e id info = `Size then
    let polarities = Sizes.polarities e id in
    if
      parameters < Array.length polarities
      && polarities.(parameters) = Session.Covariant
    then
      Session.Ids.replace e.Session.session.occurrences id
        (Array.mapi
           (fun i occurrence ->
             if i < parameters then occurrence
             else if i = parameters then Session.Just_pos
             else Session.Mixed)
           occurrences)

let check_group e start group =
  let core = e.Session.core in
  let limit = Core.global_count core in
  let group =
    List.sort (fun a b -> compare a.Session.member b.Session.member) group
  in
  let datatypes = List.map (fun member -> member.Session.member) group in
  let entry id = List.find (fun member -> member.Session.member = id) group in
  (* The functions of the group that can lie on a walk through one of its
     datatypes: those linked to a datatype by mentions in either direction.
     A completed declaration outside the block has already advanced
     [start]. A signature in the block can precede the first datatype
     without mentioning it. Its argument nodes still carry occurrences
     from the datatype back to itself. *)
  let first = List.hd datatypes in
  let window =
    List.filter (analysable e) (List.init (limit - start) (fun k -> start + k))
  in
  let mentioned =
    List.map
      (fun id ->
        let found = ref [] in
        iter_definition e id (iter_defs (fun other -> found := other :: !found));
        (id, !found))
      window
  in
  let candidate = Hashtbl.create 16 in
  List.iter (fun id -> Hashtbl.replace candidate id ()) datatypes;
  List.iter
    (fun (id, found) ->
      (* Module copies and lifted lets may also have been created before
         the first header. Keep them transparent unless they mention a
         definition from that header onwards. *)
      if
        id > first
        || Session.copied_from e.session id < 0
           && not (Session.Ids.mem e.session.let_values id)
        || List.exists (fun other -> other >= first) found
      then Hashtbl.replace candidate id ())
    mentioned;
  let linked = Hashtbl.create 16 in
  let link a b =
    Hashtbl.replace linked a
      (b :: Option.value ~default:[] (Hashtbl.find_opt linked a))
  in
  let mention owner other =
    if other <> owner && Hashtbl.mem candidate other then (
      link owner other;
      link other owner)
  in
  List.iter
    (fun (id, found) ->
      if Hashtbl.mem candidate id then List.iter (mention id) found)
    mentioned;
  List.iter
    (fun id ->
      let { Session.written; _ } = entry id in
      Array.iteri
        (fun ordinal constructor ->
          iter_defs (mention id)
            (constructor_type e written ordinal constructor))
        (Option.get (Session.datatype_of e id)).Core.constructors)
    datatypes;
  let reached = Hashtbl.create 16 in
  let rec visit = function
    | [] -> ()
    | id :: rest ->
        if Hashtbl.mem reached id then visit rest
        else (
          Hashtbl.replace reached id ();
          visit
            (List.rev_append
               (Option.value ~default:[] (Hashtbl.find_opt linked id))
               rest))
  in
  visit datatypes;
  let functions =
    List.filter_map
      (fun id ->
        if Hashtbl.mem reached id then
          Option.map
            (fun (fn, tree) -> (id, fn, tree))
            (analysable_function e id)
        else None)
      window
  in
  let g =
    graph ~first_open:start e
      (datatypes @ List.map (fun (id, _, _) -> id) functions)
  in
  (* Upstream substitutes let values while normalising constructor types
     but leaves mutual functions opaque. Keep the let dependencies in the
     graph so that an alias cannot hide a function of the group. *)
  List.iter
    (fun (id, (fn : Core.function_), _) ->
      if not (inline_let e id) then fn.Core.tree <- None)
    functions;
  Fun.protect
    ~finally:(fun () ->
      List.iter
        (fun (_, (fn : Core.function_), tree) -> fn.Core.tree <- Some tree)
        functions)
    (fun () ->
      List.iter
        (fun id ->
          scan_datatype e g id
            (Option.get (Session.datatype_of e id))
            (entry id).Session.written)
        datatypes);
  List.iter (fun (id, _, tree) -> scan_function e g id tree) functions;
  (* Simple lets remain on the walks through the group, but their
     argument occurrences are private. Searching backwards from
     each alias would visit every prefix of a chain again. *)
  let function_targets =
    List.fold_left
      (fun targets (id, _, _) ->
        if inline_let e id then targets else (id, arity e id) :: targets)
      [] functions
  in
  let results =
    closure e g
      (List.map
         (fun id ->
           let info = Option.get (Session.datatype_of e id) in
           (id, info.Core.parameters + info.indices))
         datatypes
      @ function_targets)
  in
  List.iter
    (fun (id, occurrences, _) ->
      Session.Ids.replace e.session.occurrences id occurrences;
      Option.iter
        (fun (info : Core.datatype) ->
          info.Core.positive <-
            Array.init info.parameters (fun p ->
                not (not_strictly_positive occurrences.(p)));
          sized_occurrences e id info occurrences)
        (Session.datatype_of e id))
    results;
  let loop id =
    let _, _, loop = List.find (fun (other, _, _) -> other = id) results in
    loop
  in
  match List.find_opt (fun id -> not_strictly_positive (loop id)) datatypes with
  | Some id ->
      let wrong, walk = reason g (node g (id, -1)) in
      let steps = List.map (describe_edge e) walk in
      let text =
        snd (List.hd steps)
        ^ String.concat ""
            (List.map
               (fun (verb, text) -> ", which " ^ verb ^ " " ^ text)
               (List.tl steps))
      in
      (* Point at the constructor type with the occurrence that is not
         strictly positive, or else at the reported definition. *)
      let location =
        if wrong.site < 0 then (entry id).Session.member_token
        else
          let constructor = Session.constructor_of e wrong.site in
          (entry constructor.Core.datatype).Session.origins.(constructor.ordinal)
      in
      Session.fail e location
        (name e id ^ " is not strictly positive, because it occurs " ^ text)
  | None ->
      (* Closure returns the sorted datatypes first. Only an unguarded
         recursive path disables automatic eta. A datatype such as List
         guards a recursive field, but an intervening record does not. *)
      let rec finish members results =
        match (members, results) with
        | [], _ -> ()
        | member :: members, (id, _, loop) :: rest
          when member.Session.member = id ->
            if (not member.inductive) && loop <> Session.Unused then
              Session.fail e member.member_token
                ("Recursive record " ^ name e id
               ^ " needs to be declared as either inductive or coinductive");
            (match member.eta_policy with
            | Session.Fixed_eta -> ()
            | Session.Infer_eta | Session.Infer_eta_with_pattern ->
                let eta = loop = Session.Unused || loop = Session.Guard_pos in
                (Option.get (Session.datatype_of e id)).Core.eta <- eta;
                if (not eta) && member.eta_policy = Session.Infer_eta then
                  Session.Ids.replace e.session.unmatchable id ());
            finish members rest
        | _ -> raise (Core.Internal "positivity results out of order")
      in
      finish group results

(* Check the open group when none of its declarations is open any more, or
   unconditionally with [force] at the end of a file. *)
let close ?(force = false) e =
  if
    force
    || e.Session.pending = [] && e.headers = [] && e.nesting = 0
       && e.positivity_hold = 0
  then (
    let group = e.positivity_group and start = e.positivity_start in
    e.positivity_group <- [];
    e.positivity_start <- Core.global_count e.core;
    if group <> [] then check_group e start group)
