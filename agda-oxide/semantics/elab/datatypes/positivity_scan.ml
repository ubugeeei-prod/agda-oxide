(* Scan terms and case trees, solving function dependencies on demand. *)
module Graph = Positivity_graph

let node, factor, mixed, arity = Graph.(node, factor, mixed, arity)

(* A saturated INLINE clause that only applies its final two variables
   exposes the caller's function and operand. Earlier parameters cannot
   occur in this body. Both orders preserve trailing applications, and
   each step removes a call without duplicating either term. *)
let rec forwarded_application core tree terms =
  Term.tick core;
  match (tree, terms) with
  | ( Term.Bind (Term.Bind (Term.Body (Term.App (Term.Var 1, Term.Var 0)))),
      fn :: arg :: rest )
  | ( Term.Bind (Term.Bind (Term.Body (Term.App (Term.Var 0, Term.Var 1)))),
      arg :: fn :: rest ) ->
      Some (Term.spine_view (arg :: rest) fn)
  | Term.Bind tree, _ :: rest -> forwarded_application core tree rest
  | _ -> None

let rec constructor_head = function
  | Term.App (fn, _) -> constructor_head fn
  | Term.Con _ -> true
  | _ -> false

(* Agda's CompiledClause.Match returns a lambda for an underapplied
   Done clause. A predicate partially applied to a record can use its
   projections at different polarities. Normalise under the remaining binders
   before scanning a constructor type. Never cross a split or unfold a
   definition from the open block, including a signature introduced
   before the first datatype that is absent from the dependency graph. *)
let missing_clause_binders e (g : Graph.graph) head args =
  let rec remaining count tree args =
    Term.tick e.Session.core;
    match (tree, args) with
    | Term.Bind tree, _ :: rest -> remaining count tree rest
    | Term.Bind (Term.Body _), [] -> count + 1
    | Term.Bind tree, [] -> remaining (count + 1) tree []
    | _ -> 0
  in
  match head with
  | Term.Def id
    when id >= 0 && id < g.first_open
         && List.exists constructor_head args
         && Term.rewrite_rules_for e.core id = [] -> (
      match Graph.analysable_function e id with
      | Some ({ Term.builtin = None; _ }, tree) -> remaining 0 tree args
      | _ -> 0)
  | _ -> 0

exception Dependency of int

(* How argument [i] of [id] occurs in it, for a definition outside the
   block being scanned. Like upstream, a projection keeps its record value
   strictly positive, and anything without known occurrences, such as a postulate or an abstract definition
   outside its scope, uses them in arbitrary ways. *)
let rec argument_occurrence e solving id i =
  let global = Term.global e.Session.core id in
  if global.Term.sealed then Session.Mixed
  else if global.definition = Term.Primitive Term.Path_apply then
    (* Agda's IApply carries the endpoints and the coordinate, but no
       level or family. The path itself is the head of the application. *)
    match i with
    | 0 | 1 -> Session.Unused
    | 4 -> Session.Strict_pos
    | _ -> Session.Mixed
  else if
    match global.definition with
    | Term.Primitive (Term.Kan (Term.Homogeneous_composition, _)) ->
        i = 1 || i = 3 || i = 4
    | _ -> false
  then Session.Strict_pos
  else if Graph.projection_owner e id <> None then
    if i = 0 then Session.Strict_pos else Session.Mixed
  else
    let stored () = Session.Ids.find_opt e.session.occurrences id in
    let occurrences =
      match stored () with
      | Some occurrences -> Some occurrences
      | None when Graph.analysable e id ->
          if solving then raise_notrace (Dependency id);
          analyse e id;
          stored ()
      | None -> None
    in
    match occurrences with
    | Some occurrences when i < Array.length occurrences -> occurrences.(i)
    | _ -> Session.Mixed

and resolve e solving (at : Graph.at) =
  List.fold_left
    (fun occurrence (id, i) ->
      match occurrence with
      | Session.Unused -> Session.Unused
      | _ -> Graph.times occurrence (argument_occurrence e solving id i))
    at.known at.unresolved

and emit e (g : Graph.graph) source at =
  match resolve e g.solving at with
  | Session.Unused -> ()
  | label -> (
      let key = (source, at.target) in
      match Hashtbl.find_opt g.edges key with
      | Some edge ->
          Graph.merge edge label at.trail_before at.trail_after at.site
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
  Term.tick e.Session.core;
  match term with
  | Term.Pi (_, domain, codomain) ->
      scan e g owner ctx size
        (factor at Session.Just_neg Graph.Left_of_arrow)
        domain;
      scan e g owner (Graph.Other :: ctx) (size + 1) at codomain
  | Term.Lam (_, body) -> scan e g owner (Graph.Other :: ctx) (size + 1) at body
  | Term.Sort _ | Term.Lit _ -> ()
  | Term.App (Term.App (prefix, path), point) -> (
      match Term.spine4 prefix with
      | Term.Applied4 (Term.Def id, _, _, left, right)
        when (Term.global e.core id).Term.definition
             = Term.Primitive Term.Path_apply
             && constructor_head path ->
          (* Agda's IApply keeps the constructor, endpoints and coordinate at
             the enclosing polarity. The level and family are annotations. *)
          scan e g owner ctx size at path;
          scan e g owner ctx size at left;
          scan e g owner ctx size at right;
          scan e g owner ctx size at point
      | _ -> scan_application e g owner ctx size at term)
  | Term.App _ -> scan_application e g owner ctx size at term
  | Term.Var _ | Term.Def _ | Term.Con _ | Term.Meta _ | Term.Proj _ ->
      spine e g owner ctx size at term [] []

and scan_application e g owner ctx size at term =
  let head, arguments = Term.spine_view [] term in
  let missing =
    if at.site < 0 then 0 else missing_clause_binders e g head arguments
  in
  if missing > 0 then (
    let depth = Term.depth e.core in
    Term.enter e.core;
    Fun.protect
      ~finally:(fun () -> Term.restore_depth e.core depth)
      (fun () ->
        let env =
          List.init size (fun i ->
              Term.tick e.core;
              { Term.operand_raw = Term.VRigid (size - i - 1, []) })
        in
        (* Supply the whole suffix at once so the evaluator never
           replays a growing prefix of the same stuck application. *)
        let rest =
          List.init (missing - 1) (fun i ->
              Term.enter e.core;
              Term.VRigid (size + i + 1, []))
        in
        let body =
          Eval.eval_application e.core env term (Term.VRigid (size, [])) rest
        in
        let ctx =
          List.fold_left
            (fun ctx _ -> Graph.Other :: ctx)
            (Graph.Other :: ctx) rest
        in
        let level = size + missing in
        scan e g owner ctx level at (Eval.quote e.core level body)))
  else spine e g owner ctx size at head arguments []

and occur e g owner at = function
  | Graph.Argument position -> emit e g (node g (owner, position)) at
  | Graph.Alias (term, ctx, size) -> scan e g owner ctx size at term
  | Graph.Other -> ()

and argument e g owner ctx size at = function
  | `Term term -> scan e g owner ctx size at term
  | `Entry entry -> occur e g owner at entry

(* [head] applied to the written [terms] and then to the arguments [extra]
   that eta-expansion added. *)
and spine e g owner ctx size at head terms extra =
  let expanded =
    match (head, terms) with
    | Term.Def id, _ :: _ :: _
      when Session.Ids.mem e.Session.session.inline id
           && (not (Hashtbl.mem g.members id))
           && Term.rewrite_rules_for e.core id = [] ->
        Option.bind (Graph.analysable_function e id) (fun (_, tree) ->
            forwarded_application e.core tree terms)
    | _ -> None
  in
  match expanded with
  | Some (Term.Lam (_, Term.App ((Term.Def _ as fn), Term.Var 0)), terms) ->
      (* In [fun x -> F x], the global F cannot capture x. Forward the
         operand once, retaining any trailing arguments. Charge the lambda,
         application and variable that the ordinary scan would visit. *)
      Term.charge e.core 3;
      spine e g owner ctx size at fn terms extra
  | Some (Term.Lam (_, body), [ (Term.Def id as operand) ])
    when extra = [] && id >= 0
         &&
         match (Term.global e.core id).Term.definition with
         | Term.Datatype { parameters = 0; indices = 0; _ } -> true
         | _ -> false ->
      (* A nullary datatype is a closed leaf. Follow it at each use of the
         binder without copying a term or unfolding a mutual definition. *)
      Term.tick e.core;
      scan e g owner (Graph.Alias (operand, [], 0) :: ctx) (size + 1) at body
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
  | Term.Var index ->
      Option.iter (occur e g owner at) (List.nth_opt ctx index);
      arguments_at (fun i -> mixed at (Graph.Var_arg i))
  | Term.Con _ -> arguments_at (fun _ -> at)
  | Term.Meta meta when Term.meta_solved e.Session.core meta ->
      (* Upstream instantiates metavariables before it computes occurrences. *)
      let applied = List.fold_left (fun fn a -> Term.App (fn, a)) head terms in
      let head, terms =
        Term.spine_view [] (Unify.instantiate_solved e.core size applied)
      in
      spine e g owner ctx size at head terms extra
  | Term.Meta _ -> arguments_at (fun _ -> mixed at Graph.Meta_arg)
  | Term.Proj (record, _, projection) ->
      definition e g owner ctx size at projection (`Term record :: arguments)
  | Term.Def id
    when id >= 0
         &&
         match ((Term.global e.core id).Term.definition, terms) with
         | ( Term.Primitive (Term.Partial_union _),
             [ Term.Def level; _; _; Term.Lam _; Term.Lam _; _ ] ) ->
             level = Term.erased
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
          | _ ->
              argument e g owner ctx size (mixed at (Graph.Def_arg (id, i))) a)
        arguments
  | Term.Def id -> (
      match Graph.projection_owner e id with
      | Some owner_record ->
          (* Upstream applies a projection to its record value only. *)
          let parameters =
            (Option.get (Session.datatype_of e owner_record)).Term.parameters
          in
          let rec drop count = function
            | _ :: rest when count > 0 -> drop (count - 1) rest
            | rest -> rest
          in
          definition e g owner ctx size at id (drop parameters arguments)
      | None ->
          if Hashtbl.mem g.members id then emit e g (node g (id, -1)) at;
          definition e g owner ctx size at id arguments)
  | Term.Lam _ | Term.Pi _ | Term.Sort _ | Term.Lit _ | Term.App _ ->
      scan e g owner ctx size at head;
      arguments_at (fun i -> mixed at (Graph.Var_arg i))

(* The arguments of [id] applied in the definition of [owner]. *)
and definition e g owner ctx size at id arguments =
  let member = Hashtbl.mem g.members id in
  let guard = Graph.guarding e id in
  (* The scan of a member function reads only the arguments its type names.
     One beyond them has no edge in the graph, which must not count as
     unused: a body can take it through a type that computes. *)
  let known =
    if member && arguments <> [] && Session.datatype_of e id = None then
      arity e id
    else max_int
  in
  List.iteri
    (fun i a ->
      let at =
        if id = g.infinity && i = 1 then
          factor at Session.Guard_pos Graph.Under_inf
        else if member && i >= known then mixed at (Graph.Def_arg (id, i))
        else if member then
          Graph.retarget at (node g (id, i)) guard (Graph.Def_arg (id, i))
        else
          let at = factor at guard (Graph.Def_arg (id, i)) in
          { at with unresolved = (id, i) :: at.unresolved }
      in
      argument e g owner ctx size at a)
    arguments

(* The edges from the definition of function [id], a clause at a time as
   its case tree holds them. Like upstream, which expands every clause to
   the arity of the type, a body that is a function takes the remaining
   arguments. *)
and scan_function e g id tree =
  let at =
    {
      Graph.target = node g (id, -1);
      known = Session.Strict_pos;
      unresolved = [];
      trail_before = [];
      trail_after = [ Graph.In_def_of id ];
      site = -1;
    }
  in
  let arity = arity e id in
  (* A split variable stands for the argument it came from. *)
  let split_entry ctx size slot =
    match List.nth_opt ctx (size - 1 - slot) with
    | Some (Graph.Argument _ as entry) -> entry
    | _ -> Graph.Other
  in
  let matched ctx size slot =
    occur e g id (mixed at Graph.Matched) (split_entry ctx size slot)
  in
  let rec body ctx size bound term =
    match term with
    | Term.Lam (_, rest) when bound < arity ->
        body (Graph.Argument bound :: ctx) (size + 1) (bound + 1) rest
    | _ ->
        let head, arguments = Term.spine_view [] term in
        let extra =
          List.init
            (max 0 (arity - bound))
            (fun k -> Graph.Argument (bound + k))
        in
        spine e g id ctx size at head arguments extra
  in
  let rec walk ctx size bound tree =
    Term.tick e.Session.core;
    match tree with
    | Term.Body term -> body ctx size bound term
    | Term.Bind rest ->
        walk (Graph.Argument bound :: ctx) (size + 1) (bound + 1) rest
    | Term.Bound (term, rest) ->
        walk (Graph.Alias (term, ctx, size) :: ctx) (size + 1) bound rest
    | Term.Split { slot; data; branches; _ } ->
        (* Matching on an eta record is not a proper match. *)
        if not (Term.eta_record e.core data) then matched ctx size slot;
        let field = split_entry ctx size slot in
        Iarray.iter
          (function
            | Some (count, subtree) ->
                walk
                  (List.init count (fun _ -> field) @ ctx)
                  (size + count) bound subtree
            | None -> ())
          branches
    | Term.Split_literal { slot; cases; fallback } ->
        matched ctx size slot;
        Iarray.iter (fun (_, subtree) -> walk ctx size bound subtree) cases;
        walk ctx size bound fallback
    | Term.Unreachable -> ()
    | Term.Copattern { fields; _ } ->
        (* Each field function takes the same arguments. *)
        let arguments = List.init bound (fun k -> Graph.Argument k) in
        Iarray.iter
          (fun field ->
            if field <> Term.erased then
              spine e g id ctx size at (Term.Def field) [] arguments)
          fields
  in
  walk [] 0 0 tree

(* Build the graph of the functions [members], which form a strongly
   connected component of the functions they mention, and store the
   occurrences of their arguments. *)
and solve e members =
  let g = Graph.graph ~solving:true e members in
  List.iter
    (fun id ->
      Option.iter
        (fun (_, tree) -> scan_function e g id tree)
        (Graph.analysable_function e id))
    members;
  List.iter
    (fun (id, occurrences, _) ->
      Session.Ids.replace e.Session.session.occurrences id occurrences)
    (Graph.closure e g (List.map (fun id -> (id, arity e id)) members))

(* The functions an analysable function mentions whose occurrences are
   still to be computed. *)
and dependencies e id =
  let found = Hashtbl.create 8 in
  Graph.iter_definition e id
    (Graph.iter_defs (fun other ->
         if
           (not (Hashtbl.mem found other))
           && (not (Session.Ids.mem e.Session.session.occurrences other))
           && Graph.analysable e other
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
    Term.tick e.Session.core;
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
    | (id, []) :: frames -> (
        let finish () =
          match frames with
          | (parent, _) :: _ -> lower parent (Hashtbl.find low id)
          | [] -> ()
        in
        if Hashtbl.find low id <> Hashtbl.find index id then (
          finish ();
          run frames)
        else
          (* A solved metavariable can expose a call absent from the
             written dependency graph. Keep this component on the stack
             until the scan succeeds, so a newly found back edge joins
             the same component instead of starting another analysis. *)
          let rec component acc = function
            | member :: rest ->
                Term.tick e.core;
                let acc = member :: acc in
                if member = id then (acc, rest) else component acc rest
            | [] -> raise (Term.Internal "missing positivity component")
          in
          let members, rest = component [] !stack in
          match solve e members with
          | () ->
              stack := rest;
              List.iter (Hashtbl.remove on_stack) members;
              finish ();
              run frames
          | exception Dependency next -> run ((id, [ next ]) :: frames))
  in
  run (visit root [])
