(* Scan terms and case trees, solving function dependencies on demand. *)
module Graph = Positivity_graph

let node, factor, mixed, arity = Graph.(node, factor, mixed, arity)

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
let missing_clause_binders e (g : Graph.graph) head args =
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
      match Graph.analysable_function e id with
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
  else if Graph.projection_owner e id <> None then
    if i = 0 then Session.Strict_pos else Session.Mixed
  else
    let stored () = Session.Ids.find_opt e.session.occurrences id in
    let occurrences =
      match stored () with
      | Some occurrences -> Some occurrences
      | None when Graph.analysable e id ->
          analyse e id;
          stored ()
      | None -> None
    in
    match occurrences with
    | Some occurrences when i < Array.length occurrences -> occurrences.(i)
    | _ -> Session.Mixed

and resolve e (at : Graph.at) =
  List.fold_left
    (fun occurrence (id, i) ->
      match occurrence with
      | Session.Unused -> Session.Unused
      | _ -> Graph.times occurrence (argument_occurrence e id i))
    at.known at.unresolved

and emit e (g : Graph.graph) source at =
  match resolve e at with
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
  Core.tick e.Session.core;
  match term with
  | Core.Pi (_, domain, codomain) ->
      scan e g owner ctx size
        (factor at Session.Just_neg Graph.Left_of_arrow)
        domain;
      scan e g owner (Graph.Other :: ctx) (size + 1) at codomain
  | Core.Lam (_, body) -> scan e g owner (Graph.Other :: ctx) (size + 1) at body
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
              List.fold_left
                (fun ctx _ -> Graph.Other :: ctx)
                (Graph.Other :: ctx) rest
            in
            let level = size + missing in
            scan e g owner ctx level at (Core.quote e.core level body)))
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
    | Core.Def id, _ :: _ :: _
      when Session.Ids.mem e.Session.session.inline id
           && (not (Hashtbl.mem g.members id))
           && Core.rewrite_rules_for e.core id = [] ->
        Option.bind (Graph.analysable_function e id) (fun (_, tree) ->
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
  | Core.Var index ->
      Option.iter (occur e g owner at) (List.nth_opt ctx index);
      arguments_at (fun i -> mixed at (Graph.Var_arg i))
  | Core.Con _ -> arguments_at (fun _ -> at)
  | Core.Meta meta when Core.meta_solved e.Session.core meta ->
      (* Upstream instantiates metavariables before it computes occurrences. *)
      let applied = List.fold_left (fun fn a -> Core.App (fn, a)) head terms in
      let head, terms =
        Core.spine_view [] (Core.instantiate_solved e.core size applied)
      in
      spine e g owner ctx size at head terms extra
  | Core.Meta _ -> arguments_at (fun _ -> mixed at Graph.Meta_arg)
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
          | _ ->
              argument e g owner ctx size (mixed at (Graph.Def_arg (id, i))) a)
        arguments
  | Core.Def id -> (
      match Graph.projection_owner e id with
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
      arguments_at (fun i -> mixed at (Graph.Var_arg i))

(* The arguments of [id] applied in the definition of [owner]. *)
and definition e g owner ctx size at id arguments =
  let member = Hashtbl.mem g.members id in
  let guard = Graph.guarding e id in
  List.iteri
    (fun i a ->
      let at =
        if id = g.infinity && i = 1 then
          factor at Session.Guard_pos Graph.Under_inf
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
    | Core.Lam (_, rest) when bound < arity ->
        body (Graph.Argument bound :: ctx) (size + 1) (bound + 1) rest
    | _ ->
        let head, arguments = Core.spine_view [] term in
        let extra =
          List.init
            (max 0 (arity - bound))
            (fun k -> Graph.Argument (bound + k))
        in
        spine e g id ctx size at head arguments extra
  in
  let rec walk ctx size bound tree =
    Core.tick e.Session.core;
    match tree with
    | Core.Body term -> body ctx size bound term
    | Core.Bind rest ->
        walk (Graph.Argument bound :: ctx) (size + 1) (bound + 1) rest
    | Core.Bound (term, rest) ->
        walk (Graph.Alias (term, ctx, size) :: ctx) (size + 1) bound rest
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
        let arguments = List.init bound (fun k -> Graph.Argument k) in
        Iarray.iter
          (fun field ->
            if field <> Core.erased then
              spine e g id ctx size at (Core.Def field) [] arguments)
          fields
  in
  walk [] 0 0 tree

(* Build the graph of the functions [members], which form a strongly
   connected component of the functions they mention, and store the
   occurrences of their arguments. *)
and solve e members =
  let g = Graph.graph e members in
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
