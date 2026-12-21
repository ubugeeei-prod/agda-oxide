let name_slots, shadowed_constructors =
  Clauses_refinement.(name_slots, shadowed_constructors)

let apply_endpoint, inexact_clause, public_owner =
  Clauses_proof_elimination.(apply_endpoint, inexact_clause, public_owner)

(* A dot pattern's term must equal the value its position is forced to. *)
let check_dots (e : Session.state) ctx (row : Session.row) =
  List.iter
    (fun ((expr : Parse.expr), slot) ->
      match expr.form with
      | Parse.Underscore -> ()
      | _ ->
          let binder = Context.slot_binder ctx slot in
          Session.erased_position e binder.erased (fun () ->
              let term =
                Expression.check e ctx expr (Context.slot_type ctx slot)
              in
              Term.set_origin e.core expr.first;
              try
                Unify.equate e.core ctx.Context.level (Session.eval e ctx term)
                  (Context.slot_value e.core ctx slot)
              with Term.Mismatch ->
                Session.fail e expr.first
                  (Printf.sprintf
                     "this dot pattern is %s, but the position is forced to be \
                      %s"
                     (Session.show_term e ctx term)
                     (Session.show e ctx (Context.slot_value e.core ctx slot)))))
    (List.rev row.dots)

(* A leaf that cannot reuse a clause's checked body. It checks the body
   again under its own refinement, as before decision 1351. *)
exception Unmatched

(* Replace the variables of a term over [count] outer slots, where
   [image slot] is the replacement for [slot] over the outer context of
   the result. A negative slot is a rigid placeholder outside every
   context, such as the one quotation gives an escaping variable. Bound
   variables are kept and replacements move under them. An unchanged
   subterm is shared. *)
let substitute_slots ?(depth = 0) count (image : int -> Term.term) term =
  let rec shift cutoff amount term =
    match term with
    | Term.Var index when index >= cutoff -> Term.Var (index + amount)
    | Term.Var _ | Term.Def _ | Term.Con _ | Term.Meta _ | Term.Lit _
    | Term.Sort
        ( Term.Omega _ | Term.Strict_omega _ | Term.Proposition_omega _
        | Term.Interval_universe | Term.Level_universe | Term.Size_universe ) ->
        term
    | Term.Lam (binder, body) ->
        let binder' = Term.map_binder_terms (shift cutoff amount) binder
        and body' = shift (cutoff + 1) amount body in
        if binder' == binder && body' == body then term
        else Term.Lam (binder', body')
    | Term.Pi (binder, domain, body) ->
        let binder' = Term.map_binder_terms (shift cutoff amount) binder
        and domain' = shift cutoff amount domain
        and body' = shift (cutoff + 1) amount body in
        if binder' == binder && domain' == domain && body' == body then term
        else Term.Pi (binder', domain', body')
    | Term.App (fn, argument) ->
        let fn' = shift cutoff amount fn
        and argument' = shift cutoff amount argument in
        if fn' == fn && argument' == argument then term
        else Term.App (fn', argument')
    | Term.Proj (record, field, projection) ->
        let record' = shift cutoff amount record in
        if record' == record then term
        else Term.Proj (record', field, projection)
    | Term.Sort (Term.Universe level) ->
        let level' = shift cutoff amount level in
        if level' == level then term else Term.Sort (Term.Universe level')
    | Term.Sort (Term.Proposition level) ->
        let level' = shift cutoff amount level in
        if level' == level then term else Term.Sort (Term.Proposition level')
    | Term.Sort (Term.Strict level) ->
        let level' = shift cutoff amount level in
        if level' == level then term else Term.Sort (Term.Strict level')
  in
  let rec go depth term =
    match term with
    | Term.Var index when index < depth -> term
    | Term.Var index ->
        let replacement = image (count - 1 - (index - depth)) in
        if depth = 0 then replacement else shift 0 depth replacement
    | Term.Def _ | Term.Con _ | Term.Meta _ | Term.Lit _
    | Term.Sort
        ( Term.Omega _ | Term.Strict_omega _ | Term.Proposition_omega _
        | Term.Interval_universe | Term.Level_universe | Term.Size_universe ) ->
        term
    | Term.Lam (binder, body) ->
        let binder' = Term.map_binder_terms (go depth) binder
        and body' = go (depth + 1) body in
        if binder' == binder && body' == body then term
        else Term.Lam (binder', body')
    | Term.Pi (binder, domain, body) ->
        let binder' = Term.map_binder_terms (go depth) binder
        and domain' = go depth domain
        and body' = go (depth + 1) body in
        if binder' == binder && domain' == domain && body' == body then term
        else Term.Pi (binder', domain', body')
    | Term.App (fn, argument) ->
        let fn' = go depth fn and argument' = go depth argument in
        if fn' == fn && argument' == argument then term
        else Term.App (fn', argument')
    | Term.Proj (record, field, projection) ->
        let record' = go depth record in
        if record' == record then term
        else Term.Proj (record', field, projection)
    | Term.Sort (Term.Universe level) ->
        let level' = go depth level in
        if level' == level then term else Term.Sort (Term.Universe level')
    | Term.Sort (Term.Proposition level) ->
        let level' = go depth level in
        if level' == level then term else Term.Sort (Term.Proposition level')
    | Term.Sort (Term.Strict level) ->
        let level' = go depth level in
        if level' == level then term else Term.Sort (Term.Strict level')
  in
  go depth term

(* The checked body of a clause, instantiated at a case-tree leaf with
   context [leaf] that reached the clause. The leaf refines the clause's
   own patterns, so matching the clause's argument values against the
   leaf's determines each pattern variable. Every argument and the target
   are compared after the substitution, which guards dotted and forced
   positions. Raises [Unmatched] when the leaf does not determine one. *)
let instantiate_checked (e : Session.state) (p : Session.problem)
    (leaf : Session.ctx) ~expected ~row_bindings
    (checked : Session.checked_clause) =
  let core = e.core in
  let own = checked.Session.checked_ctx in
  let own_level = own.Context.level and level = leaf.Context.level in
  let base = checked.checked_base in
  if level < base || own_level < base then raise Unmatched;
  let own_values = Array.of_list (Eval.rev_values e.core own.Context.env [])
  and own_bound = Array.of_list (List.rev own.Context.bound)
  and values = Array.of_list (Eval.rev_values e.core leaf.Context.env []) in
  let bound_image = Array.make own_level Null in
  let var slot = Term.Var (level - 1 - slot) in
  (* The arguments of the clause correspond in telescope order. *)
  let arguments exposed count =
    let rec drop count list =
      if count = 0 then list
      else
        match list with
        | [] -> raise Unmatched
        | _ :: rest -> drop (count - 1) rest
    in
    drop count (List.rev exposed)
  in
  let own_arguments =
    arguments checked.checked_exposed checked.checked_base_exposed
  and leaf_arguments = arguments p.exposed checked.checked_base_exposed in
  let rec zip pairs own_arguments leaf_arguments =
    match (own_arguments, leaf_arguments) with
    | [], rest -> (List.rev pairs, List.length rest)
    | (own : Session.exposed) :: own_rest, (at : Session.exposed) :: leaf_rest
      when own.Session.exposed_visibility = at.Session.exposed_visibility ->
        zip ((own.exposed_slot, at.exposed_slot) :: pairs) own_rest leaf_rest
    | _ -> raise Unmatched
  in
  let argument_pairs, forwarded = zip [] own_arguments leaf_arguments in
  let pairs = List.init base (fun slot -> (slot, slot)) @ argument_pairs in
  let unset slot =
    match bound_image.(slot) with Null -> true | This _ -> false
  in
  let rec match_value own value =
    Term.tick core;
    match Eval.force core own with
    | Term.VRigid (slot, [])
      when slot >= 0 && slot < own_level && own_bound.(slot) ->
        if unset slot then
          bound_image.(slot) <- This (Eval.quote core level value)
    | Term.VCon (id, fields) -> (
        match Eval.force core value with
        | Term.VCon (other, at) when id = other -> match_fields fields at
        | _ -> ())
    | Term.VDef _ as path when p.boundaries <> [] -> (
        match Eval.path_constructor core path with
        | None -> ()
        | Some (id, fields, _) -> (
            match Eval.path_constructor core (Eval.force core value) with
            | Some (other, at, _) when id = other -> match_fields fields at
            | _ -> ()))
    | _ -> ()
  and match_fields fields at =
    if List.compare_lengths fields at = 0 then
      List.iter2
        (fun field value ->
          let own = Eval.force_operand core field in
          let value = Eval.force_operand core value in
          match_value own value)
        fields at
  in
  List.iter
    (fun (own_slot, slot) ->
      match Eval.force core own_values.(own_slot) with
      | Term.VRigid (bound, [])
        when bound >= 0 && bound < own_level && own_bound.(bound) ->
          if unset bound then bound_image.(bound) <- This (var slot)
      | own -> match_value own values.(slot))
    pairs;
  let image_of_bound slot =
    if slot < 0 then var slot
    else
      match bound_image.(slot) with
      | This term -> term
      | Null -> raise Unmatched
  in
  let images = Array.make own_level Null in
  let named =
    List.filter_map
      (fun (own : Session.binding) ->
        List.find_map
          (fun (binding : Session.binding) ->
            if
              binding.token = own.Session.token
              && String.equal binding.name own.name
              && own.slot >= 0 && own.slot < own_level && binding.slot >= 0
              && binding.slot < level
            then Some (own.slot, binding.slot)
            else None)
          row_bindings)
      checked.checked_bindings
  in
  (* An argument is the leaf's own argument slot, and a pattern variable
     the leaf's slot for the same variable, as when the leaf checked the
     body. The comparisons below confirm both. *)
  List.iter (fun (own, slot) -> images.(own) <- This (var slot)) pairs;
  List.iter (fun (own, slot) -> images.(own) <- This (var slot)) named;
  let image slot =
    if slot < 0 then var slot
    else
      match images.(slot) with
      | This term -> term
      | Null ->
          let term =
            if own_bound.(slot) then image_of_bound slot
            else
              substitute_slots own_level image_of_bound
                (Eval.quote core own_level own_values.(slot))
          in
          images.(slot) <- This term;
          term
  in
  let instantiate quote value =
    Eval.eval core leaf.Context.env
      (substitute_slots own_level image (quote core own_level value))
  in
  (* A defined slot's value never mentions the slot itself. *)
  List.iter
    (fun (own_slot, slot) ->
      if
        not
          (Unify.convertible core level
             (instantiate Eval.quote own_values.(own_slot))
             values.(slot))
      then raise Unmatched)
    (pairs @ named);
  (* Preserve family applications while substituting into the target. *)
  let target =
    if core.faces.path < 0 then Eval.quote_signature else Eval.quote
  in
  let actual = instantiate target checked.checked_target in
  if not (Unify.convertible core level actual expected) then raise Unmatched;
  let rec tree depth = function
    | Term.Body term -> Term.Body (substitute_slots ~depth own_level image term)
    | Term.Bound (term, rest) ->
        Term.Bound
          (substitute_slots ~depth own_level image term, tree (depth + 1) rest)
    | Term.Unreachable -> Term.Unreachable
    | _ -> raise Unmatched
  in
  (tree 0 checked.checked_tree, forwarded)

(* The body of a clause that binds interval variables for a path is each
   endpoint of that path where the variable is the endpoint. *)
let check_boundaries (e : Session.state) (p : Session.problem) ctx token term =
  (* Only completed unary points can peel a constructor after
     [boundary_call]. Charge each step, then rebuild a single blocked
     call at a bare variable. Keep the original call if any branch
     is unavailable. Termination still sees the entire source term. *)
  let reduce_point value =
    match (e.point_split, Eval.observed e.core value) with
    | ( Some { Session.owner_id; data_id; arity = 1; points },
        Term.VBlocked
          ( id,
            [
              Term.EApp
                { Term.operand_raw = Term.VCon (constructor, [ field ]) };
            ],
            blocker ) )
      when id = owner_id && id = p.owner
           && blocker = Term.undefined id
           && e.core.operand_capture = None
           && (not (Eval.rewriting_active e.core))
           && not (Session.Ids.mem e.session.seals id) ->
        let field = Eval.force_operand e.core field in
        let rec descend constructor field =
          Term.tick e.core;
          let info = Session.constructor_of e constructor in
          if info.Term.datatype <> data_id || info.fields <> 1 then value
          else
            match points.(info.ordinal) with
            | Some
                ( 1,
                  Term.Bound
                    ( Term.Var 0,
                      Term.Body (Term.App (Term.Def callee, Term.Var 0)) ) )
              when callee = id -> (
                match field with
                | Term.VRigid (_, []) -> Eval.apply_global e.core id [ field ]
                | Term.VCon (next, [ arg ]) ->
                    let arg = Eval.force_operand e.core arg in
                    descend next arg
                | _ -> value)
            | _ -> value
        in
        descend constructor field
    | _ -> value
  in
  List.iter
    (fun boundary ->
      let slot = boundary.Session.interval_slot in
      List.iter
        (fun (name, expected) ->
          let endpoint =
            match Session.builtin e name with
            | Some id -> Term.VDef (id, [])
            | None -> raise (Term.Internal "a path type without its endpoints")
          in
          let at = Session.refine e ctx ~flexible:slot slot endpoint in
          let actual = Eval.eval e.core at.Context.env term in
          (* The endpoint is a function of the arguments that later
             patterns bind. *)
          let expected = apply_endpoint e p at boundary expected in
          Term.set_origin e.core token;
          try
            let left = reduce_point actual and right = reduce_point expected in
            match
              Unify.undo_on_error e.core (fun () ->
                  Unify.equate e.core at.level left right)
            with
            | () -> ()
            | exception Term.Mismatch ->
                (* A solved implicit carrier can still owe its universe.
                   Check the solution in its original context before the
                   typed comparison, which does not infer the level from a
                   spine already specialized to an endpoint. *)
                if e.obligations <> [] then (
                  Metas.settle e;
                  Term.set_origin e.core token);
                (* At a boundary a partial argument may have empty extent.
                   Compare checked endpoints at their refined type so each
                   such argument is compared only on its own face. *)
                Point_endpoints.compare e p.owner at
                  (Session.refresh e at p.target)
                  left right
          with Term.Mismatch ->
            Session.fail e token
              (Printf.sprintf "%s != %s at the endpoint %s of the path"
                 (Session.show e at actual)
                 (Session.show e at expected)
                 (if name = "IZERO" then "i0" else "i1")))
        [ ("IZERO", boundary.at_zero); ("IONE", boundary.at_one) ])
    p.boundaries

let rec finish e (p : Session.problem) (row : Session.row) =
  match e.Session.clause_mode with
  | Session.Check_forced owner when owner = p.owner ->
      row.rhs.node.used <- true;
      Term.Unreachable
  | _ ->
      if row.erased_pattern then
        Session.erased_position e true (fun () -> finish_in_scope e p row)
      else finish_in_scope e p row

and finish_in_scope e p (row : Session.row) =
  match e.Session.clause_modules with
  | [] -> finish_clause e p row
  | modules ->
      let scope = e.scope in
      List.iter
        (fun (token, name, contents, _) ->
          if token < row.rhs.node.token then
            Imports.install_where e token name contents ~public:false)
        (List.rev modules);
      let tree = finish_clause e p row in
      e.scope <- scope;
      tree

and finish_clause e p (row : Session.row) =
  match e.Session.clause_mode with
  | Session.Own_context (owner, _)
    when owner = p.Session.owner && p.boundaries <> []
         && (row.trailing <> Session.As_written
            || row.rhs.rewrites <> [] || row.rhs.node.withs <> []
            || row.rhs.node.using_ <> []
            || row.rhs.node.where_ <> None
            || row.rhs.node.body = None) ->
      (* Additional bindings and forwarded arguments need their leaf
         context to evaluate a path at the endpoints. *)
      Term.Unreachable
  | Session.Own_context (owner, own) when owner = p.Session.owner ->
      (* Only the clause's own patterns refined this context. Its dot
         patterns are checked before the body, as in Agda's left-hand
         side checking. Leaf diagnostics are reported, and dot patterns
         checked again, where the case tree uses the clause. *)
      let ctx = name_slots e p row in
      own.Session.own_reached <- true;
      own.own_commit ();
      check_dots e ctx row;
      (* Check a plain path body before a split from an earlier clause
         specializes its indices. Its endpoints can use those clauses,
         so compare them only after substitution at each leaf. *)
      let tree =
        match (p.boundaries, row.rhs.node.body) with
        | _ :: _, Some expr -> Term.Body (Expression.check e ctx expr p.target)
        | _ -> finish_rhs e p ctx row
      in
      own.own_result <-
        Some
          {
            Session.checked_node = row.rhs.node;
            Session.checked_ctx = ctx;
            Session.checked_bindings = row.bindings;
            Session.checked_target = p.target;
            Session.checked_exposed = p.exposed;
            Session.checked_base = 0;
            Session.checked_base_exposed = 0;
            Session.checked_tree = tree;
          };
      Term.Unreachable
  | _ -> finish_leaf e p row

and finish_leaf e p (row : Session.row) =
  let ctx = name_slots e p row in
  shadowed_constructors e ctx row;
  inexact_clause e p row;
  check_dots e ctx row;
  let own_or_leaf () =
    match
      List.find_opt
        (fun (checked : Session.checked_clause) ->
          checked.Session.checked_node == row.rhs.node)
        e.checked_clauses
    with
    | Some checked -> (
        match checked_leaf e p ctx row checked with
        | tree -> tree
        | exception Unmatched -> finish_rhs e p ctx row)
    | None -> finish_rhs e p ctx row
  in
  match e.clause_mode with
  | Session.Uses_clause_functions { owner; parameters; initial_level; helpers }
    when owner = p.owner -> (
      match List.assq_opt row.rhs.node helpers with
      | None -> own_or_leaf ()
      | Some _ when p.boundaries <> [] ->
          Session.unsupported e row.rhs.node.token
            "a clause function for a clause that binds an interval variable"
      | Some helper ->
          let rec used (node : Session.node) =
            node.used <- true;
            List.iter used node.children
          in
          used row.rhs.node;
          let add term slot =
            Term.App (term, Term.Var (ctx.level - 1 - slot))
          in
          let base = ref (Term.Def helper) in
          for slot = 0 to parameters - 1 do
            base := add !base slot
          done;
          (* A with-function exposes parameters and aliases that already
             existed before compilation. Only newly bound arguments remain. *)
          let call =
            List.fold_right
              (fun exposed call ->
                let slot = exposed.Session.exposed_slot in
                if slot < initial_level then call else add call slot)
              p.exposed !base
          in
          if not (Kernel.verify e ctx call p.target) then
            Session.fail e row.rhs.node.token
              "the checked clause does not have the branch's type";
          Term.Body call)
  | _ -> own_or_leaf ()

(* Use the body checked under the clause's own patterns. Arguments that
   only other clauses bind are forwarded to it, as in [finish_rhs]. *)
and checked_leaf e p ctx (row : Session.row) checked =
  let expected, first_slot =
    match row.trailing with
    | Session.As_written | Session.Let_binding -> (p.Session.target, None)
    | Session.Forward { first_slot; expected } ->
        (Session.refresh e ctx expected, Some first_slot)
  in
  let tree, forwarded =
    instantiate_checked e p ctx ~expected ~row_bindings:row.bindings checked
  in
  let tree =
    match (first_slot, forwarded) with
    | None, 0 -> tree
    | Some first_slot, forwarded ->
        let rec suffix slots = function
          | argument :: rest when argument.Session.exposed_slot >= first_slot ->
              suffix (argument.exposed_slot :: slots) rest
          | _ -> slots
        in
        let slots = suffix [] p.exposed in
        if List.compare_length_with slots forwarded <> 0 then raise Unmatched;
        let[@tail_mod_cons] rec forward level = function
          | Term.Body term ->
              let apply term slot =
                Term.App (term, Term.Var (level - 1 - slot))
              in
              Term.Body (List.fold_left apply term slots)
          | Term.Bound (term, next) ->
              Term.Bound (term, forward (level + 1) next)
          | _ -> raise Unmatched
        in
        forward ctx.Context.level tree
    | None, _ -> raise Unmatched
  in
  (match (p.boundaries, row.trailing, row.rhs.node.body, tree) with
  | [], _, _, _ -> ()
  | _ :: _, Session.As_written, Some expr, Term.Body term ->
      check_boundaries e p ctx expr.first term
  | _ -> raise Unmatched);
  row.rhs.node.used <- true;
  tree

and finish_rhs e p ctx (row : Session.row) =
  match row.trailing with
  | Session.As_written | Session.Let_binding -> body e p ctx row.rhs
  | Session.Forward { first_slot; expected } ->
      (* The clause returns a function. Give its body the original result
         type and forward the slots that the case tree bound for other rows. *)
      let rec suffix slots = function
        | argument :: rest when argument.Session.exposed_slot >= first_slot ->
            suffix (argument.exposed_slot :: slots) rest
        | prefix -> (slots, prefix)
      in
      let slots, exposed = suffix [] p.Session.exposed in
      let target = Session.refresh e ctx expected in
      let[@tail_mod_cons] rec forward level = function
        | Term.Body term ->
            let apply term slot =
              Term.App (term, Term.Var (level - 1 - slot))
            in
            Term.Body (List.fold_left apply term slots)
        | Term.Bound (term, next) -> Term.Bound (term, forward (level + 1) next)
        | _ -> raise (Term.Internal "clause body introduced a case split")
      in
      forward ctx.Context.level
        (body e { p with Session.target; Session.exposed } ctx row.rhs)

and body e p ctx (rhs : Session.rhs) =
  if p.Session.boundaries <> [] && rhs.Session.rewrites <> [] then
    Session.unsupported e rhs.node.token
      "rewrite or with in a clause that binds an interval variable for a path";
  match rhs.rewrites with
  | equation :: rest ->
      e.Session.hooks.rewriting e p ctx equation
        { rhs with Session.rewrites = rest }
  | [] when rhs.node.using_ = [] -> finish_body e p ctx rhs
  | [] ->
      let names = ref (Scope.no_names ()) in
      let binding (ctx, definitions) (pattern, expression) =
        let term, type_ = Expression.infer e ctx expression in
        let term, type_ = Heads.insert_implicit e ctx term type_ in
        Metas.settle e;
        let tree =
          Operators.tree_of ~sections:false ~constructors:true e ctx pattern
        in
        let value = Session.eval e ctx term in
        let base = Session.define e ctx "" (Term.explicit "") type_ value in
        let current = ref base in
        let definitions = ref (term :: definitions) in
        let seen = ref (Session.Spellings.of_list []) in
        let rec rebase offset = function
          | Term.Var 0 -> Term.Var offset
          | Term.Proj (value, field, projection) ->
              Term.Proj (rebase offset value, field, projection)
          | _ -> raise (Term.Internal "using projection")
        in
        Binders.visit_pattern
          ~irrelevant_error:
            (Some "an irrelevant record field in a using binding") e base tree
          (Term.Var 0) type_ (fun token name _ term type_ ->
            (* An instance field that is not written binds no name. *)
            if name <> "" then (
              if Session.Spellings.mem name !seen then
                Session.fail e token ("repeated pattern variable: " ^ name);
              seen := Session.Spellings.add name !seen;
              names := Scope.Names.add name token !names;
              let term =
                rebase (!current.Context.level - base.Context.level) term
              in
              let value = Session.eval e !current term in
              current :=
                Session.define e !current name (Term.explicit name) type_ value;
              definitions := term :: !definitions));
        (!current, !definitions)
      in
      let ctx, definitions = List.fold_left binding (ctx, []) rhs.node.using_ in
      let inline_names =
        rhs.inline_names
        |> List.filter (fun (name, _) -> not (Scope.Names.mem name !names))
        |> Scope.Names.fold
             (fun name token captures -> (name, token) :: captures)
             !names
      in
      let tree = finish_body e p ctx { rhs with Session.inline_names } in
      List.fold_left (fun tree term -> Term.Bound (term, tree)) tree definitions

and finish_body e p ctx (rhs : Session.rhs) =
  let node = rhs.Session.node in
  if node.Session.withs <> [] then (
    (* An inline continuation carries a where block to the final match. Over
       an ordinary with, the block scopes over the with-expressions only. *)
    (match node.where_ with
    | None | Some (Parse.Local_where _) -> ()
    | Some (Parse.Named_where _) ->
        Session.unsupported e node.token "a named where module on a with clause");
    e.Session.hooks.with_abstraction e p ctx rhs)
  else (
    node.used <- true;
    match node.body with
    | None
      when match e.clause_mode with Session.Absurd_rest _ -> true | _ -> false
      ->
        Term.Unreachable
    | None ->
        Session.fail e node.token
          "this clause has no right-hand side and no absurd pattern"
    | Some expr -> (
        let leaf ctx =
          let outer = e.Session.clause_source in
          e.clause_source <- This p;
          let term =
            match Expression.check_clause_body e ctx p node expr with
            | value ->
                e.clause_source <- outer;
                value
            | exception exn ->
                e.clause_source <- outer;
                raise exn
          in
          check_boundaries e p ctx expr.first term;
          Term.Body term
        in
        match node.where_ with
        | None -> leaf ctx
        | Some (Parse.Local_where declarations) ->
            e.hooks.local_block e ctx declarations leaf
        | Some (Parse.Named_where module_) ->
            let public = public_owner e p.owner in
            e.hooks.named_where e ~public ~defer_export:true ~outer:p.flexible
              ctx module_ leaf))
