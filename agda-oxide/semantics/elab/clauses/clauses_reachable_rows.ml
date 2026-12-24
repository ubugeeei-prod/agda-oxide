module Checked = Clauses_checked_bodies

let name_slots, shadowed_constructors =
  Clauses_refinement.(name_slots, shadowed_constructors)

let inexact_clause, public_owner =
  Clauses_proof_elimination.(inexact_clause, public_owner)

(* A dot pattern's term must equal the value its position is forced to. *)
let check_dots (e : Session.state) ctx (row : Session.row) =
  List.iter
    (fun ((expr : Parse.expr), slot) ->
      match expr.form with
      | Parse.Underscore -> ()
      | _ ->
          let binder = Context.slot_binder ctx slot in
          let ctx = Context.argument_scope binder ctx in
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

(* The slots of the arguments from [first_slot] on, oldest first, and the
   arguments before them. *)
let forwarded_slots first_slot exposed =
  let rec split slots = function
    | argument :: rest when argument.Session.exposed_slot >= first_slot ->
        split (argument.exposed_slot :: slots) rest
    | before -> (slots, before)
  in
  split [] exposed

(* Apply the body of a clause to [slots], over a context of size [level]. A
   body that splits further raises [error]. *)
let[@tail_mod_cons] rec forward ~error slots level = function
  | Term.Body term ->
      let apply term slot = Term.App (term, Term.Var (level - 1 - slot)) in
      Term.Body (List.fold_left apply term slots)
  | Term.Bound (term, next) ->
      Term.Bound (term, forward ~error slots (level + 1) next)
  | _ -> raise error

(* Call the function that [helper] made of the row's clause. *)
let call_clause_function e (p : Session.problem) ctx (row : Session.row)
    ~parameters ~initial_level helper =
  let rec mark_used (node : Session.node) =
    node.used <- true;
    List.iter mark_used node.children
  in
  mark_used row.rhs.node;
  let apply call slot =
    Term.App (call, Term.Var (ctx.Context.level - 1 - slot))
  in
  let free =
    List.fold_left apply (Term.Def helper) (List.init parameters Fun.id)
  in
  (* A with-function exposes parameters and aliases that already
     existed before compilation. Only newly bound arguments remain. *)
  let call =
    List.fold_right
      (fun exposed call ->
        let slot = exposed.Session.exposed_slot in
        if slot < initial_level then call else apply call slot)
      p.exposed free
  in
  if not (Kernel.verify e ctx call p.target) then
    Session.fail e row.rhs.node.token
      "the checked clause does not have the branch's type";
  Term.Body call

(* Move a chain of projections of variable 0 to the variable [offset]. *)
let rec rebase offset = function
  | Term.Var 0 -> Term.Var offset
  | Term.Proj (value, field, projection) ->
      Term.Proj (rebase offset value, field, projection)
  | _ -> raise (Term.Internal "using projection")

(* Bind the pattern of [using pattern ← expression] in the context. Add the
   terms of its variables to [definitions], newest first, and its names to
   [names]. *)
let using_binding e names (ctx, definitions) (pattern, expression) =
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
  Binders.visit_pattern
    ~irrelevant_error:(Some "an irrelevant record field in a using binding") e
    base tree (Term.Var 0) type_ (fun token name _ term type_ ->
      (* An instance field that is not written binds no name. *)
      if name <> "" then (
        if Session.Spellings.mem name !seen then
          Session.fail e token ("repeated pattern variable: " ^ name);
        seen := Session.Spellings.add name !seen;
        names := Scope.Names.add name token !names;
        let term = rebase (!current.Context.level - base.Context.level) term in
        let value = Session.eval e !current term in
        current :=
          Session.define e !current name (Term.explicit name) type_ value;
        definitions := term :: !definitions));
  (!current, !definitions)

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
        | exception Checked.Unmatched -> finish_rhs e p ctx row)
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
          call_clause_function e p ctx row ~parameters ~initial_level helper)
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
    Checked.instantiate_checked e p ctx ~expected ~row_bindings:row.bindings
      checked
  in
  let tree =
    match (first_slot, forwarded) with
    | None, 0 -> tree
    | Some first_slot, forwarded ->
        let slots, _ = forwarded_slots first_slot p.exposed in
        if List.compare_length_with slots forwarded <> 0 then
          raise Checked.Unmatched;
        forward ~error:Checked.Unmatched slots ctx.Context.level tree
    | None, _ -> raise Checked.Unmatched
  in
  (match (p.boundaries, row.trailing, row.rhs.node.body, tree) with
  | [], _, _, _ -> ()
  | _ :: _, Session.As_written, Some expr, Term.Body term ->
      Clauses_boundaries.check_boundaries e p ctx expr.first term
  | _ -> raise Checked.Unmatched);
  row.rhs.node.used <- true;
  tree

and finish_rhs e p ctx (row : Session.row) =
  match row.trailing with
  | Session.As_written | Session.Let_binding -> body e p ctx row.rhs
  | Session.Forward { first_slot; expected } ->
      (* The clause returns a function. Give its body the original result
         type and forward the slots that the case tree bound for other rows. *)
      let slots, exposed = forwarded_slots first_slot p.Session.exposed in
      let target = Session.refresh e ctx expected in
      let error = Term.Internal "clause body introduced a case split" in
      forward ~error slots ctx.Context.level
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
      let ctx, definitions =
        List.fold_left (using_binding e names) (ctx, []) rhs.node.using_
      in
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
          Clauses_boundaries.check_boundaries e p ctx expr.first term;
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
