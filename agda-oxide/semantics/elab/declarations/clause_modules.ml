(* The named where module of a clause, seen from outside the clause. The clause
   sees local names over all of its slots. Exported names take only the pattern
   variables and reconstruct the arguments that matching refined. *)

(* Whether every slot of [clause] from [outer] on is still a variable. *)
let has_only_variables ~outer (clause : Context.t) =
  let rec all count bound =
    count = 0
    ||
    match bound with
    | is_variable :: rest -> is_variable && all (count - 1) rest
    | [] -> false
  in
  all (clause.level - outer) clause.bound

type telescope = {
  context : Context.t;  (** the outer slots and then the pattern variables *)
  arguments : Term.term list;
      (** the slots of the clause after the outer ones, in [context] *)
}

(* Abstract the live slots of [clause] from [outer] on.

   A case tree may split an earlier argument last, allocating its
   fields after later binders that depend on them. Visit constructor
   arguments in source order and abstract each live slot only once. *)
let pattern_variables (e : Session.state) token ~outer (clause : Context.t) =
  let core = e.core in
  let context = ref (Context.truncate clause outer) in
  let positions = ref (List.init outer (fun slot -> (slot, slot))) in
  let rename value =
    try
      Rename.rename core (-1) !context.Context.level clause.level !positions
        value
    with Exit ->
      Session.unsupported e token
        "a named where module with a reordered dependent telescope"
  in
  let seen = Array.make (clause.level - outer) false in
  let is_new slot =
    slot >= outer && slot < clause.level
    && (not seen.(slot - outer))
    && Context.slot_bound clause slot
  in
  let bind slot =
    if is_new slot then (
      seen.(slot - outer) <- true;
      let binder = Context.slot_binder clause slot in
      let current = !context in
      let type_ =
        Eval.eval core current.Context.env
          (rename (Context.slot_type clause slot))
      in
      (* This telescope becomes the public signature of the helper.
         Keep the same family calls as in the refined slot types. *)
      context :=
        Context.bind ~quote:Eval.quote_signature core current binder.name binder
          type_;
      positions := (slot, current.level) :: !positions)
  in
  let rec bind_all (values : Term.operand list) =
    match values with
    | [] -> ()
    | value :: rest -> (
        let value = Eval.force_operand core value in
        Term.tick core;
        match value with
        | VRigid (slot, []) ->
            bind slot;
            bind_all rest
        | VCon (_, fields) -> bind_all (List.rev_append fields rest)
        | _ -> bind_all rest)
  in
  for slot = outer to clause.level - 1 do
    Term.tick core;
    if Context.slot_bound clause slot then bind slot
    else
      match Context.slot_value core clause slot with
      | VCon (_, fields) -> bind_all (List.rev fields)
      | _ -> ()
  done;
  let arguments =
    List.init (clause.level - outer) (fun offset ->
        rename (Context.slot_value core clause (outer + offset)))
  in
  { context = !context; arguments }

(* A function over the pattern variables that calls [id], which takes every
   slot of the clause. *)
let add_wrapper (e : Session.state) token ~outer { context; arguments } id =
  let original = Term.global e.core id in
  (match original.definition with
  | Function _ -> ()
  | _ ->
      Session.unsupported e token
        "a named where module exporting a non-function declaration with \
         matching");
  let apply (head, type_) argument =
    ( Term.App (head, argument),
      Session.instantiate_pi e type_ (Session.eval e context argument) )
  in
  let body, type_ =
    List.fold_left apply (Session.global_reference e context id outer) arguments
  in
  let type_ = Context.close context (Session.quote_type e context type_) in
  let rec bind_slots count tree =
    if count = 0 then tree else bind_slots (count - 1) (Term.Bind tree)
  in
  Term.add_global e.core ~name:original.name ~type_
    ~type_value:(Eval.eval e.core [] type_)
    (Function
       {
         tree = Some (bind_slots context.level (Body body));
         constant = None;
         builtin = None;
       })

(* The [contents] of a where module in [clause], for use at level [outer]. *)
let export e ~outer (clause : Context.t) token contents =
  if has_only_variables ~outer clause then Imports.retag outer contents
  else
    let telescope = pattern_variables e token ~outer clause in
    let added = telescope.context.level - outer in
    let rec export_entity (entity : Session.entity) : Session.entity =
      match entity with
      | Global ({ id; prefix; parameters; reexported = false } as entry)
        when prefix = clause.level ->
          let id = add_wrapper e token ~outer telescope id in
          Global
            { entry with id; prefix = outer; parameters = parameters + added }
      | Notation notation ->
          Notation { notation with target = export_entity notation.target }
      | Erased_alias target -> Session.erase_alias (export_entity target)
      | other -> other
    in
    Imports.retag outer (Scope.map contents export_entity)
