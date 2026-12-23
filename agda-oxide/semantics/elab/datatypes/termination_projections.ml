(* The parameters and the index of the field that a projection reads from an
   inductive record. Forcing a coinductive value does not make it smaller, so
   the projections of a coinductive record have no answer. *)
let canonical_projection (e : Session.state) id =
  match Session.Ids.find_opt e.session.fields id with
  | None -> None
  | Some (record, field) -> (
      match Session.datatype_of e record with
      | Some
          {
            Term.record = true;
            defined = true;
            parameters;
            projections;
            irrelevant;
            _;
          }
        when (not (Session.Ids.mem e.session.coinductive record))
             && field >= 0
             && field < Array.length projections
             && field < Array.length irrelevant
             && projections.(field) = id
             && not irrelevant.(field) ->
          Some (parameters, field)
      | _ -> None)

(* A pattern binder may introduce a field function after the group starts. It
   cannot call the group if its entire body only projects the last slot
   through checked, earlier fields. The reference scan still visits every
   argument of the application. *)
let only_projects (state : Session.state) boundary id =
  let core = state.core in
  Term.tick core;
  let entry = Term.global core id in
  let is_checked_field field =
    field >= 0 && field < boundary && not (Term.global core field).Term.sealed
  in
  let rec projects_last depth = function
    | Term.Proj (record, slot, field) when depth < 32 && is_checked_field field
      -> (
        Term.tick core;
        match canonical_projection state field with
        | Some (_, index) when index = slot -> projects_last (depth + 1) record
        | _ -> false)
    | Term.Var 0 -> true
    | _ -> false
  in
  let rec body arity tree =
    Term.tick core;
    match tree with
    | Term.Bind rest when arity < 128 -> body (arity + 1) rest
    | Term.Body (Term.Proj _ as term) when arity > 0 -> projects_last 0 term
    | _ -> false
  in
  match entry.Term.definition with
  | Term.Function { tree = Some tree; builtin = None; _ } when not entry.sealed
    ->
      body 0 tree
  | _ -> false

(* Section applications can copy a field before a local open binds its
   receiver. Every intervening copy must still expect that same field's
   receiver. Stop at any earlier binding or abstract boundary. *)
let rec forwards_field (e : Session.state) field id =
  id = field
  || id >= 0
     && (not (Term.global e.core id).Term.sealed)
     && (not (Session.Ids.mem e.session.bound_copies id))
     &&
     match Session.projection_site e id with
     | Some (origin, _) when origin = field ->
         Term.tick e.core;
         let source = Session.copied_from e.session id in
         source < id && forwards_field e field source
     | _ -> false

(* The argument after the parameters, and those that follow it. *)
let rec receiver core parameters arguments =
  match arguments with
  | record :: rest when parameters = 0 -> Some (record, rest)
  | _ :: rest when parameters > 0 ->
      Term.tick core;
      receiver core (parameters - 1) rest
  | _ -> None

(* A definition that forwards to a field of [f x], for a parameter [f]. *)
type forwarding = {
  (* How many arguments the definition takes. *)
  arity : int;
  (* The position of [f] among them. *)
  position : int;
  (* The arguments [x] of [f]. *)
  inputs : Term.term list;
}

(* The group's definitions are withheld during comparison. Read only the
   argument position and the applications in the saved forwarding body. *)
let captured_receiver (e : Session.state) functions id ~field ~parameters =
  let body =
    List.find_map
      (fun (member, _, _, tree) ->
        Term.tick e.core;
        if member = id then Termination_inline.inline_body 0 tree else None)
      functions
  in
  match body with
  | None -> None
  | Some (arity, body) -> (
      let head, arguments = Term.spine_view [] body in
      match (head, receiver e.core parameters arguments) with
      | Term.Def origin, Some (record, []) when origin = field -> (
          match Term.spine_view [] record with
          | Term.Var index, (_ :: _ as inputs) when index < arity ->
              Some { arity; position = arity - 1 - index; inputs }
          | _ -> None)
      | _ -> None)
