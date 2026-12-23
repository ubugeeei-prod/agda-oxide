module Fields = Copatterns_projected_clauses
module Paths = Copatterns_path_fields

(* A field that no clause gave. [infer] finds its value once the given fields
   are defined, if a tactic can. *)
type missing = {
  auxiliary : int;
  message : string;
  infer : (unit -> Term.tree) option;
}

type t = {
  missing : missing list;
  boundaries : Session.Record_boundary.t list;
  (* In the order their fields are first given. *)
  parts : Paths.part list;
}

(* The faces of a path that an interval pattern opened, in the scope before
   it. *)
type face = {
  outer : Session.ctx;
  family : Term.value;
  left : Term.value;
  right : Term.value;
}

(* The function to define by the fields of its result. *)
type target = {
  state : Session.state;
  id : int;
  (* The scope of the definition. *)
  enclosing : Session.ctx;
  owner : Fields.owner;
  parameters : Term.value list;
  (* Whether a value of the record cannot be unfolded to its constructor. *)
  is_lazy : bool;
  faces : face list;
}

let rec open_result (e : Session.state) (ctx : Session.ctx) type_ =
  match Eval.force e.core type_ with
  | Term.VPi (binder, domain, closure) ->
      let variable = Term.VRigid (ctx.level, []) in
      open_result e
        (Session.bind e ctx "" binder domain)
        (Eval.instantiate e.core closure variable)
  | result -> (ctx, result)

(* Each interval pattern opens a path before the projection selects a field.
   Retain both faces of each dimension for the completed body, innermost
   first. *)
let rec open_paths (e : Session.state) head ctx type_ faces =
  let ctx, result = open_result e ctx type_ in
  match Session.path_type e result with
  | None -> (ctx, result, faces)
  | Some (_, family, left, right) ->
      Term.tick e.core;
      let interval = Session.interval_type e head in
      open_paths e head
        (Session.bind e ctx "" (Term.explicit "") interval)
        (Eval.apply e.core family (Term.VRigid (ctx.level, [])))
        ({ outer = ctx; family; left; right } :: faces)

let open_target (e : Session.state) (enclosing : Session.ctx) id name head =
  let type_ = ref (Term.global e.core id).Term.type_value in
  for slot = 0 to enclosing.level - 1 do
    type_ :=
      Session.instantiate_pi e !type_ (Context.slot_value e.core enclosing slot)
  done;
  let ctx, result, faces = open_paths e head enclosing !type_ [] in
  let not_a_record () =
    Session.fail e head
      (Printf.sprintf
         "%s cannot be defined by projections: its result type %s is not a \
          record type"
         name
         (Session.show e ctx result))
  in
  let record, info, spine =
    match result with
    | Term.VDef (record, spine) -> (
        match Session.datatype_of e record with
        | Some info when info.Term.record && info.defined ->
            (record, info, spine)
        | _ -> not_a_record ())
    | _ -> not_a_record ()
  in
  let is_lazy =
    (not info.Term.eta) || Session.Ids.mem e.session.coinductive record
  in
  (* A record that clauses can match on without eta could then tell a value
     by copatterns from its constructor. *)
  if is_lazy && not (Session.Ids.mem e.session.unmatchable record) then
    Session.fail e head
      (Printf.sprintf "Copattern matching is disabled for record %s"
         (Term.short_name (Term.global e.core record).Term.name));
  let arity = ctx.level - enclosing.level in
  let owner = { Fields.name; head; ctx; arity; result; record; info } in
  let parameters =
    Context.take info.parameters (Session.arguments_of_spine e spine)
  in
  { state = e; id; enclosing; owner; parameters; is_lazy; faces }

let rec bind_all count tree =
  if count = 0 then tree else bind_all (count - 1) (Term.Bind tree)

(* The definition applied to its arguments, whose projections are the earlier
   fields. *)
let self_value { state = e; id; owner = { ctx; _ }; _ } =
  let rec apply value slot =
    if slot = ctx.level then value
    else
      apply
        (Eval.apply e.core value (Context.slot_value e.core ctx slot))
        (slot + 1)
  in
  apply (Eval.eval e.core [] (Term.Def id)) 0

let self_applied { owner = { ctx; _ }; _ } id =
  let rec apply term slot =
    if slot = ctx.level then term
    else apply (Term.App (term, Term.Var (ctx.level - 1 - slot))) (slot + 1)
  in
  apply (Term.Def id) 0

let constructor_type { state = e; owner; parameters; _ } =
  let constructor = Term.global e.core owner.info.constructors.(0) in
  List.fold_left (Session.instantiate_pi e) constructor.Term.type_value
    parameters

(* What supplies a field that no clause gives. *)
type omission =
  | By_instance
  | By_tactic
  (* An empty argument, after the given clauses are checked. See
     [Copatterns.refute_missing]. *)
  | By_absurdity

(* What supplies each field, or [None] for a given one. Only omitted fields
   need the constructor binders. Supplied fields are checked against their
   instantiated projection types. *)
let find_omissions target groups =
  let core = target.state.core in
  let omissions =
    Array.map
      (fun group -> if Fields.is_given group then None else Some By_absurdity)
      groups
  in
  let note index (binder : Term.binder) =
    if Option.is_some omissions.(index) then
      if binder.visibility = Term.Instance then
        omissions.(index) <- Some By_instance
      else if Option.is_some binder.tactic then
        omissions.(index) <- Some By_tactic
  in
  let rec visit index type_ =
    match Eval.force core type_ with
    | Term.VPi (binder, _, closure) when index < Array.length groups ->
        note index binder;
        visit (index + 1)
          (Eval.instantiate core closure (Term.VRigid (index, [])))
    | _ -> ()
  in
  if Array.exists Option.is_some omissions then
    visit 0 (constructor_type target);
  omissions

(* A dependent pair can duplicate proofs from earlier fields. Retain completed
   names when forming its auxiliary signatures. The current group and every
   operand still undergo readback. *)
let quote_signature { state = { core; _ }; owner; is_lazy; _ } type_ =
  let retains_names =
    Array.length owner.info.projections = 2
    && (not is_lazy)
    && core.call_inference = Term.Unique
    && core.faces.path < 0
    && (not (core.scope.reading_line || core.scope.reading_endpoint))
    && core.scope.completed_globals > 0
  in
  let quote = if retains_names then Eval.quote_let else Eval.quote_signature in
  quote core owner.ctx.level type_

(* Declare the function that defines a field. Instance search defines an
   omitted instance field at once. *)
let declare_field target self omissions index projection =
  let { state = e; enclosing; owner; parameters; _ } = target in
  let type_ =
    List.fold_left (Session.instantiate_pi e)
      (Term.global e.core projection).Term.type_value (parameters @ [ self ])
  in
  let auxiliary =
    Session.add_function e enclosing
      (Fields.auxiliary_name e owner index)
      (Context.close_above enclosing.level owner.ctx
         (quote_signature target type_))
  in
  if Session.Ids.mem e.session.erased projection then
    Session.Ids.replace e.session.erased auxiliary ();
  if Session.Ids.mem e.session.irrelevant projection then
    Session.Ids.replace e.session.irrelevant auxiliary ();
  (if omissions.(index) = Some By_instance then
     let evidence =
       Instances.resolve e owner.ctx owner.head
         ~irrelevant:(Term.irrelevant_field owner.info index)
         type_
     in
     Session.install e auxiliary (bind_all owner.ctx.level (Term.Body evidence)));
  auxiliary

(* Keep that the eager body of a visible binary record passes every binder to
   both auxiliaries in order. *)
let remember_pair_call { state = e; id; owner; _ } source auxiliaries =
  let { Fields.ctx; record; info; _ } = owner in
  if
    Array.length auxiliaries = 2
    && ctx.level > 0 && ctx.level <= 32
    && not (Term.irrelevant_field info 0 || Term.irrelevant_field info 1)
  then
    let global = Term.global e.core id in
    if not global.Term.sealed then
      global.call_plan <-
        Term.Pair_call
          {
            source;
            arity = ctx.level;
            record;
            first = auxiliaries.(0);
            second = auxiliaries.(1);
          }

(* Define the function by the functions of its fields. *)
let install_body ~path_field target auxiliaries =
  let { state = e; id; owner; is_lazy; faces; _ } = target in
  let { Fields.ctx; record; info; _ } = owner in
  (* An irrelevant field holds the one erased value, whatever its clauses
     say; they are checked all the same. *)
  let fields =
    Array.mapi
      (fun index auxiliary ->
        if Term.irrelevant_field info index then Term.erased else auxiliary)
      auxiliaries
  in
  (* A projected path can use a sibling field at the same point, even after
     applying a field to arguments. Keep every nested copattern lazy so
     selecting one field cannot re-enter its caller. *)
  if is_lazy || path_field || faces <> [] then
    let fields = Iarray.of_array fields in
    Session.install e id
      (bind_all ctx.level (Term.Copattern { record; fields }))
  else (
    Session.Ids.replace e.session.copattern_fields id (record, fields);
    let field_term field =
      if field = Term.erased then Term.Def field else self_applied target field
    in
    let body =
      Array.fold_left
        (fun body field -> Term.App (body, field_term field))
        (Term.Con info.constructors.(0))
        fields
    in
    let source = bind_all ctx.level (Term.Body body) in
    Session.install e id source;
    remember_pair_call target source auxiliaries)

(* Agda's [inferMissingClause]: a field with a tactic that no clause defines is
   the solution its tactic finds, once the given fields are defined. Its
   earlier fields are projections of the definition. *)
let infer_field target index () =
  let { state = e; owner = { ctx; head; info; _ }; _ } = target in
  let self = self_value target in
  let rec field position type_ =
    match Eval.force e.core type_ with
    | Term.VPi (binder, domain, closure) when position = index ->
        Metas.omitted_meta e ctx head binder closure domain
    | Term.VPi (_, _, closure) ->
        let earlier =
          Eval.project e.core self position info.projections.(position)
        in
        field (position + 1) (Eval.instantiate e.core closure earlier)
    | _ -> raise (Term.Internal "record constructor telescope")
  in
  bind_all ctx.level (Term.Body (field 0 (constructor_type target)))

let missing_fields target omissions auxiliaries =
  let { state = e; owner; _ } = target in
  let missing index infer =
    let message =
      Printf.sprintf
        "incomplete pattern matching: no clause defines the field %s of %s"
        (Fields.field_name e owner index)
        owner.name
    in
    Some { auxiliary = auxiliaries.(index); message; infer }
  in
  List.filter_map Fun.id
    (List.mapi
       (fun index omission ->
         match omission with
         | None | Some By_instance -> None
         | Some By_tactic -> missing index (Some (infer_field target index))
         | Some By_absurdity -> missing index None)
       (Array.to_list omissions))

let record_boundaries target auxiliaries =
  let { Fields.ctx; record; info; _ } = target.owner in
  let body = self_applied target target.id in
  List.map
    (fun { outer; family; left; right } : Session.Record_boundary.t ->
      let later = ctx.level - outer.level - 1 in
      {
        outer;
        later;
        family;
        body;
        left;
        right;
        record;
        info;
        auxiliaries;
        by_clause = [];
      })
    target.faces

let field_parts { state = e; owner; _ } (groups : Fields.group array)
    auxiliaries =
  let part index (group : Fields.group) : Paths.part =
    let auxiliary = auxiliaries.(index) in
    {
      index;
      auxiliary;
      name = Fields.auxiliary_name e owner index;
      token = group.field_token;
      irrelevant = Session.Ids.mem e.session.irrelevant auxiliary;
      first = group.first;
      last = group.last;
      clauses = List.rev group.clauses;
    }
  in
  Array.to_list (Array.mapi part groups)
  |> List.filter (fun (part : Paths.part) -> part.clauses <> [])
  |> List.sort (fun (left : Paths.part) (right : Paths.part) ->
         Int.compare left.first right.first)

(* Split the clauses of [id] by the field they define, declare a function for
   each field, and make [id] the constructor applied to those functions. *)
let plan ~path_field e enclosing id name head clauses =
  let target = open_target e enclosing id name head in
  let groups = Fields.group e target.owner clauses in
  let omissions = find_omissions target groups in
  let self = self_value target in
  let auxiliaries =
    Array.mapi
      (declare_field target self omissions)
      target.owner.info.projections
  in
  install_body ~path_field target auxiliaries;
  {
    missing = missing_fields target omissions auxiliaries;
    boundaries = record_boundaries target auxiliaries;
    parts = field_parts target groups auxiliaries;
  }
