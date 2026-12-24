module Telescope = Records_telescope
module Transport = Records_transport

type t = {
  (* The record applied to its parameters. *)
  record_type : Term.value;
  ids : int array;
  transport : Transport.t;
  (* The projections by name, as the record's module holds them. *)
  names : Session.entity Scope.t;
}

(* A value of the record over its parameters, bound after them. *)
type receiver = {
  record_type : Term.value;
  with_record : Session.ctx;
  value : Term.value;
}

let receiver (record : Telescope.record) =
  let e = record.state and parameters = record.parameters in
  let rec apply value slot =
    if slot = parameters.level then value
    else
      let parameter = Context.slot_value e.core parameters slot in
      apply (Eval.apply e.core value parameter) (slot + 1)
  in
  let record_type = apply (Eval.eval e.core [] (Term.Def record.id)) 0 in
  {
    record_type;
    with_record = Session.bind e parameters "" (Term.explicit "r") record_type;
    value = Term.VRigid (parameters.level, []);
  }

(* Under --erasure, projection types erase all parameters but retain the
   receiver. Only --erase-record-parameters extends this rule to ordinary
   definitions in the record module. *)
let projection_context (record : Telescope.record) =
  if Options.erasure record.state.options then
    Context.erase_from 0 record.parameters
  else record.parameters

(* The type of a field over the receiver. A first field that keeps its
   written type only shifts past the receiver. *)
let field_term (e : Session.state) receiver transport ~index
    (field : Telescope.field) field_type =
  if
    index = 0
    && Telescope.keeps_written_type e field.type_ field_type
    && not (Transport.is_active transport)
  then
    Quotation.map_variables ~lambda_annotations:true e.core
      (fun depth index -> Term.Var (depth + index + 1))
      field.type_
  else Session.quote_type e receiver.with_record field_type

let add_projection (record : Telescope.record) receiver spelling field_term =
  let e = record.state in
  let record_name = Session.text e record.name in
  let domain = Session.quote_type e record.parameters receiver.record_type in
  let projection =
    Datatypes.add_global e
      ~name:(record_name ^ "." ^ spelling)
      ~type_:
        (Context.close_hidden
           (projection_context record)
           (Term.Pi (Term.explicit "r", domain, field_term)))
      (Term.Function
         { Term.tree = None; Term.constant = None; Term.builtin = None })
  in
  Session.note_declaration e
    ~module_name:(Session.qualified e record_name)
    spelling projection;
  projection

let register_instance (e : Session.state) receiver (field : Telescope.field)
    projection field_type =
  match field.registration with
  | Telescope.Ordinary -> ()
  | Telescope.Instance ->
      Instances.register_projection e field.token projection
        receiver.with_record.level field_type
  | Telescope.Overlap ->
      Session.Ids.replace e.session.overlap projection Session.Field_overlap

let note_attributes (record : Telescope.record) receiver ~index
    (field : Telescope.field) projection field_type =
  let e = record.state and binder = field.binder in
  let global = Term.global e.core projection in
  global.Term.declared_fixity <-
    Option.map Session.reflected_fixity
      (Session.Names.find_opt binder.name record.fixities);
  (* Proper projections retain their status even when projection-like
     optimisation is disabled. Irrelevant projections keep parameters. *)
  if not binder.irrelevant then
    global.projection_status <- Term.Projection_at record.parameters.level;
  register_instance e receiver field projection field_type;
  Session.Ids.replace e.session.fields projection (record.id, index);
  Session.Ids.replace e.session.field_names projection ();
  (* The projection of a field in Prop is a proof, so it can be used wherever
     its type can. *)
  if
    binder.irrelevant
    && not (Session.proposition e receiver.with_record field_type)
  then Session.Ids.replace e.session.irrelevant projection ();
  (* The projection of an erased field is an erased definition. *)
  if binder.erased || e.compile_time > 0 then
    Session.Ids.replace e.session.erased projection ()

(* A projection takes the parameters and the receiver, and projects. *)
let install (record : Telescope.record) ~index projection =
  let rec bind count tree =
    if count = 0 then tree else bind (count - 1) (Term.Bind tree)
  in
  Session.install record.state projection
    (bind
       (record.parameters.level + 1)
       (Term.Body (Term.Proj (Term.Var 0, index, projection))))

let scope_entry (record : Telescope.record) spelling projection =
  let prefix = record.outer.level in
  Scope.entry
    (Session.global_entity projection prefix
       (record.parameters.level + 1 - prefix))
    (Telescope.field_fixity record spelling)

let declare (record : Telescope.record) (telescope : Telescope.t) =
  let e = record.state in
  let receiver = receiver record in
  let transport = Transport.start record telescope in
  let ids = Array.make (List.length telescope.fields) 0 in
  let declare_field (env, names) index (field : Telescope.field) =
    let spelling = field.binder.name in
    (* In [env] the earlier fields are projections of the receiver. *)
    let field_type = Eval.eval e.core env field.type_ in
    let field_term = field_term e receiver transport ~index field field_type in
    if Transport.is_active transport then
      transport.fields.(index) <-
        Transport.field_transport record transport
          ~with_record:receiver.with_record ~projections:ids
          ~first:(List.hd telescope.fields) ~index field field_term;
    let projection = add_projection record receiver spelling field_term in
    ids.(index) <- projection;
    note_attributes record receiver ~index field projection field_type;
    install record ~index projection;
    let operand_raw = Eval.project e.core receiver.value index projection in
    ( { Term.operand_raw } :: env,
      Scope.add names spelling (scope_entry record spelling projection) )
  in
  let _, (_, names) =
    List.fold_left
      (fun (index, declared) field ->
        (index + 1, declare_field declared index field))
      (0, (record.parameters.env, Scope.empty ()))
      telescope.fields
  in
  { record_type = receiver.record_type; ids; transport; names }
