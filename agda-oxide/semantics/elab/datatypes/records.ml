module Telescope = Records_telescope
module Projections = Records_projections

let rec mentions_global id = function
  | Term.Def other | Term.Con other -> other = id
  | Term.Var _ | Term.Meta _ | Term.Lit _ -> false
  | Term.Lam (_, body) -> mentions_global id body
  | Term.Pi (_, domain, body) ->
      mentions_global id domain || mentions_global id body
  | Term.App (fn, argument) ->
      mentions_global id fn || mentions_global id argument
  | Term.Proj (record, _, _) -> mentions_global id record
  | Term.Sort (Term.Universe level | Term.Proposition level | Term.Strict level)
    ->
      mentions_global id level
  | Term.Sort
      ( Term.Omega _ | Term.Strict_omega _ | Term.Proposition_omega _
      | Term.Interval_universe | Term.Level_universe | Term.Size_universe ) ->
      false

(* The constructor's type: the fields, then the record applied to its
   parameters. *)
let constructor_type (record : Telescope.record) fields =
  let level = record.parameters.level and count = List.length fields in
  let rec apply term slot =
    if slot = level then term
    else apply (Term.App (term, Term.Var (level + count - 1 - slot))) (slot + 1)
  in
  List.fold_right
    (fun (field : Telescope.field) body ->
      Term.Pi (field.binder, field.type_, body))
    fields
    (apply (Term.Def record.id) 0)

let add_constructor (record : Telescope.record) (telescope : Telescope.t) =
  let e = record.state and parameters = record.parameters in
  (* Erase the record's own constructor parameters, leaving enclosing modules
     and the field telescope unchanged. *)
  let hidden =
    if Options.erasure e.options then
      Context.erase_from record.outer.level parameters
    else parameters
  in
  let closed =
    Context.close_hidden hidden (constructor_type record telescope.fields)
  in
  let name =
    match telescope.directives.constructor with
    | Some { constructor_token; _ } -> Session.text e constructor_token
    | None -> Session.text e record.name ^ ".constructor"
  in
  let count = List.length telescope.fields in
  let constructor =
    Datatypes.add_global e ~name ~type_:closed
      (Term.Constructor
         {
           Term.datatype = record.id;
           ordinal = 0;
           parameters = parameters.level;
           fields = count;
           index_fields = None;
         })
  in
  (* The record constructor already carries the written field domains. *)
  if count > 0 then
    Session.Ids.replace e.session.constructor_signatures constructor closed;
  if e.compile_time > 0 then Session.Ids.replace e.session.erased constructor ();
  constructor

(* Whether values of the record are equal when their fields are, whether a
   clause can match on them, and how recursion through them is guarded. *)
let complete (record : Telescope.record) (info : Term.datatype)
    (telescope : Telescope.t) =
  let e = record.state and id = record.id in
  let { Telescope.eta; pattern; inductive; coinductive; _ } =
    telescope.directives
  in
  (* A coinductive record is declared recursive as well. *)
  Positivity.complete ~inductive:(inductive || coinductive)
    ~eta_policy:
      (if coinductive || eta <> None then Session.Fixed_eta
       else if pattern then Session.Infer_eta_with_pattern
       else Session.Infer_eta)
    e record.token [| record.token |] id;
  let recursive =
    List.exists
      (fun (field : Telescope.field) -> mentions_global id field.type_)
      telescope.fields
  in
  let mark table = Session.Ids.replace table id () in
  (* Until the group's positivity check determines guardedness, keep eta off
     for direct recursion.
     A coinductive record has no eta: Agda ignores [eta-equality] on it with a
     warning, as expanding an infinite value need not stop. Only an ETA pragma
     turns eta on. No clause can match on it. *)
  info.eta <- (not coinductive) && Option.value ~default:(not recursive) eta;
  let refuses_eta = eta = Some false in
  if coinductive then mark e.session.coinductive;
  if coinductive && refuses_eta then mark e.session.eta_refused;
  (* The positivity check handles automatic eta once all recursive paths are
     known. *)
  if coinductive || (refuses_eta && not pattern) then mark e.session.unmatchable;
  if inductive || recursive then mark e.session.inductive_records;
  info.defined <- true;
  ignore (Datatypes.finish_header e id : bool)

(* A public opening can export another field of the same name. Keep the local
   projection available to copatterns and let ordinary uses resolve the
   entire overload set. *)
let merge_contents e space contents =
  let add_name spelling (entry : _ Scope.entry) space =
    let binding =
      match Scope.find space spelling with
      | Some field when Imports.compatible_export e field.entity entry.entity ->
          Imports.overlay e field entry
      | _ -> entry
    in
    Scope.add space spelling binding
  in
  Scope.fold_modules contents (Scope.fold_names contents space add_name)
    (fun spelling inner space -> Scope.add_module space [ spelling ] inner)

(* Elaborate the declarations of the record's module over a value of the
   record, where each field stands for that value's projection. *)
let elaborate_members (record : Telescope.record) ~elaborate
    (telescope : Telescope.t) (projections : Projections.t) (over : Session.ctx)
    =
  let e = record.state in
  let prepare () =
    List.iteri
      (fun index (field : Telescope.field) ->
        let spelling = field.binder.name in
        e.scope <-
          Scope.add e.scope spelling
            (Scope.entry
               (Session.global_entity projections.ids.(index) over.level 0)
               (Telescope.field_fixity record spelling)))
      telescope.fields
  in
  let enclosing = e.field_record in
  e.field_record <- Some (record.id, record.parameters.level);
  let contents =
    elaborate over ~prepare (Session.text e record.name) telescope.members
  in
  e.field_record <- enclosing;
  contents

(* The projections and the members, as the record's module holds them.
   A projection normally witnesses the module's parameter types. Under plain
   --erasure the projection takes erased arguments. Keep the module's own
   telescope for applications and section copies. *)
let module_contents (record : Telescope.record) ~elaborate
    (telescope : Telescope.t) (projections : Projections.t) =
  let e = record.state in
  let erases_parameters = Options.erase_record_parameters e.options in
  let separate =
    record.parameters.level > 0
    && Options.erasure e.options && not erases_parameters
  in
  if (not separate) && telescope.members = [] then projections.names
  else
    let parameters =
      if erases_parameters then Projections.projection_context record
      else record.parameters
    in
    let over =
      Session.bind e
        {
          parameters with
          binders = List.map Context.hide_parameter parameters.binders;
        }
        "" (Term.explicit "r") projections.record_type
    in
    let space =
      if separate then
        Session.declared_section e over ~prefix:record.outer.level
          projections.names
      else projections.names
    in
    if telescope.members = [] then space
    else
      merge_contents e space
        (elaborate_members record ~elaborate telescope projections over)

let declare_constructor e constructor
    ({ constructor_token; is_instance } : Telescope.named_constructor) =
  let spelling = Session.text e constructor_token in
  Session.fresh e constructor_token spelling Session.Constructor;
  Session.declare e spelling (Session.plain_constructors [ constructor ]);
  if is_instance then Instances.register e constructor_token constructor

let publish (record : Telescope.record) space constructor =
  let e = record.state and name = Session.text record.state record.name in
  (* [R.constructor] names the constructor, named or not. The keyword cannot
     be written unqualified, so only the qualified name reaches it. *)
  let entry =
    Scope.entry
      (Session.plain_constructors [ constructor ])
      Mixfix.default_fixity
  in
  let space = Scope.name_module (Scope.add space "constructor" entry) name in
  Datatypes.publish_module e name
    (Scope.identify space (Session.qualified e name))

let define (record : Telescope.record) ~elaborate ~between body =
  let e = record.state in
  let info = Option.get (Session.datatype_of e record.id) in
  let telescope = Telescope.check record ~between body in
  Telescope.check_universes record telescope;
  let constructor = add_constructor record telescope in
  info.Term.constructors <- [| constructor |];
  let projections = Projections.declare record telescope in
  info.projections <- projections.ids;
  info.transport_parameters <- projections.transport.fields;
  info.irrelevant <-
    Array.of_list
      (List.map
         (fun (field : Telescope.field) -> field.binder.irrelevant)
         telescope.fields);
  complete record info telescope;
  let space = module_contents record ~elaborate telescope projections in
  (* The constructor's name is in scope after the record, not inside it. *)
  Option.iter
    (declare_constructor e constructor)
    telescope.directives.constructor;
  (space, constructor)

(* [body] elaborates the declarations that follow the fields: the body of the
   record's module, in a context and with the fields put in scope by
   [prepare], and answers what that body exports. [between] elaborates
   declarations that stand before a field, for the fields after them. *)
let record ~body:elaborate ~between (e : Session.state) outer token name params
    signature body =
  let id, parameters =
    Datatypes.open_definition ~is_record:true e outer token name params
      signature
  in
  match body with
  | None -> Datatypes.await_definition e id name
  | Some body ->
      Datatypes.definition_found e id;
      if not (Option.get (Session.datatype_of e id)).Term.record then
        Session.fail e name "a datatype cannot be defined as a record";
      let outer_fixities = e.fixities in
      let fixities = Session.declared_fixities e (Scope.no_names ()) body in
      e.fixities <- Session.Names.fold Session.Names.add fixities outer_fixities;
      let sort = Datatypes.data_sort e parameters id in
      let record =
        {
          Telescope.state = e;
          id;
          token;
          name;
          outer;
          parameters;
          sort;
          fixities;
        }
      in
      let space, constructor = define record ~elaborate ~between body in
      e.fixities <- outer_fixities;
      publish record space constructor;
      Positivity.close e
