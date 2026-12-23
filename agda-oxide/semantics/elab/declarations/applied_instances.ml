(* [R {{...}}], as upstream's [RecordModuleInstance]: each definition of
   [R] is copied with the last of the module's parameters, the record value
   for a record module, taken as an instance argument. The other parameters
   keep their binders. *)

module Copies = Applied_copies
module Parameters = Applied_parameters

(* The type of a member after its first [count] domains, the last of them
   made an instance argument. *)
let instance_type (e : Session.state) level ~count type_ =
  let core = e.core in
  let rec parameter level index type_ =
    match Eval.force core type_ with
    | Term.VPi (binder, domain, closure) ->
        let binder = Eval.quote_binder core level binder closure in
        let result = Eval.instantiate core closure (Term.VRigid (level, [])) in
        let binder, codomain =
          if index = count - 1 then
            ( { binder with Term.visibility = Term.Instance },
              Eval.quote core (level + 1) result )
          else (binder, parameter (level + 1) (index + 1) result)
        in
        Term.Pi (binder, Eval.quote core level domain, codomain)
    | _ -> raise (Term.Internal "module parameter telescope")
  in
  parameter level 0 type_

let copy_member (e : Session.state) namespace (ctx : Session.ctx) token ~prefix
    ~count depth name member =
  let term, member_type = Heads.global_reference e ctx member prefix in
  let name = Copies.copy_name e namespace depth name member in
  let consumed = min prefix ctx.level in
  let site = Session.projection_site e member in
  let type_ = instance_type e ctx.level ~count member_type in
  let as_bound = Context.close ctx type_ in
  let closed =
    match site with
    | Some (_, position) when consumed <= position ->
        Context.close_projection_copy ~keep_last:false ctx type_
    | _ -> as_bound
  in
  let copy = Session.add_closed_function e name closed in
  if closed != as_bound then
    Session.Ids.replace e.session.section_types copy as_bound;
  Session.install e copy (Copies.under_binders ctx.level (Term.Body term));
  Copies.register_copy e ~member ~copy ~prefix:ctx.level ~consumed
    ~last_variable:(fun () -> ctx.level = consumed);
  Instances.register_copy e token ~prefix:ctx.level ~member ~copy ~partial:false;
  (* The record value is an instance argument: the copy projects. *)
  Option.iter
    (fun (origin, position) ->
      Session.Ids.replace e.session.field_origins copy
        (origin, ctx.level + position - consumed))
    site;
  Session.global_entity copy ctx.level 0

let apply (e : Session.state) namespace (ctx : Session.ctx) token
    (contents : Session.entity Scope.t) filtered =
  (* A submodule may bind more parameters than its parent. Use the
     parent's declared telescope even if all members are nested. *)
  let section =
    match contents.telescope with
    | Some telescope -> Some (Applied_sections.section_parameters ctx telescope)
    | None ->
        Option.map
          (fun (_, prefix, count) -> (prefix, count))
          (Parameters.parameters contents)
  in
  match section with
  | None ->
      Session.unsupported e token
        "applying a module that has no definition taking its parameters"
  | Some (_, 0) -> Session.fail e token "the module is not parameterized"
  | Some (prefix, count) ->
      let rec entity depth name = function
        | Session.Global { id; prefix = member_prefix; parameters; _ }
          when parameters > 0 ->
            if member_prefix <> prefix || parameters < count then
              Session.unsupported e token
                "applying a module whose definitions take different parameters";
            copy_member e namespace ctx token ~prefix ~count depth name id
        | Session.Constructors uses ->
            Copies.instance_constructors e contents prefix count
              (entity depth name) uses
        | Session.Erased_alias member ->
            Session.erase_alias (entity depth name member)
        | Session.Notation notation ->
            let target =
              entity depth notation.Session.target_name notation.target
            in
            Session.Notation { notation with Session.target }
        | other -> other
      in
      Copies.copy_scope entity filtered
