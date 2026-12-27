(* The members of an applied module, copied at the module's arguments. *)

module Copies = Applied_copies
module Parameters = Applied_parameters

(* An application whose arguments have been elaborated, once for all of the
   copies. *)
type application = {
  e : Session.state;
  ctx : Session.ctx;
  token : int;
  namespace : string option;
  contents : Session.entity Scope.t;  (** the applied module *)
  filtered : Session.entity Scope.t;  (** what of it the application names *)
  section : Parameters.section;
  given : Term.term list;  (** the arguments in telescope order *)
  values : Term.value list;
  supplied : int;
  compact : bool;
      (** a record's parameters were taken from its receiver's syntax *)
  named : Term.term array option;
      (** arguments that are already names, kept as written *)
  written : Term.term array option;
      (** arguments to keep as syntax in the types of the copies *)
  projected : Term.term array option Lazy.t;
      (** arguments that only select enclosing variables *)
  elaborated : Term.term array option Lazy.t;
      (** the enclosing variables and all arguments, as elaborated *)
  quote_member : Term.value -> Term.term;
  datatype_copies : (int, Session.entity option) Hashtbl.t;
      (** One copy of a datatype serves its name and its constructors. *)
}

(* One definition of the module, at the arguments that it takes. *)
type member = {
  id : int;
  reexported : bool;
  term : Term.term;
  type_ : Term.value;
  taken : int;  (** how many of the supplied arguments it takes *)
  consumed : int;  (** those and the enclosing variables before them *)
  wanted : int;  (** how many parameters the copy still takes *)
  site : (int * int) option;
      (** for a projection, its origin and the position of its receiver *)
}

let member_at application ~id ~parameters ~reexported =
  let { e; ctx; section; given; values; supplied; _ } = application in
  let taken = min parameters supplied in
  let take arguments =
    if taken = supplied then arguments else Context.take taken arguments
  in
  let head, head_type = Heads.global_reference e ctx id section.prefix in
  {
    id;
    reexported;
    term =
      List.fold_left
        (fun fn argument -> Term.App (fn, argument))
        head (take given);
    type_ = List.fold_left (Session.instantiate_pi e) head_type (take values);
    taken;
    consumed = min section.prefix ctx.level + taken;
    wanted = parameters - taken;
    site = Session.projection_site e id;
  }

(* The variable of the context that the application passes at [position] of
   the member's telescope. *)
let variable_at { e; ctx; section; given; _ } position =
  let enclosing = min section.prefix ctx.level in
  if not (Options.projection_like e.options) then None
  else if position < enclosing then Some position
  else
    match List.nth_opt given (position - enclosing) with
    | Some (Term.Var index) -> Some (ctx.level - 1 - index)
    | _ -> None

let is_last_variable application position =
  variable_at application position = Some (application.ctx.level - 1)

(* The arguments to substitute into the member's declared type, where
   reading its type back would lose calls. *)
let substitutions application member =
  let { e; ctx; contents; written; _ } = application in
  let applied_to_constructor type_ =
    let is_constructor = function
      | Term.EApp { Term.operand_raw = Term.VCon (_, _ :: _) } -> true
      | _ -> false
    in
    match Eval.observed e.core type_ with
    | Term.VDef (_, spine) ->
        List.exists is_constructor (Eval.observed_spine e.core spine)
    | _ -> false
  in
  let projects = Option.is_some member.site in
  match written with
  | Some _
    when Option.is_some application.named
         || ctx.level = 0 || application.compact ->
      written
  | Some _ ->
      (* Keep a local builder only for a projected index that readback would
         expand. Named arguments are compact. *)
      if projects && applied_to_constructor member.type_ then written else None
  | None ->
      (* A later opening may use lossy inference even if the exporting
         module does not. Keep calls such as [holds P] in a hidden
         argument's scope when specializing at variables. Otherwise retain
         in-scope calls during lossy readback. *)
      let keeps_calls =
        Option.is_some contents.telescope
        &&
        match member.type_ with
        | Term.VPi ({ visibility = Term.Implicit; _ }, _, _) -> true
        | Term.VPi ({ visibility = Term.Explicit; _ }, _, _) ->
            e.core.call_inference = Term.Lossy
        | _ -> false
      in
      if projects || keeps_calls then Lazy.force application.projected else None

(* The unfolded type of an instance whose arguments are names. A search opens
   the type of each candidate again, and a type that names a record would
   compute its fields every time. Decision 3860. *)
let instance_type { e; named; quote_member; _ } member =
  if
    Option.is_some named
    && (Instances.is_instance e member.id
       || Session.Ids.mem e.session.instance_projections member.id)
  then
    Session.within_steps e.core Applied_arguments.instance_steps quote_member
      member.type_
  else Null

let specialized_type application member =
  let { e; ctx; named; _ } = application in
  let specialize arguments =
    Member_signatures.specialized e.core ~shift:(ctx.level > 0) arguments
      (if Option.is_some named then member.consumed else member.taken)
      (Term.global e.core member.id).Term.type_
  in
  match Option.bind (substitutions application member) specialize with
  | Some type_ -> type_
  | None
    when e.shadowing && Option.is_some member.site
         && e.core.call_inference = Term.Unique ->
      Eval.quote_for_split e.core ctx.level member.type_
  | None ->
      Applied_arguments.read_type e.core application.elaborated
        ~count:member.consumed
        ~declared:(Term.global e.core member.id).Term.type_ (fun () ->
          application.quote_member member.type_)

let member_type application member =
  match instance_type application member with
  | This type_ -> type_
  | Null -> specialized_type application member

(* Without its record value the copy still projects. Its own arguments come
   first, then those the member still takes. A copy of a projection given a
   variable for the value stays a projection, as in Agda's [copyDef], at that
   variable's slot; it no longer takes the value. With the value, made among
   the fields of a record, it takes the value of that record in Agda.

   A copy that still projects takes the context hidden, as upstream's
   [addConstant] closes a projection: all of it before the record value, and
   all but the last slot when that slot is the record value. Any other copy
   takes the context [as_bound]. *)
let close_type application member type_ ~as_bound =
  let ctx = application.ctx in
  match member.site with
  | Some (_, position) when position >= member.consumed ->
      Context.close_projection_copy ~keep_last:false ctx type_
  | Some (_, position) when is_last_variable application position ->
      Context.close_projection_copy ~keep_last:true ctx type_
  | _ -> as_bound

(* Remember the type that the section gives the copy, where that of the copy
   itself hides more of the context. A member of a copied record module, a
   field or a method, keeps the visibility of the parent's parameters that
   the application leaves open. *)
let record_section_type application member copy type_ ~depth ~as_bound ~closed =
  let { e; ctx; token; contents; section; supplied; _ } = application in
  let remember type_ = Session.Ids.replace e.session.section_types copy type_ in
  let remaining = section.count - supplied in
  let belongs_to_record () =
    match member.site with
    | Some (_, position) -> position >= member.consumed + remaining
    | None ->
        depth > 0 && member.wanted > remaining
        && Opened_records.is_method e member.wanted type_
  in
  match contents.telescope with
  | Some parent
    when remaining > 0 && (not member.reexported) && belongs_to_record () ->
      let section_type =
        Member_signatures.inherit_visibility e token ~skip:member.consumed
          ~remaining parent type_
      in
      if section_type != type_ || closed != as_bound then
        remember (Context.close ctx section_type)
  | _ -> if closed != as_bound then remember as_bound

(* Remember which field the copy projects, and at which position. *)
let record_field application member copy ~depth =
  let { e; ctx; namespace; _ } = application in
  let session = e.session in
  let shifted position = ctx.level + position - member.consumed in
  let inherit_enclosing_record () =
    match e.field_record with
    | Some site when Session.Ids.mem session.field_names member.id ->
        Session.Ids.replace session.field_scoped copy site
    | _ -> ()
  in
  match (member.site, Session.Ids.find_opt session.field_scoped member.id) with
  | Some (origin, position), _ when position >= member.consumed ->
      Session.Ids.replace session.field_origins copy (origin, shifted position)
  | Some (origin, position), _ -> (
      match variable_at application position with
      | Some slot ->
          Session.Ids.replace session.field_origins copy (origin, slot);
          Session.Ids.replace session.bound_copies copy ctx.level
      | None -> inherit_enclosing_record ())
  | None, Some (record, position) when position >= member.consumed ->
      Session.Ids.replace session.field_scoped copy (record, shifted position)
  | None, Some (record, position)
    when depth = 0 && namespace = None
         && member.consumed = position + 1
         && is_last_variable application position
         && Parameters.scoped_receiver e ctx record position ->
      Session.Ids.replace session.field_scoped copy (record, ctx.level - 1)
  | None, _ -> inherit_enclosing_record ()

let copy_member application depth name ~id ~parameters ~reexported =
  let { e; ctx; token; namespace; given; _ } = application in
  let member = member_at application ~id ~parameters ~reexported in
  let type_ = member_type application member in
  let as_bound = Context.close ctx type_ in
  let closed = close_type application member type_ ~as_bound in
  let name = Copies.copy_name e namespace depth name id in
  let copy = Copies.add_applied_copy e name closed in
  record_section_type application member copy type_ ~depth ~as_bound ~closed;
  Session.install e copy
    (Copies.under_binders ctx.level (Term.Body member.term));
  (* Module arguments can refer to an open definition. Keep the termination
     group even when a local block hides the list. *)
  if e.pending <> [] || e.nesting > 0 then e.group <- (copy, token) :: e.group;
  Copies.register_copy e ~member:id ~copy ~prefix:ctx.level
    ~consumed:member.consumed ~last_variable:(fun () ->
      if member.taken = 0 then ctx.level = member.consumed
      else List.nth_opt given (member.taken - 1) = Some (Term.Var 0));
  Instances.register_copy e token ~prefix:ctx.level ~member:id ~copy
    ~partial:(member.wanted > 0);
  record_field application member copy ~depth;
  Session.Global
    { id = copy; prefix = ctx.level; parameters = member.wanted; reexported }

(* Whether the application supplies arguments that the entity takes, as for
   the copies of the module's own definitions. *)
let takes_arguments { section; supplied; _ } = function
  | Session.Global { prefix; parameters; reexported; _ } ->
      prefix = section.prefix && parameters >= supplied && not reexported
  | _ -> false

let rec copy_entity application depth name entity =
  let { e; ctx; token; contents; section; supplied; _ } = application in
  match entity with
  | Session.Generalizable index when depth = 0 ->
      Copies.field_variable e ctx contents ~prefix:section.prefix ~supplied
        index entity
        (copy_entity application depth)
  | Session.Global { id; prefix; parameters; reexported } when parameters > 0 ->
      if prefix <> section.prefix || ((not reexported) && parameters < supplied)
      then
        Session.unsupported e token
          "applying a module whose definitions take different parameters";
      copy_member application depth name ~id ~parameters ~reexported
  | Session.Constructors uses ->
      Session.Constructors
        (List.map (copy_constructor application depth name) uses)
  | Session.Erased_alias member ->
      Session.erase_alias (copy_entity application depth name member)
  | Session.Notation notation ->
      let target =
        copy_entity application depth notation.Session.target_name
          notation.target
      in
      Session.Notation { notation with Session.target }
  | _ -> entity

(* A constructor of a datatype that takes the module's parameters is copied
   with them, as Agda's [copyDef] makes a constructor copy: its datatype,
   copied here, carries the arguments it fixes. *)
and copy_constructor application depth name use =
  match use.Session.fixed with
  | Some fixed when takes_arguments application fixed ->
      let copy = copy_entity application depth name fixed in
      if copy != fixed then Copies.uncount_definition application.e;
      { use with Session.fixed = Some copy }
  | Some _ -> use
  | None -> (
      match datatype_copy application depth use.constructor with
      | Some _ as fixed -> { use with Session.fixed }
      | None -> use)

and datatype_copy application depth constructor =
  let { e; contents; filtered; datatype_copies; _ } = application in
  let data = (Session.constructor_of e constructor).Term.datatype in
  match Hashtbl.find_opt datatype_copies data with
  | Some copy -> copy
  | None ->
      let copy =
        match Copies.member_of contents data with
        | Some member when takes_arguments application member ->
            let copy = copy_datatype application depth data member in
            if Option.is_none (Copies.member_of filtered data) then
              Copies.uncount_definition e;
            Some copy
        | _ -> enclosing_copy application depth data
      in
      Hashtbl.replace datatype_copies data copy;
      copy

and copy_datatype application depth data entity =
  let name = (Term.global application.e.core data).Term.name in
  copy_entity application depth (Term.short_name name) entity

(* A constructor that the module passes on from a datatype declared around
   it, as [open T public] in a submodule does. As Agda's [applySection]
   copies it with the arguments of [argsToUse]: those for the parameters of
   the innermost module that is open both where the datatype was declared and
   where the applied module ends. *)
and enclosing_copy application depth data =
  let { e; contents; section; supplied; _ } = application in
  let prefix = section.prefix in
  let copy parameters =
    let reexported = parameters < supplied in
    let member = Session.Global { id = data; prefix; parameters; reexported } in
    let copy = copy_datatype application depth data member in
    Copies.uncount_definition e;
    copy
  in
  Option.map copy
    (Parameters.enclosing_parameters e contents data ~prefix ~supplied)

(* A name in scope of the module. A datatype may have been copied already
   for its constructors. *)
let copy_name_in_scope application owner depth name entity =
  let { e; contents; section; datatype_copies; _ } = application in
  let copy = copy_entity application depth name in
  match entity with
  | Session.Global { id; parameters; reexported = false; _ }
    when depth > 0 && parameters > 0
         && Parameters.foreign_field e contents owner id ->
      entity
  | Session.Global { id; prefix; parameters; reexported = true }
    when depth > 0 && parameters = section.count -> (
      match Parameters.record_parameters e owner id with
      | Some arity when arity > prefix + section.count ->
          copy (Session.global_entity id prefix (arity - prefix))
      | _ -> copy entity)
  | Session.Global { id; _ } when Option.is_some (Session.datatype_of e id) -> (
      match Hashtbl.find_opt datatype_copies id with
      | Some (Some copied) -> copied
      | _ ->
          let copied = copy entity in
          if copied != entity then
            Hashtbl.replace datatype_copies id (Some copied);
          copied)
  | _ -> copy entity

let copy_scope application =
  let { e; ctx; contents; filtered; section; values; elaborated; _ } =
    application
  in
  Copies.copy_in_scope
    ~section:
      (Applied_sections.copy_sections e ctx contents ~prefix:section.prefix
         ~elaborated values)
    ~independent:(Parameters.independent_section e contents)
    (copy_name_in_scope application)
    filtered
