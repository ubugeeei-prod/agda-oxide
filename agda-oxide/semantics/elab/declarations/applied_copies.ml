(* An applied member forwards to its original definition. Only the
   original owns the seal, even for an application inside an abstract
   or opaque block. *)
let add_applied_copy (e : Session.state) name closed =
  let sealing = e.sealing in
  match sealing with
  | Session.Transparent -> Session.add_closed_function e name closed
  | Session.Sealing_opaque _ | Session.Sealing_abstract ->
      e.sealing <- Session.Transparent;
      Fun.protect
        ~finally:(fun () -> e.sealing <- sealing)
        (fun () -> Session.add_closed_function e name closed)

(* A named application puts the copy in its new namespace. Renaming changes
   the spelling in scope, while quotation shows the copied member's original
   basename and its original nested module names. *)
let copy_name e namespace depth spelling member =
  match namespace with
  | None -> spelling
  | Some namespace ->
      let original = (Term.global e.Session.core member).Term.name in
      let rec start stop depth =
        match String.rindex_from_opt original stop '.' with
        | None -> 0
        | Some dot when depth = 0 -> dot + 1
        | Some dot -> start (dot - 1) (depth - 1)
      in
      let length = String.length original in
      let first = start (length - 1) depth in
      Term.charge e.core (String.length namespace + length - first + 1);
      namespace ^ "." ^ String.sub original first (length - first)

(* The definitions of a module that take its parameters, and the smallest
   number of parameters any of them still takes: the module's own. A module
   that holds only modules, as one with a [Lax] and a [Strong] part, takes
   them through the definitions of those; one of a module without
   parameters of its own takes exactly the outer ones. *)
let parameters (contents : Session.entity Scope.t) =
  let rec search (contents : Session.entity Scope.t) found =
    let found =
      Scope.fold_names contents found
        (fun _ (entry : Session.entity Scope.entry) found ->
          match (Session.alias_target entry.entity, found) with
          | ( Session.Global
                { id; prefix; parameters = count; reexported = false },
              None )
            when count > 0 ->
              Some (id, prefix, count)
          | ( Session.Global
                { id; prefix; parameters = count; reexported = false },
              Some (_, _, least) )
            when count > 0 && count < least ->
              Some (id, prefix, count)
          | _ -> found)
    in
    match found with
    | Some _ -> found
    | None ->
        Scope.fold_modules contents None (fun _ inner found ->
            match (search inner None, found) with
            | (Some (_, _, count) as candidate), Some (_, _, least)
              when count < least ->
                candidate
            | candidate, None -> candidate
            | _ -> found)
  in
  search contents None

(* A copied reexport can still project from the last module variable
   when the record is applied to every preceding parameter in order.
   An unrelated parameter would change its principal argument. *)
let scoped_receiver e (ctx : Context.t) record position =
  let rec parameters slot = function
    | [] -> slot = -1
    | Term.EApp argument :: rest when slot >= 0 -> (
        Term.tick e.Session.core;
        match Eval.force e.core (Eval.force_operand e.core argument) with
        | Term.VRigid (level, []) when level = slot ->
            parameters (slot - 1) rest
        | _ -> false)
    | _ -> false
  in
  (* Inside a record, the copy belongs to that enclosing record. *)
  Option.is_none e.field_record
  && position = ctx.level - 1
  &&
  match ctx.types with
  | type_ :: _ -> (
      match Eval.force e.core type_ with
      | Term.VDef (id, spine) when id = record ->
          parameters (position - 1) spine
      | _ -> false)
  | [] -> false

(* Re-exporting an open record alongside its fields clears the foreign
   parameters, so that the exporting module cannot consume them. When
   applying the record itself, its own members again take the receiver.
   Require a closed record with no parameters and a direct member whose
   first domain is that record. Leave aliases and unrelated imports alone. *)
let restore_receiver e (scope : Session.entity Scope.t) =
  let owns id =
    Term.tick e.Session.core;
    let member = Term.global e.core id in
    match member.type_ with
    | Term.Pi (_, Term.Def record, _) when record >= 0 -> (
        let owner = Term.global e.core record in
        match owner.definition with
        | Term.Datatype { record = true; parameters = 0; _ }
          when owner.name = scope.identity ->
            String.equal member.name
              (owner.name ^ "." ^ Term.short_name member.name)
        | _ -> false)
    | _ -> false
  in
  Scope.rebind scope
    ~names:(fun _ (entry : Session.entity Scope.entry) ->
      match entry.entity with
      | Session.Global { id; prefix = 0; parameters = 0; reexported = true }
        when owns id ->
          { entry with entity = Session.global_entity id 0 1 }
      | _ -> entry)
    ~modules:(fun _ inner -> inner)

(* A datatype's constructor module takes exactly its enclosing section.
   Aliasing the module may change its name but preserves that section's
   identity. Keep all of its parameters on a partial application so the
   next copy still knows which arguments have been fixed. *)
let constructor_section e (contents : Session.entity Scope.t) data ~prefix =
  let rec same_sections sections declared =
    match (sections, declared) with
    | [], [] -> true
    | section :: rest, (id, _) :: outer ->
        Term.tick e.Session.core;
        section = id && same_sections rest outer
    | _ -> false
  in
  match Session.Ids.find_opt e.session.datatype_sections data with
  | Some ((_, level) :: _ as declared) -> (
      match contents.telescope with
      | Some t
        when level = t.prefix + t.arity
             && level > prefix
             && Scope.Names.is_empty contents.modules
             && same_sections t.sections declared ->
          Some (level - prefix)
      | _ -> None)
  | _ -> None

let enclosing_parameters e (contents : Session.entity Scope.t) data ~prefix
    ~supplied =
  match constructor_section e contents data ~prefix with
  | Some _ as section -> section
  | None -> (
      let applied =
        Hashtbl.find_opt e.session.module_sections contents.identity
      in
      match
        (applied, Session.Ids.find_opt e.session.datatype_sections data)
      with
      | Some applied, Some declared ->
          let rec innermost = function
            | [] -> None
            | (section, level) :: outer ->
                if List.mem_assoc section applied then
                  let wanted = level - prefix in
                  if wanted > 0 && wanted <= supplied then Some wanted else None
                else innermost outer
          in
          innermost declared
      | _ -> None)

(* Forget one definition that was counted while it was copied. A copy made
   only for something else is no definition of the module. *)
let uncount_definition (e : Session.state) =
  if e.root then e.session.definitions <- e.session.definitions - 1

(* A reexported constructor refers to a specialised datatype. Opening
   its enclosing module with {{...}} changes the last module binder
   there too. Keep the number of arguments the constructor must insert. *)
let instance_constructors (e : Session.state) contents prefix count copy uses =
  let adapt use =
    let fixed =
      match use.Session.fixed with
      | Some _ as fixed -> fixed
      | None -> (
          let data = (Session.constructor_of e use.constructor).Term.datatype in
          match constructor_section e contents data ~prefix with
          | Some arity when arity = count ->
              Some (Session.global_entity data prefix count)
          | _ -> None)
    in
    match fixed with
    | Some (Session.Global { prefix = owner; parameters; _ } as fixed)
      when owner = prefix && parameters >= count -> (
        match copy fixed with
        | Session.Global target ->
            uncount_definition e;
            {
              use with
              Session.fixed = Some (Session.Global { target with parameters });
            }
        | _ -> raise (Term.Internal "instance datatype copy"))
    | _ -> use
  in
  Session.Constructors (List.map adapt uses)

(* The parameters that an application of a module supplies: the arguments
   are checked as those of [head]. *)
type section = {
  head : Term.term;
  head_type : Term.value;
  prefix : int;  (** the enclosing variables that every member takes first *)
  count : int;  (** the module's own parameters *)
}

let application_section e ctx contents filtered =
  let signature (witness, prefix, count) =
    let head, head_type = Session.section_reference e ctx witness prefix in
    { head; head_type; prefix; count }
  in
  match parameters contents with
  | Some section -> (Some (signature section), filtered)
  | None -> (
      match parameters (restore_receiver e contents) with
      | None -> (None, filtered)
      | Some section -> (Some (signature section), restore_receiver e filtered))

(* An unapplied alias of a record module under new binders still
   abstracts those binders before the original projection parameters.
   Otherwise applying the enclosing module supplies its arguments to the
   record instead. Require an original projection in its own record module. *)
let copy_alias e (ctx : Context.t) namespace ~new_section
    (contents : Session.entity Scope.t) =
  match contents.telescope with
  | Some _ -> new_section
  | None when ctx.level > 0 && Option.is_some namespace ->
      Scope.fold_names contents false
        (fun _ (entry : Session.entity Scope.entry) copied ->
          Term.tick e.Session.core;
          copied
          ||
          match entry.entity with
          | Session.Global { id; prefix; parameters; reexported = false }
            when prefix < ctx.level && parameters > 0 -> (
              match Session.Ids.find_opt e.session.fields id with
              | Some (record, _) ->
                  (Term.global e.core record).name = contents.identity
              | None -> false)
          | _ -> false)
  | None -> false

(* Opening a parameterless module can pass its nested record module
   on unchanged. Only a record declared under the applied section
   shares that section's parameters. *)
let foreign_field (e : Session.state) (contents : Session.entity Scope.t)
    (owner : Session.entity Scope.t) member =
  match (contents.telescope, Session.Ids.find_opt e.session.fields member) with
  | Some { sections = section :: _; _ }, Some (record, _)
    when (Term.global e.core record).name = owner.identity -> (
      match Session.Ids.find_opt e.session.datatype_sections record with
      | Some declared -> not (List.mem_assoc section declared)
      | None -> false)
  | _ -> false

(* A public open keeps a foreign record's arguments out of the enclosing
   module's telescope. Restore them after the enclosing parameters,
   including any that a partial application still has to supply.
   Restrict this to fields in the declaring record module. Opening a
   single field into some other module does not parameterize that module. *)
let record_parameters e (scope : Session.entity Scope.t) member =
  match Session.Ids.find_opt e.Session.session.fields member with
  | Some (record, _) -> (
      let global = Term.global e.core record in
      match global.Term.definition with
      | Term.Datatype info when info.record && global.name = scope.identity ->
          Some (info.parameters + 1)
      | _ -> None)
  | None -> None

(* A variable declared at an opened field type belongs to the section
   that applied its record. Specialize that private reference along
   with the section, preserving the original lexical scope. *)
let field_variable e (ctx : Session.ctx) (contents : Session.entity Scope.t)
    ~prefix ~supplied index original (copy @ local) =
  let session = e.Session.session in
  let v = session.generalizables.(index) in
  match (contents.telescope, v.variable_type.form) with
  | Some { sections = section :: _; arity; prefix = 0; _ }, Parse.Ident
    when prefix = 0 && supplied > 0 && supplied = arity
         && section = v.variable_section
         && v.variable_level = supplied
         && (not e.defer_local_types)
         && List.for_all Fun.id ctx.bound
         && v.variable_type.first = v.variable_type.last -> (
      let name = Lex.text v.variable_tokens v.variable_type.first in
      match Scope.find v.variable_scope name with
      | Some
          ({ entity = Session.Global { id; prefix; parameters = 0; _ }; _ } as
           entry)
        when prefix = supplied
             && (not (List.mem name v.variable_names))
             && Session.Ids.mem session.field_names id ->
          let entity = copy name (Session.global_entity id 0 supplied) in
          (* The helper belongs only to the declaration's captured scope. *)
          uncount_definition e;
          let scope =
            Scope.add v.variable_scope name { entry with entity; quoted = [] }
          in
          Session.add_generalizable session
            {
              v with
              variable_scope = scope;
              variable_section =
                (match e.sections with (id, _) :: _ -> id | [] -> -1);
              variable_level = ctx.level;
              variable_telescope = ctx.telescope;
              variable_names = List.map (fun _ -> "") ctx.names;
            }
      | _ -> original)
  | _ -> original

(* A public open may export a parameterized submodule declared elsewhere.
   Its members still take that submodule's arguments. A shared enclosing
   section with parameters must still be specialized. *)
let independent_section e (parent : Session.entity Scope.t)
    (child : Session.entity Scope.t) =
  match (parent.telescope, child.telescope) with
  | Some { sections = section :: _; arity; _ }, Some nested
    when arity > 0 && nested.arity > 0 && not (List.mem section nested.sections)
    -> (
      match
        Hashtbl.find_opt e.Session.session.module_sections parent.identity
      with
      | Some declared ->
          not
            (List.exists
               (fun (id, level) -> level > 0 && List.mem id nested.sections)
               declared)
      | None -> false)
  | _ -> false

let copy_in_scope ?(independent = fun _ -> false) ~section entity contents =
  let rec scope depth (contents : Session.entity Scope.t) =
    Scope.rebind contents
      ~names:(fun name (entry : Session.entity Scope.entry) ->
        let target = entity contents depth name entry.entity in
        if target == entry.entity then entry
        else { entry with entity = target; quoted = [] })
      ~modules:(fun _ inner ->
        if independent inner then inner else scope (depth + 1) inner)
    |> section
  in
  scope 0 contents

let copy_scope ?(section = Fun.id) entity contents =
  copy_in_scope ~section (fun _ -> entity) contents

(* The entity by which [contents] or one of its modules names [id]. *)
let rec member_of (contents : Session.entity Scope.t) id =
  let found =
    Scope.fold_names contents None
      (fun _ (entry : Session.entity Scope.entry) found ->
        match (found, Session.alias_target entry.entity) with
        | None, (Session.Global { id = other; _ } as entity) when other = id ->
            Some entity
        | _ -> found)
  in
  match found with
  | Some _ -> found
  | None ->
      Scope.fold_modules contents None (fun _ inner found ->
          match found with Some _ -> found | None -> member_of inner id)

(* The constructor of an abstract record that a module application would
   copy, if the copy cannot see it. Agda's [applySection] copies a record
   with its constructor, and an abstract constructor is reachable only in
   abstract mode, from the module that holds its datatype or below:
   [isAccessibleDef] treats a constructor as declared one module up from its
   own, so a named constructor is seen from around the record's module and
   [R.constructor] only from within it. Elsewhere the copy fails with
   [NotInScope]. *)
let hidden_record_constructor e (copied : Session.entity Scope.t) =
  let parent name =
    String.sub name 0 (Option.value ~default:0 (String.rindex_opt name '.'))
  in
  let hidden record =
    match
      ( Session.datatype_of e record,
        Session.Ids.find_opt e.Session.session.seals record )
    with
    | ( Some { Term.record = true; Term.constructors = [| constructor |]; _ },
        Some { Session.owner = Session.Abstract_in { file; _ }; _ } ) ->
        let name = (Term.global e.core constructor).Term.name in
        let module_ = parent (parent name) in
        if
          e.unfolding.abstract && String.equal file e.path
          && Session.within ~module_ e.qualifier
        then None
        else Some name
    | _ -> None
  in
  let rec search (scope : Session.entity Scope.t) =
    let found =
      Scope.fold_names scope None
        (fun name (entry : Session.entity Scope.entry) found ->
          match found with
          | Some _ -> found
          (* [R.constructor] is how an expression names the constructor, not
             a member that the record's module passes on to a copy. *)
          | None when name = "constructor" -> None
          | None -> (
              match Session.alias_target entry.entity with
              | Session.Global { id; _ } -> hidden id
              | Session.Constructors uses ->
                  List.find_map
                    (fun use ->
                      hidden
                        (Session.constructor_of e use.Session.constructor)
                          .Term.datatype)
                    uses
              | _ -> None))
    in
    match found with
    | Some _ -> found
    | None ->
        Scope.fold_modules scope None (fun _ inner found ->
            match found with Some _ -> found | None -> search inner)
  in
  search copied

(* Reject a module application that copies [copied] when it holds an
   abstract record whose constructor the copy cannot see. *)
let check_copy e token copied =
  match hidden_record_constructor e copied with
  | Some name ->
      Session.fail e token
        (Printf.sprintf
           "Not in scope: %s, the constructor of an abstract record, which \
            this module application copies"
           name)
  | None -> ()

let alias e token ~namespace contents =
  check_copy e token contents;
  let rec erase = function
    | (Session.Global _ | Session.Constructors _) as entry ->
        Session.erase_alias entry
    | Session.Ambiguous entries -> Session.Ambiguous (List.map erase entries)
    | Session.Notation notation ->
        Session.Notation
          { notation with Session.target = erase notation.Session.target }
    | entry -> entry
  in
  let before_global = Term.global_count e.Session.core in
  let rec copy qualifier contents =
    let depth = Term.depth e.core in
    Term.enter e.core;
    let result =
      Scope.rebind contents
        ~names:(fun _ (entry : Session.entity Scope.entry) ->
          Term.tick e.core;
          let entity =
            if e.compile_time = 0 then entry.entity else erase entry.entity
          in
          let erased =
            match entity with Session.Erased_alias _ -> true | _ -> false
          in
          let quoted =
            List.map
              (fun previous ->
                Term.tick e.core;
                let target = Term.name_target previous in
                let name =
                  Term.short_name (Term.global e.core target).Term.name
                in
                Term.charge e.core
                  (String.length qualifier + String.length name + 1);
                let stamp = e.session.next_copied_name in
                e.session.next_copied_name <- stamp + 1;
                let erased =
                  erased
                  ||
                  match previous with
                  | Term.Copied_name previous -> previous.erased
                  | Term.Defined_name _ | Term.Refixed_name _ -> false
                in
                Term.Copied_name
                  {
                    target;
                    stamp;
                    before_global;
                    spelling = qualifier ^ "." ^ name;
                    erased;
                    refixed =
                      (match previous with
                      | Term.Defined_name _ -> None
                      | Term.Refixed_name (_, f) -> Some f
                      | Term.Copied_name previous -> previous.refixed);
                  })
              (Session.entry_names entry)
          in
          { entry with entity; quoted })
        ~modules:(fun name inner ->
          let name = Scope.module_name inner ~default:name in
          Term.charge e.core (String.length qualifier + String.length name + 1);
          copy (qualifier ^ "." ^ name) inner)
    in
    Term.restore_depth e.core depth;
    result
  in
  copy (Session.qualified e namespace) contents

let rec under_binders count tree =
  if count = 0 then tree else under_binders (count - 1) (Term.Bind tree)

(* A copy inherits the marks of its member. *)
let register_copy (e : Session.state) ~member ~copy ~prefix ~consumed
    ~(last_variable @ local) =
  let session = e.session in
  let mark table = Session.Ids.replace table copy () in
  let inherit_mark table = if Session.Ids.mem table member then mark table in
  Session.record_copy session copy member;
  Option.iter
    (fun record -> Session.Ids.replace session.applied_records copy record)
    (Session.record_origin e member);
  Option.iter
    (fun generalizing -> Session.capture_reference generalizing copy)
    e.generalizing;
  inherit_mark session.macros;
  inherit_mark session.irrelevant;
  inherit_mark session.field_names;
  if e.compile_time > 0 then mark session.erased
  else inherit_mark session.erased;
  if Options.projection_like e.options then
    inherit_mark session.not_projection_like
  else mark session.not_projection_like;
  if
    not
      (Session.Ids.mem session.irrelevant copy
      || Session.Ids.mem session.seals copy)
  then
    (* [copyDef] keeps a projection until its principal argument is
       consumed, including when that argument is the very last variable
       we abstract again. Otherwise consider the copy's new telescope. *)
    (Term.global e.core copy).Term.projection_status <-
      (match Unify.projection_position e.core member with
      | Some position
        when consumed <= position
             || (consumed = position + 1 && prefix > 0 && last_variable ()) ->
          Term.Projection_at (prefix + position - consumed)
      | _ when Session.Ids.mem session.not_projection_like copy ->
          Term.No_projection
      | _ -> Term.Projection_candidate)
