(* Copy the definitions of an applied module into a new scope. *)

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
          match
            Applied_parameters.constructor_section e contents data ~prefix
          with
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

(* The first result of [find] on a member of [contents], or else on one of its
   modules. *)
let rec find_member (contents : Session.entity Scope.t) find =
  let direct =
    Scope.fold_names contents None (fun name entry found ->
        if Option.is_some found then found else find name entry)
  in
  if Option.is_some direct then direct
  else
    Scope.fold_modules contents None (fun _ inner found ->
        if Option.is_some found then found else find_member inner find)

(* The entity by which [contents] or one of its modules names [id]. *)
let member_of contents id =
  find_member contents (fun _ (entry : Session.entity Scope.entry) ->
      match Session.alias_target entry.entity with
      | Session.Global { id = other; _ } as entity when other = id ->
          Some entity
      | _ -> None)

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
