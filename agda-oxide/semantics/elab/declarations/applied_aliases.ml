(* Module aliases, and the modules that cannot be copied. *)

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
  let hidden_member name (entry : Session.entity Scope.entry) =
    (* [R.constructor] is how an expression names the constructor, not
       a member that the record's module passes on to a copy. *)
    if String.equal name "constructor" then None
    else
      match Session.alias_target entry.entity with
      | Session.Global { id; _ } -> hidden id
      | Session.Constructors uses ->
          List.find_map
            (fun use ->
              hidden
                (Session.constructor_of e use.Session.constructor).Term.datatype)
            uses
      | _ -> None
  in
  Applied_copies.find_member copied hidden_member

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

let rec erase = function
  | (Session.Global _ | Session.Constructors _) as entity ->
      Session.erase_alias entity
  | Session.Ambiguous entities -> Session.Ambiguous (List.map erase entities)
  | Session.Notation notation ->
      Session.Notation { notation with target = erase notation.target }
  | entity -> entity

(* The name that quotation shows for a member of an alias. *)
let copied_name (e : Session.state) ~qualifier ~before_global ~erased previous =
  Term.tick e.core;
  let target = Term.name_target previous in
  let name = Term.short_name (Term.global e.core target).name in
  Term.charge e.core (String.length qualifier + String.length name + 1);
  let stamp = e.session.next_copied_name in
  e.session.next_copied_name <- stamp + 1;
  let was_erased, refixed =
    match previous with
    | Term.Copied_name { erased; refixed; _ } -> (erased, refixed)
    | Term.Defined_name _ -> (false, None)
    | Term.Refixed_name (_, fixity) -> (false, Some fixity)
  in
  Term.Copied_name
    {
      target;
      stamp;
      before_global;
      spelling = qualifier ^ "." ^ name;
      erased = erased || was_erased;
      refixed;
    }

(* An alias copies its target as an application does, but its members keep
   their definitions. *)
let alias (e : Session.state) token ~namespace contents =
  check_copy e token contents;
  let before_global = Term.global_count e.core in
  let copy_entry qualifier (entry : Session.entity Scope.entry) =
    Term.tick e.core;
    let entity =
      if e.compile_time = 0 then entry.entity else erase entry.entity
    in
    let erased =
      match entity with Session.Erased_alias _ -> true | _ -> false
    in
    let quoted =
      List.map
        (copied_name e ~qualifier ~before_global ~erased)
        (Session.entry_names entry)
    in
    { entry with entity; quoted }
  in
  let rec copy qualifier contents =
    let depth = Term.depth e.core in
    Term.enter e.core;
    let result =
      Scope.rebind contents
        ~names:(fun _ entry -> copy_entry qualifier entry)
        ~modules:(fun name inner ->
          let name = Scope.module_name inner ~default:name in
          Term.charge e.core (String.length qualifier + String.length name + 1);
          copy (qualifier ^ "." ^ name) inner)
    in
    Term.restore_depth e.core depth;
    result
  in
  copy (Session.qualified e namespace) contents
