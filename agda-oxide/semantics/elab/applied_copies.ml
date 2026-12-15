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
    | ( Some { Core.record = true; Core.constructors = [| constructor |]; _ },
        Some { Session.owner = Session.Abstract_in { file; _ }; _ } ) ->
        let name = (Core.global e.core constructor).Core.name in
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
                          .Core.datatype)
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
  let before_global = Core.global_count e.Session.core in
  let rec copy qualifier contents =
    let depth = Core.depth e.core in
    Core.enter e.core;
    let result =
      Scope.rebind contents
        ~names:(fun _ (entry : Session.entity Scope.entry) ->
          Core.tick e.core;
          let entity =
            if e.compile_time = 0 then entry.entity else erase entry.entity
          in
          let erased =
            match entity with Session.Erased_alias _ -> true | _ -> false
          in
          let quoted =
            List.map
              (fun previous ->
                Core.tick e.core;
                let target = Core.name_target previous in
                let name =
                  Core.short_name (Core.global e.core target).Core.name
                in
                Core.charge e.core
                  (String.length qualifier + String.length name + 1);
                let stamp = e.session.next_copied_name in
                e.session.next_copied_name <- stamp + 1;
                let erased =
                  erased
                  ||
                  match previous with
                  | Core.Copied_name previous -> previous.erased
                  | Core.Defined_name _ | Core.Refixed_name _ -> false
                in
                Core.Copied_name
                  {
                    target;
                    stamp;
                    before_global;
                    spelling = qualifier ^ "." ^ name;
                    erased;
                    refixed =
                      (match previous with
                      | Core.Defined_name _ -> None
                      | Core.Refixed_name (_, f) -> Some f
                      | Core.Copied_name previous -> previous.refixed);
                  })
              (Session.entry_names entry)
          in
          { entry with entity; quoted })
        ~modules:(fun name inner ->
          let name = Scope.module_name inner ~default:name in
          Core.charge e.core (String.length qualifier + String.length name + 1);
          copy (qualifier ^ "." ^ name) inner)
    in
    Core.restore_depth e.core depth;
    result
  in
  copy (Session.qualified e namespace) contents
