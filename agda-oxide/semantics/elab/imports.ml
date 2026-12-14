(* The names of a module as they are seen from a context of [level] slots:
   what a definition took from the slots beyond it is now asked of whoever
   uses it, as parameters of the module. *)
let retag level scope =
  let rec entity = function
    | Session.Global ({ prefix; parameters; _ } as entry) when prefix > level ->
        Session.Global
          {
            entry with
            prefix = level;
            parameters = parameters + (prefix - level);
          }
    | Session.Notation notation ->
        Session.Notation
          { notation with Session.target = entity notation.Session.target }
    | Session.Erased_alias target -> Session.erase_alias (entity target)
    | Session.Constructors uses
      when List.exists
             (fun (use : Session.scoped_constructor) ->
               use.Session.fixed <> None)
             uses ->
        Session.Constructors
          (List.map
             (fun (use : Session.scoped_constructor) ->
               { use with Session.fixed = Option.map entity use.Session.fixed })
             uses)
    | other -> other
  in
  let telescope = function
    | Some ({ Scope.prefix; arity; _ } as telescope) when prefix > level ->
        Some { telescope with prefix = level; arity = arity + prefix - level }
    | telescope -> telescope
  in
  Scope.map ~telescope scope entity

(* Different fields of one name overload it, as Agda's scope checker keeps
   every field a name can stand for. Copies of one projection stay distinct
   here too; where the name is used, they count as one candidate. *)
let field_id e entity =
  match Session.alias_target entity with
  | Session.Global { id; _ }
    when Session.Ids.mem e.Session.session.field_names id ->
      Some id
  | _ -> None

let overloads_field e before after =
  match field_id e after with
  | None -> false
  | Some id ->
      let candidates =
        match before with
        | Session.Ambiguous list -> list
        | entity -> [ entity ]
      in
      List.for_all
        (fun candidate ->
          match field_id e candidate with
          | Some other -> other <> id
          | None -> false)
        candidates

(* An explicit fixity changes what quote reports, but cannot turn another
   opening of the same name into an ambiguous one. Module copies still
   have independent identities. *)
let same_quotation (left : Session.entity Scope.entry)
    (right : Session.entity Scope.entry) =
  left.quoted == right.quoted
  || List.equal
       (fun a b -> Core.compare_names a b = 0)
       (Session.entry_names left)
       (Session.entry_names right)

(* Constructors and pattern synonyms of one name can be combined. A
   definition is the same binding however the name was reached. Fields with
   different projections stay side by side as an overloaded projection, as
   Agda gathers the candidates of a qualified name from every module of that
   name. *)
let same_binding e (left : Session.entity Scope.entry)
    (right : Session.entity Scope.entry) =
  match (left.entity, right.entity) with
  | before, after when overloads_field e before after ->
      Some
        {
          Scope.entity =
            Session.Ambiguous
              ((match before with
               | Session.Ambiguous list -> list
               | entity -> [ entity ])
              @ [ after ]);
          fixity = Scope.merge_fixity left.fixity right.fixity;
          quoted = [];
        }
  | Session.Global { id = left_id; _ }, Session.Global { id = right_id; _ }
    when left_id = right_id && same_quotation left right ->
      Some left
  | Session.Constructors existing, Session.Constructors added ->
      Some (Session.merge_constructor_entries left right existing added)
  | Session.Synonym existing, Session.Synonym added ->
      Some
        {
          Scope.entity = Session.Synonym (Session.merge_synonyms existing added);
          fixity = Scope.merge_fixity left.fixity right.fixity;
          quoted = [];
        }
  | left_entity, right_entity
    when left_entity = right_entity && same_quotation left right ->
      Some left
  | _ -> None

(* Modules of one name stand side by side: [Reflects.recompute] is looked up
   in the module a file was imported as and in the module of the datatype
   that the file declares under the same name. *)
let bind_module e ~public name contents =
  e.Session.scope <-
    Scope.join_module ~merge:(same_binding e) e.scope name contents;
  if public then
    e.exports <-
      Scope.join_module ~merge:(same_binding e) e.exports name contents

let install_file e path contents =
  e.Session.scope <-
    Scope.import_file ~merge:(same_binding e) e.scope path contents

(* A qualified path can also contain a local module or another file.
   Replace it only while it points to this import's selected view. *)
let points_to e path view =
  List.iter (fun _ -> Core.tick e.Session.core) path;
  match Scope.find_module e.scope path with
  | Some bound ->
      Option.fold ~none:false
        ~some:(fun direct -> direct == view)
        (Scope.direct bound)
  | None -> false

(* Names re-exported from a module that was opened without its parameters
   keep those parameters, which are not parameters of the module that
   re-exports them. A module [from] that takes no parameters of its own any
   more, such as one applied to them, passes its submodules on as they are: what
   their definitions still take are the submodules' own parameters, as a
   record module's. *)
let foreign ~(from : Session.entity Scope.t) scope =
  let rec entity = function
    | Session.Global ({ parameters; _ } as entry) when parameters > 0 ->
        Session.Global { entry with parameters = 0; reexported = true }
    | Session.Notation notation ->
        Session.Notation
          { notation with Session.target = entity notation.Session.target }
    | Session.Erased_alias target -> Session.erase_alias (entity target)
    | other -> other
  in
  let applied =
    Scope.fold_names from None
      (fun _ (entry : Session.entity Scope.entry) found ->
        match (entry.entity, found) with
        | ( Session.Global { parameters; reexported = false; _ },
            (None | Some true) ) ->
            Some (parameters = 0)
        | _ -> found)
  in
  if applied = Some true then
    Scope.rebind scope
      ~names:(fun _ (entry : Session.entity Scope.entry) ->
        { entry with entity = entity entry.entity })
      ~modules:(fun _ inner -> inner)
  else Scope.map scope entity

(* Whether two entries of one name are the same thing, or may stand side by
   side: a definition reached a second way is itself, constructors share a
   name with constructors, and fields with fields. *)
let compatible e (left : Session.entity) (right : Session.entity) =
  let field = function
    | Session.Global { id; _ } ->
        Session.Ids.mem e.Session.session.field_names id
    | _ -> false
  in
  match (left, right) with
  | Session.Global { id = left_id; _ }, Session.Global { id = right_id; _ } ->
      left_id = right_id || (field left && field right)
  | Session.Constructors _, Session.Constructors _
  | Session.Synonym _, Session.Synonym _
  | Session.Notation _, Session.Notation _ ->
      true
  | left, right -> left = right

(* Either side of a public opening may already group several projections.
   Keep this separate from [compatible]: overlay must retain every candidate
   instead of replacing the group with the latest field. *)
let compatible_export e left right =
  let field entity = Option.is_some (field_id e entity) in
  let fields = function
    | Session.Ambiguous entries -> List.for_all field entries
    | entity -> field entity
  in
  compatible e left right || (fields left && fields right)

(* Add the constructors or pattern synonyms of [added] to an ambiguous name.
   Agda's scope keeps every binding a name reaches, so with [ℕ.zero],
   [Fin.zero], and a field [zero] in scope, a pattern [zero] still sees both
   constructors. Another binding that is already a candidate is kept. *)
let join_candidate (added : Session.entity Scope.entry) candidates =
  match added.entity with
  | Session.Constructors uses ->
      List.map
        (function
          | Session.Constructors before as candidate ->
              let existing = { added with entity = candidate; quoted = [] } in
              (Session.merge_constructor_entries added existing uses before)
                .entity
          | candidate -> candidate)
        candidates
  | Session.Synonym synonyms ->
      List.map
        (function
          | Session.Synonym before ->
              Session.Synonym (Session.merge_synonyms synonyms before)
          | candidate -> candidate)
        candidates
  | _ -> candidates

(* Opening joins constructors and pattern synonyms with existing overloads.
   For other compatible entries the later binding is taken. Incompatible
   entries produce an ambiguous name, reported when the name is used unless
   it overloads a projection. *)
let overlay e (existing : Session.entity Scope.entry)
    (added : Session.entity Scope.entry) =
  let candidates = function
    | Session.Ambiguous list -> list
    | entity -> [ entity ]
  in
  match (existing.entity, added.entity) with
  | before, after when overloads_field e before after ->
      {
        Scope.entity = Session.Ambiguous (candidates before @ [ after ]);
        fixity = Scope.merge_fixity added.fixity existing.fixity;
        quoted = [];
      }
  | Session.Constructors before, Session.Constructors after ->
      Session.merge_constructor_entries added existing after before
  | Session.Synonym before, Session.Synonym after ->
      {
        Scope.entity = Session.Synonym (Session.merge_synonyms after before);
        fixity = Scope.merge_fixity added.fixity existing.fixity;
        quoted = [];
      }
  | before, after
    when compatible e before after && same_quotation existing added ->
      if existing.quoted == added.quoted then added
      else { added with quoted = existing.quoted }
  | Session.Ambiguous list, after when List.exists (compatible e after) list ->
      { existing with entity = Session.Ambiguous (join_candidate added list) }
  | before, after ->
      let combined =
        {
          Scope.entity = Session.Ambiguous (candidates before @ candidates after);
          fixity = Scope.merge_fixity added.fixity existing.fixity;
          quoted = [];
        }
      in
      (match (before, after) with
      | Session.Global _, Session.Global _
        when Scope.is_conflicting combined.fixity ->
          e.Session.infix_pairs <-
            {
              Session.combined;
              Session.earlier = existing;
              Session.later = added;
              Session.selections = Session.Ids.create 2;
            }
            :: e.infix_pairs
      | _ -> ());
      combined

(* A plain import adds its selection to the file's qualified scope.
   Opening an import resets this scope to the original exports. Its
   directive affects only the names that become unqualified. *)
let bind_file e file path ~opened ~renamed ~exported selected =
  let bind contents =
    match path with
    | [ name ] -> bind_module e ~public:false name contents
    | _ -> install_file e path contents
  in
  if (not e.Session.file_scope) || e.nesting <> 0 then
    bind (if opened then exported else selected)
  else
    let previous = Session.Names.find_opt file e.file_aliases in
    let view =
      match previous with
      | _ when opened -> exported
      | None -> selected
      | Some { Session.qualified_view; _ }
        when qualified_view == exported && not renamed ->
          exported
      | Some { Session.qualified_view; _ } ->
          Scope.union
            ~merge:(fun before after ->
              Core.tick e.core;
              Some (overlay e before after))
            qualified_view selected
    in
    let paths =
      match previous with
      | None -> []
      | Some previous when previous.Session.qualified_view == view ->
          previous.alias_paths
      | Some previous ->
          List.filter
            (fun old ->
              if not (points_to e old previous.Session.qualified_view) then
                false
              else (
                install_file e old view;
                true))
            previous.alias_paths
    in
    let paths =
      if points_to e path view then paths
      else (
        bind view;
        if points_to e path view then path :: paths else paths)
    in
    e.file_aliases <-
      Session.Names.add file
        { Session.qualified_view = view; Session.alias_paths = paths }
        e.file_aliases

(* Bring the names of an opened module into scope. What is opened [public]
   becomes the module's own, so there a name that the module already exports
   as something else is declared twice. *)
let merge_scope e token ~public (contents : Session.entity Scope.t) =
  let add scope name (entry : Session.entity Scope.entry) =
    Scope.add scope name
      (match Scope.find scope name with
      | Some existing -> overlay e existing entry
      | None -> entry)
  in
  Scope.fold_names contents ()
    (fun name (entry : Session.entity Scope.entry) () ->
      (if public then
         match Scope.find e.Session.exports name with
         | Some existing
           when not (compatible_export e existing.entity entry.entity) ->
             Session.fail e token
               ("duplicate definition of " ^ name
              ^ ": the module already exports that name")
         | _ -> ());
      e.scope <- add e.scope name entry;
      if public then e.exports <- add e.exports name entry);
  Scope.fold_modules contents () (fun name inner () ->
      bind_module e ~public name inner)

let install_where e token name contents ~public =
  match name with
  | None -> merge_scope e token ~public contents
  | Some name ->
      e.Session.scope <- Scope.add_module e.scope [ name ] contents;
      if public then e.exports <- Scope.add_module e.exports [ name ] contents

(* A name that a directive mentions, with its token. [module x] is a
   different name from [x]. *)
let mention e (item : Parse.item) =
  ((item.module_, Session.text e item.name), item.name)

(* [using] may mention a name twice; Agda drops the repeats with a warning. *)
let distinct_uses e (directive : Parse.directive) =
  let kept =
    List.fold_left
      (fun kept (item : Parse.item) ->
        let ((key, _) as used) = mention e item in
        if List.mem_assoc key kept then kept else used :: kept)
      []
      (Option.value directive.using ~default:[])
    |> List.rev
  in
  let items = Option.value directive.using ~default:[] in
  (match
     List.filter
       (fun (item : Parse.item) ->
         let key, _ = mention e item in
         List.length
           (List.filter (fun other -> fst (mention e other) = key) items)
         > 1)
       items
   with
  | [] -> ()
  | (first : Parse.item) :: _ as repeated ->
      let show ((module_, name), _) =
        if module_ then "module " ^ name else name
      in
      let names =
        List.sort_uniq compare
          (List.map (fun item -> show (mention e item)) repeated)
      in
      Session.warn e first.name DuplicateUsing
        ("Duplicates in `using` directive: " ^ String.concat " " names));
  kept

(* Report the names mentioned more than once, at the second mention of the
   first such name. *)
let reject_repeats e what mentions =
  let rec repeats seen found = function
    | [] -> List.rev found
    | (key, token) :: rest ->
        if List.mem key seen && not (List.mem_assoc key found) then
          repeats seen ((key, token) :: found) rest
        else repeats (key :: seen) found rest
  in
  match repeats [] [] mentions with
  | [] -> ()
  | (_, token) :: _ as found ->
      (* Agda lists modules before names, each in name order. *)
      let found =
        List.sort
          (fun ((left_module, left), _) ((right_module, right), _) ->
            compare (not left_module, left) (not right_module, right))
          found
      in
      let show ((module_, name), _) =
        if module_ then "module " ^ name else name
      in
      Session.fail e token
        (what found ^ String.concat ", " (List.map show found))

(* Agda's [verifyImportDirective]: no name may be mentioned twice among
   [using], [hiding], and the sources of [renaming]. *)
let check_mentions e (directive : Parse.directive) =
  reject_repeats e
    (fun found ->
      if List.length found = 1 then "repeated name in import directive: "
      else "repeated names in import directive: ")
    (distinct_uses e directive
    @ List.map (mention e) directive.hiding
    @ List.map
        (fun (rename : Parse.rename) -> mention e rename.from)
        directive.renaming)

(* Agda's [DuplicateImports]: the names that [using] and [renaming] bring
   into scope may not overlap. A renamed module is brought in as a module. *)
let check_targets e (directive : Parse.directive) =
  reject_repeats e
    (fun _ -> "ambiguous imports from the directive for ")
    (distinct_uses e directive
    @ List.map
        (fun (rename : Parse.rename) ->
          ((rename.from.module_, Session.text e rename.to_), rename.to_))
        directive.renaming)

let select e (contents : Session.entity Scope.t) (directive : Parse.directive) =
  (* Agda's [checkNoFixityInRenamingModule]. *)
  List.iter
    (fun (rename : Parse.rename) ->
      match rename.fixity with
      | Some fixity when rename.from.module_ ->
          Session.warn e fixity.token FixityInRenamingModule
            "Modules do not have fixity"
      | _ -> ())
    directive.renaming;
  check_mentions e directive;
  (* With [using], [hiding] only keeps out a module whose name is used. *)
  (match directive.using with
  | Some items -> (
      let used (item : Parse.item) =
        List.exists
          (fun (other : Parse.item) ->
            (not other.module_)
            && String.equal
                 (Session.text e other.name)
                 (Session.text e item.name))
          items
      in
      match
        List.filter
          (fun (item : Parse.item) -> (not item.module_) || not (used item))
          directive.hiding
      with
      | [] -> ()
      | (first : Parse.item) :: _ as useless ->
          Session.warn e first.name UselessHiding
            ("Ignoring names in `hiding' directive: "
            ^ String.concat ", "
                (List.map
                   (fun (item : Parse.item) ->
                     (if item.module_ then "module " else "")
                     ^ Session.text e item.name)
                   useless)))
  | None -> ());
  (* Agda's [ModuleDoesntExport] is a warning: a name the module does not
     export is dropped from the directive, which then applies as written
     without it. *)
  let exported (item : Parse.item) =
    let name = Session.text e item.name in
    if item.module_ then Scope.find_module contents [ name ] <> None
    else Scope.find contents name <> None
  in
  let missing =
    List.filter
      (fun item -> not (exported item))
      (Option.value directive.using ~default:[]
      @ directive.hiding
      @ List.map (fun (rename : Parse.rename) -> rename.from) directive.renaming
      )
  in
  let directive =
    match missing with
    | [] -> directive
    | (first : Parse.item) :: _ ->
        Session.warn e first.name ModuleDoesntExport
          ("The module doesn't export the following: "
          ^ String.concat ", "
              (List.map
                 (fun (item : Parse.item) ->
                   (if item.module_ then "module " else "")
                   ^ Session.text e item.name)
                 missing));
        {
          directive with
          using = Option.map (List.filter exported) directive.using;
          hiding = List.filter exported directive.hiding;
          renaming =
            List.filter
              (fun (rename : Parse.rename) -> exported rename.from)
              directive.renaming;
        }
  in
  let find (item : Parse.item) =
    let name = Session.text e item.name in
    if item.module_ then (
      if Scope.find_module contents [ name ] = None then
        Session.fail e item.name
          ("the module does not export the module " ^ name))
    else if Scope.find contents name = None then
      Session.fail e item.name ("the module does not export " ^ name);
    name
  in
  let hidden_modules =
    List.map
      (fun (item : Parse.item) -> Session.text e item.name)
      directive.hiding
  in
  (* A name that is used or renamed takes the module of the same name with
     it, if there is one, unless that module is hidden; [module x] is the
     module alone. *)
  let add result (item : Parse.item) target fixity =
    let name = find item in
    if item.module_ then
      (* A module renamed onto a kept one stands beside it, as Agda's
         ClashesViaRenaming leaves both: [open] of the name is ambiguous. *)
      Scope.clash_module ~merge:(same_binding e) result target
        (Option.get (Scope.find_module contents [ name ]))
    else
      let entry = Option.get (Scope.find contents name) in
      let entry =
        match fixity with
        | None -> entry
        | Some (fixity : Parse.rename_fixity) ->
            let fixity =
              Session.mixfix_fixity fixity.associativity fixity.level
            in
            let override = Session.reflected_fixity fixity in
            let refix = function
              | Core.Defined_name id | Core.Refixed_name (id, _) ->
                  Core.Refixed_name (id, override)
              | Core.Copied_name previous ->
                  Core.Copied_name { previous with refixed = Some override }
            in
            {
              entry with
              fixity;
              quoted = List.map refix (Session.entry_names entry);
            }
      in
      (match entry.entity with
      | Session.Global { id; _ } when not (String.equal name target) ->
          Session.note_literal_name e id target
      | _ -> ());
      (* A renamed name joins what is already there under its new name, as
         when opening: Agda reports the clash, and a use of an ambiguous
         name is an error. *)
      let result =
        Scope.add result target
          (match Scope.find result target with
          | Some existing -> overlay e existing entry
          | None -> entry)
      in
      match Scope.find_module contents [ name ] with
      | Some inner when not (List.mem name hidden_modules) ->
          Scope.clash_module ~merge:(same_binding e) result target inner
      | _ -> result
  in
  let renamed =
    List.map
      (fun (rename : Parse.rename) -> (find rename.from, rename))
      directive.renaming
  in
  (* [hiding (x)] hides the name [x] and the module [x]; [hiding (module x)]
     hides the module only. *)
  let hidden =
    List.filter_map
      (fun (item : Parse.item) ->
        if item.module_ then None else Some (find item))
      directive.hiding
  in
  List.iter
    (fun (item : Parse.item) -> if item.module_ then ignore (find item))
    directive.hiding;
  Option.iter (List.iter (fun item -> ignore (find item))) directive.using;
  check_targets e directive;
  (* A notation comes and goes with the name it was declared for. *)
  let notations_of keep result =
    Scope.fold_names contents result (fun name entry result ->
        match entry.entity with
        | Session.Notation notation when keep notation.Session.target_name ->
            Scope.add result name entry
        | _ -> result)
  in
  let base =
    match directive.using with
    | Some items ->
        let chosen =
          List.filter_map
            (fun (item : Parse.item) ->
              if item.module_ then None else Some (Session.text e item.name))
            items
          @ List.map fst renamed
        in
        (* A using list can discard every export without removing the module
           itself from the scope of a subsequent declaration. *)
        let selection =
          {
            (Scope.empty ()) with
            identity = contents.Scope.identity;
            telescope = contents.telescope;
          }
        in
        notations_of
          (fun target -> List.mem target chosen)
          (List.fold_left
             (fun result (item : Parse.item) ->
               add result item (Session.text e item.name) None)
             selection items)
    | None ->
        Scope.filter contents
          ~names:(fun name (entry : Session.entity Scope.entry) ->
            match entry.entity with
            | Session.Notation notation ->
                not (List.mem notation.Session.target_name hidden)
            | _ -> not (List.mem name hidden || List.mem_assoc name renamed))
          ~modules:(fun name _ ->
            not (List.mem name hidden_modules || List.mem_assoc name renamed))
  in
  List.fold_left
    (fun result (_, (rename : Parse.rename)) ->
      add result rename.from (Session.text e rename.to_) rename.fixity)
    base renamed

(* The names a directive lists stand for what the module binds them to. *)
let note_directive e contents (directive : Parse.directive) =
  let item (item : Parse.item) token =
    let spelling = Session.text e item.name in
    if item.module_ then
      match Scope.find_module contents [ spelling ] with
      | Some nested when nested.Scope.identity <> "" ->
          Session.note_module_name e ~first:token ~last:token nested.identity
      | Some _ | None -> ()
    else
      match Scope.find contents spelling with
      | Some entry -> Session.note_entity e token entry.Scope.entity
      | None -> ()
  in
  List.iter
    (fun (listed : Parse.item) -> item listed listed.name)
    (Option.value directive.using ~default:[] @ directive.hiding);
  List.iter
    (fun (rename : Parse.rename) ->
      item rename.from rename.from.name;
      item rename.from rename.to_)
    directive.renaming

let apply_directive e _token contents (directive : Parse.directive) =
  if Session.navigating e then note_directive e contents directive;
  match (directive.using, directive.hiding, directive.renaming) with
  | None, [], [] -> contents
  | _ -> select e contents directive
