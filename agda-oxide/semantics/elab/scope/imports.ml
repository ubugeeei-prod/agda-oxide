include Imports_scope

(* A name that a directive mentions, with its token. [module x] is a
   different name from [x]. *)
let mention e (item : Parse.item) =
  ((item.module_, Session.text e item.name), item.name)

let show_mention ((module_, name), _) =
  if module_ then "module " ^ name else name

let show_items e items =
  List.map (fun item -> show_mention (mention e item)) items
  |> String.concat ", "

let used_items (directive : Parse.directive) =
  Option.value directive.using ~default:[]

(* [using] may mention a name twice; Agda drops the repeats with a warning. *)
let distinct_uses e directive =
  let uses = List.map (mention e) (used_items directive) in
  let mentions key = List.filter (fun (other, _) -> other = key) uses in
  (match List.filter (fun (key, _) -> List.length (mentions key) > 1) uses with
  | [] -> ()
  | (_, token) :: _ as repeated ->
      let names = List.sort_uniq compare (List.map show_mention repeated) in
      Session.warn e token DuplicateUsing
        ("Duplicates in `using` directive: " ^ String.concat " " names));
  List.fold_left
    (fun kept ((key, _) as use) ->
      if List.mem_assoc key kept then kept else use :: kept)
    [] uses
  |> List.rev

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
      Session.fail e token
        (what found ^ String.concat ", " (List.map show_mention found))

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

(* Agda's [checkNoFixityInRenamingModule]. *)
let warn_module_fixities e (directive : Parse.directive) =
  List.iter
    (fun (rename : Parse.rename) ->
      match rename.fixity with
      | Some fixity when rename.from.module_ ->
          Session.warn e fixity.token FixityInRenamingModule
            "Modules do not have fixity"
      | _ -> ())
    directive.renaming

(* With [using], [hiding] only keeps out a module whose name is used. *)
let warn_useless_hiding e (directive : Parse.directive) =
  match directive.using with
  | None -> ()
  | Some items -> (
      let used (item : Parse.item) =
        List.exists
          (fun other ->
            fst (mention e other) = (false, Session.text e item.name))
          items
      in
      match
        List.filter
          (fun (item : Parse.item) -> not (item.module_ && used item))
          directive.hiding
      with
      | [] -> ()
      | first :: _ as useless ->
          Session.warn e first.name UselessHiding
            ("Ignoring names in `hiding' directive: " ^ show_items e useless))

(* Agda's [ModuleDoesntExport] is a warning: a name the module does not
   export is dropped from the directive, which then applies as written
   without it. *)
let keep_exported e contents (directive : Parse.directive) =
  let exported (item : Parse.item) =
    let name = Session.text e item.name in
    if item.module_ then Option.is_some (Scope.find_module contents [ name ])
    else Option.is_some (Scope.find contents name)
  in
  let sources =
    List.map (fun (rename : Parse.rename) -> rename.from) directive.renaming
  in
  match
    List.filter
      (fun item -> not (exported item))
      (used_items directive @ directive.hiding @ sources)
  with
  | [] -> directive
  | first :: _ as missing ->
      Session.warn e first.name ModuleDoesntExport
        ("The module doesn't export the following: " ^ show_items e missing);
      {
        directive with
        using = Option.map (List.filter exported) directive.using;
        hiding = List.filter exported directive.hiding;
        renaming =
          List.filter
            (fun (rename : Parse.rename) -> exported rename.from)
            directive.renaming;
      }

(* The entry with the fixity that [renaming] gives it, if any. *)
let with_fixity (entry : Session.entity Scope.entry) = function
  | None -> entry
  | Some (fixity : Parse.rename_fixity) ->
      let fixity = Session.mixfix_fixity fixity.associativity fixity.level in
      let override = Session.reflected_fixity fixity in
      let refix = function
        | Term.Defined_name id | Term.Refixed_name (id, _) ->
            Term.Refixed_name (id, override)
        | Term.Copied_name previous ->
            Term.Copied_name { previous with refixed = Some override }
      in
      { entry with fixity; quoted = List.map refix (Session.entry_names entry) }

(* What a directive selects from. Its items are all exported. *)
type selection = {
  contents : Session.entity Scope.t;
  hidden_names : string list;
  (* [hiding (x)] hides the name [x] and the module [x]; [hiding (module x)]
     hides the module only. *)
  hidden_modules : string list;
  renamed : (string * Parse.rename) list;  (** With the original names. *)
}

let selection e contents (directive : Parse.directive) =
  let spelling (item : Parse.item) = Session.text e item.name in
  {
    contents;
    hidden_names =
      List.filter (fun (item : Parse.item) -> not item.module_) directive.hiding
      |> List.map spelling;
    hidden_modules = List.map spelling directive.hiding;
    renamed =
      List.map
        (fun (rename : Parse.rename) -> (spelling rename.from, rename))
        directive.renaming;
  }

(* Add an item to [result] under the name [target]. A name that is used or
   renamed takes the module of the same name with it, if there is one, unless
   that module is hidden; [module x] is the module alone. *)
let add_item e { contents; hidden_modules; _ } result (item : Parse.item)
    ?fixity target =
  let name = Session.text e item.name in
  (* A module renamed onto a kept one stands beside it, as Agda's
     ClashesViaRenaming leaves both: [open] of the name is ambiguous. *)
  let add_module result =
    Scope.clash_module ~merge:(same_binding e) result target
  in
  if item.module_ then
    add_module result (Option.get (Scope.find_module contents [ name ]))
  else
    let entry = with_fixity (Option.get (Scope.find contents name)) fixity in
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
        add_module result inner
    | _ -> result

(* What [using] brings in under its own name. A notation comes with the name
   it was declared for. *)
let add_used e ({ contents; renamed; _ } as selection) items =
  (* A using list can discard every export without removing the module
     itself from the scope of a subsequent declaration. *)
  let nothing =
    {
      (Scope.empty ()) with
      identity = contents.Scope.identity;
      telescope = contents.telescope;
    }
  in
  let used =
    List.fold_left
      (fun result (item : Parse.item) ->
        add_item e selection result item (Session.text e item.name))
      nothing items
  in
  let chosen =
    List.map fst renamed
    @ List.filter_map
        (fun (item : Parse.item) ->
          if item.module_ then None else Some (Session.text e item.name))
        items
  in
  Scope.fold_names contents used (fun name entry result ->
      match entry.entity with
      | Session.Notation { target_name; _ } when List.mem target_name chosen ->
          Scope.add result name entry
      | _ -> result)

(* What stays under its own name without [using]. A notation goes with the
   name it was declared for. *)
let keep_unlisted { contents; hidden_names; hidden_modules; renamed } =
  Scope.filter contents
    ~names:(fun name (entry : Session.entity Scope.entry) ->
      match entry.entity with
      | Session.Notation { target_name; _ } ->
          not (List.mem target_name hidden_names)
      | _ -> not (List.mem name hidden_names || List.mem_assoc name renamed))
    ~modules:(fun name _ ->
      not (List.mem name hidden_modules || List.mem_assoc name renamed))

(* Like Agda's [applyImportDirective_], intersect the renamed exports with the
   retained ones. Comparing with the names added so far instead would count
   those that the same renaming list introduces. *)
let warn_clashes e { contents; hidden_modules; _ } ~retained
    (source, (rename : Parse.rename)) =
  let target = Session.text e rename.to_ in
  let brings_module =
    rename.from.module_
    || (not (List.mem source hidden_modules))
       && Option.is_some (Scope.find_module contents [ source ])
  in
  if (not rename.from.module_) && Option.is_some (Scope.find retained target)
  then
    Session.warn e rename.to_ ClashesViaRenaming
      ("Name clashes introduced by `renaming': " ^ target);
  if Option.is_some (Scope.find_module retained [ target ]) && brings_module
  then
    Session.warn e rename.to_ ClashesViaRenaming
      ("Module clashes introduced by `renaming': " ^ target)

let select e contents directive =
  warn_module_fixities e directive;
  check_mentions e directive;
  warn_useless_hiding e directive;
  let directive = keep_exported e contents directive in
  check_targets e directive;
  let selection = selection e contents directive in
  let retained =
    match directive.using with
    | Some items -> add_used e selection items
    | None -> keep_unlisted selection
  in
  List.fold_left
    (fun result ((_, rename) as renamed) ->
      warn_clashes e selection ~retained renamed;
      add_item e selection result rename.from ?fixity:rename.fixity
        (Session.text e rename.to_))
    retained selection.renamed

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
    (used_items directive @ directive.hiding);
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
