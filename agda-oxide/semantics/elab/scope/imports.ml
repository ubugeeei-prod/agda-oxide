include Imports_scope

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
              | Term.Defined_name id | Term.Refixed_name (id, _) ->
                  Term.Refixed_name (id, override)
              | Term.Copied_name previous ->
                  Term.Copied_name { previous with refixed = Some override }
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
    (fun result (source, (rename : Parse.rename)) ->
      (* Like Agda's applyImportDirective_, intersect the renamed exports
         with the retained ones. Comparing with the accumulator instead
         would count names introduced by this same renaming list. *)
      let target = Session.text e rename.to_ in
      if (not rename.from.module_) && Option.is_some (Scope.find base target)
      then
        Session.warn e rename.to_ ClashesViaRenaming
          ("Name clashes introduced by `renaming': " ^ target);
      if
        Option.is_some (Scope.find_module base [ target ])
        && (rename.from.module_
           || (not (List.mem source hidden_modules))
              && Option.is_some (Scope.find_module contents [ source ]))
      then
        Session.warn e rename.to_ ClashesViaRenaming
          ("Module clashes introduced by `renaming': " ^ target);
      add result rename.from target rename.fixity)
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
