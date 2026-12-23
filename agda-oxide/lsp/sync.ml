(* Document synchronization: open, full-text and ranged changes, close, and
   watched import files, with the diagnostics published for each new
   snapshot. *)

module Imports = Document_imports
module Files = Map.Make (String)
module Paths = Imports.Paths

type files = Imports.files = {
  includes : string list @@ global;
  read : string -> limit:int -> (Source.t option, Check.import_error) result
  @@ global;
  libraries : Owning_library.files option @@ global;
}

(* A check either reports its warnings or fails with its errors, sorted by
   position: the first error and those found by continuing past it. *)
type report = (Check.diagnostic list, Check.diagnostic list) result

type checked = {
  dependencies : Imports.dependencies;
  owned : bool;  (** Whether a library file owns the document. *)
  report : report;
  navigation : Check.navigation;
}

type entry = { document : Workspace.document; mutable checked : checked option }

(* The goals of a document, valid while its source and its check stay the
   ones they were computed for. *)
type goal_entry = {
  goal_source : Source.t;
  goal_check : checked option;
  goals : Goals.t;
  previous : Goals.t option; (* The goals this entry replaced. *)
}

(* A document whose changes are applied and whose check waits for
   [check_deferred], with whether any of those changes altered its text. *)
type deferred = { uri : string; mutable changed : bool }

type t = {
  workspace : Workspace.t;
  mutable open_files : entry Files.t;
  goal_entries : (string, goal_entry) Hashtbl.t;
  mutable deferred : deferred list;  (** Newest first, one per document. *)
}

let create workspace =
  {
    workspace;
    open_files = Files.empty;
    goal_entries = Hashtbl.create 8;
    deferred = [];
  }

let workspace sync = sync.workspace

let overlay sync path =
  Option.map
    (fun entry -> Workspace.source entry.document)
    (Files.find_opt path sync.open_files)

let with_syntax sync (files @ local) path document check =
  match Workspace.syntax document with
  | Error error -> (Error error, Imports.empty)
  | Ok syntax ->
      let source_bytes = Source.length (Workspace.source document) in
      Imports.with_loader ~files ~overlay:(overlay sync) ~path ~source_bytes
        syntax check

(* Positions are kept; the retained report does not own the source. *)
let report ?(errors = []) result : report =
  let unowned (diagnostic : Check.diagnostic) =
    { diagnostic with source = None }
  in
  match result with
  | Ok checked -> Ok (List.map unowned (Check.warnings checked))
  | Error error ->
      Error
        (List.map unowned (match errors with [] -> [ error ] | _ -> errors))

(* A check that [interrupt] stops raises [Check.Cancelled] and changes
   nothing that a later check reads as its result. *)
let check_file ?interrupt sync (files @ local) path entry =
  let max_steps = Workspace.max_steps sync.workspace in
  let outcome = ref None in
  let owned = ref false in
  let result, dependencies =
    with_syntax sync files path entry.document
      (fun ~library ~load ~speculate syntax ->
        owned := library <> Check.No_library;
        let imports = Workspace.imports sync.workspace in
        let recovered =
          Recovery.check ~max_steps ~path
            ~run:(fun ?max_steps:limit ~navigate syntax ->
              Check.from_syntax_editor ~library ?interrupt imports
                ~further:(Option.is_some limit)
                ~max_steps:(Option.value limit ~default:max_steps)
                ~navigate ~path ~load ~speculate syntax)
            syntax
        in
        outcome := Some recovered;
        recovered.result)
  in
  let errors, navigation =
    match !outcome with
    | Some recovered -> (recovered.errors, recovered.navigation)
    | None -> ([], Check.no_navigation ())
  in
  let report = report ~errors result in
  entry.checked <- Some { dependencies; owned = !owned; report; navigation };
  report

(* What the current check of a document resolved: the check with its
   imports for a local file checked with the host's files, else the
   standalone check. *)
let resolutions sync (files @ local) document =
  match (files, Imports.file_path (Workspace.uri document)) with
  | Some _, Some path -> (
      match Files.find_opt path sync.open_files with
      | Some { checked = Some checked; _ } -> checked.navigation
      | Some { checked = None; _ } | None -> Workspace.resolutions document)
  | _ -> Workspace.resolutions document

let navigation sync (files @ local) document =
  Check.navigation_index (resolutions sync files document)

let prove sync (files @ local) document =
  match (files, Imports.file_path (Workspace.uri document)) with
  | Some files, Some path -> (
      match Files.find_opt path sync.open_files with
      | Some { checked = Some checked; _ }
        when checked.owned || not (Imports.is_empty checked.dependencies) ->
          let max_steps = Workspace.max_steps sync.workspace in
          fst
            (with_syntax sync files path document
               (fun ~library ~load ~speculate:_ syntax ->
                 Prove.from_syntax ~library ~max_steps ~path ~load syntax))
      | _ -> Workspace.prove document)
  | _ -> Workspace.prove document

let with_imports sync (files @ local) document run =
  match
    ( files,
      Imports.file_path (Workspace.uri document),
      Workspace.syntax document )
  with
  | Some files, Some path, Ok syntax ->
      let source_bytes = Source.length (Workspace.source document) in
      fst
        (Imports.with_loader ~files ~overlay:(overlay sync) ~path ~source_bytes
           syntax (fun ~library ~load:_ ~speculate _ ->
             let _, rewind = speculate () in
             run ~library ~path ~rewind))
  | _ ->
      run ~library:Check.No_library ~path:"<source>" ~rewind:(fun () _ ->
          Check.Missing)

(* An error in an imported file is reported with that file's position. *)
let check_error document (error : Check.diagnostic) =
  match error.file with
  | None ->
      Wire.diagnostic document ~severity:1 ~start:error.start
        ~length:error.length error.message
  | Some path ->
      Wire.unplaced_error
        (Printf.sprintf "%s:%d:%d: %s" path error.line error.column
           error.message)

let lint_warnings document =
  match Workspace.lint document with
  | Error _ -> []
  | Ok report ->
      List.map
        (fun (warning : Lint.diagnostic) ->
          Wire.diagnostic document ~severity:2 ~start:warning.start
            ~length:warning.length warning.message)
        report.diagnostics

let check_warning document (warning : Check.diagnostic) =
  Wire.diagnostic document ~severity:2 ~start:warning.start
    ~length:warning.length warning.message

let diagnostics document (report : report) =
  let messages =
    try
      let checked =
        match report with
        | Ok warnings -> List.map (check_warning document) warnings
        | Error errors -> List.map (check_error document) errors
      in
      checked @ lint_warnings document
    with Index.Resource_exhausted ->
      [ Wire.unplaced_error "position index resource budget exhausted" ]
  in
  Wire.publish ~uri:(Workspace.uri document)
    ~version:(Workspace.version document)
    messages

type open_request = { uri : string; version : int; source : Source.t }

let parse_open value =
  let item = Wire.require_object (Wire.required value "textDocument") in
  let uri = Wire.text (Wire.required item "uri") in
  let version = Wire.integer (Wire.required item "version") in
  if Wire.text (Wire.required item "languageId") <> "agda" then
    Wire.invalid "expected Agda document";
  let source = Source.of_string (Wire.text (Wire.required item "text")) in
  { uri; version; source }

let standalone_diagnostics document =
  diagnostics document
    (report ~errors:(Workspace.errors document) (Workspace.check document))

(* Re-check the open documents whose checks read a changed path, or every
   checked document when a library file changed. *)
let refresh_dependents ?(libraries = false) sync (files @ local) changed =
  let rec collect messages bindings =
    match bindings () with
    | Seq.Nil -> List.rev messages
    | Seq.Cons ((path, entry), rest) ->
        let messages =
          match entry.checked with
          | Some checked
            when (not (Paths.mem path changed))
                 && (libraries || Imports.affected checked.dependencies changed)
            ->
              let report = check_file sync files path entry in
              diagnostics entry.document report :: messages
          | _ -> messages
        in
        collect messages rest
  in
  collect [] (Files.to_seq sync.open_files) [@nontail]

(* The Agda files that changed on disk and are not open, and whether a
   library file changed, from at most 4096 events naming at most 128 KiB of
   URIs. *)
let watched_paths sync value =
  let events =
    match Wire.required value "changes" with
    | Json.Array events -> events
    | _ -> Wire.invalid "expected watched file changes array"
  in
  let rec collect paths libraries remaining bytes = function
    | [] -> (paths, libraries)
    | event :: rest ->
        if remaining = 0 then Wire.resource ();
        let event = Wire.require_object event in
        let kind = Wire.integer (Wire.required event "type") in
        if kind < 1 || kind > 3 then
          Wire.invalid "invalid watched file change type";
        let uri = Wire.text (Wire.required event "uri") in
        let bytes = bytes - String.length uri in
        if bytes < 0 then Wire.resource ();
        let path = Imports.file_path uri in
        let paths =
          match path with
          | Some path
            when Option.is_some (Lex.source_suffix path)
                 && not (Files.mem path sync.open_files) ->
              Paths.add path paths
          | _ -> paths
        in
        let libraries =
          libraries
          ||
          match path with
          | Some path -> Filename.check_suffix path ".agda-lib"
          | None -> false
        in
        collect paths libraries (remaining - 1) bytes rest
  in
  collect Paths.empty false 4096 (128 * 1024) events

let did_change_watched_files sync (files @ local) value =
  match files with
  | None -> []
  | Some files ->
      let changed, libraries = watched_paths sync value in
      (* A library file can change the flags and include directories of any
         module, so every document checked with libraries is checked again. *)
      let libraries = libraries && Option.is_some files.libraries in
      if Paths.is_empty changed && not libraries then []
      else refresh_dependents ~libraries sync files changed [@nontail]

let did_open sync (files @ local) { uri; version; source } =
  match (files, Imports.file_path uri) with
  | Some files, Some path ->
      if Files.mem path sync.open_files then raise Workspace.Already_open;
      let document =
        Workspace.open_document sync.workspace ~uri ~version source
      in
      let entry = { document; checked = None } in
      sync.open_files <- Files.add path entry sync.open_files;
      let report = check_file sync files path entry in
      diagnostics document report
      :: refresh_dependents sync files (Paths.singleton path)
  | _ ->
      let document =
        Workspace.open_document sync.workspace ~uri ~version source
      in
      [ standalone_diagnostics document ]

type position = { line : int; character : int }
type range_edit = { first : position; last : position; inserted : string }
type change = Whole of Source.t | Range of range_edit

let parse_position value =
  let fields = Wire.require_object value in
  let line = Wire.integer (Wire.required fields "line") in
  let character = Wire.integer (Wire.required fields "character") in
  if line < 0 || character < 0 then Wire.invalid "negative edit position";
  { line; character }

let parse_change value =
  let fields = Wire.require_object value in
  let inserted = Wire.text (Wire.required fields "text") in
  match Json.object_member fields "range" with
  | None ->
      if Json.object_member fields "rangeLength" <> None then
        Wire.invalid "rangeLength requires an edit range";
      Whole (Source.of_string inserted)
  | Some value ->
      let fields = Wire.require_object value in
      let first = parse_position (Wire.required fields "start") in
      let last = parse_position (Wire.required fields "end") in
      if
        first.line > last.line
        || (first.line = last.line && first.character > last.character)
      then Wire.invalid "reversed edit range";
      Range { first; last; inserted }

let range_offsets document initial source index first last =
  let indexed index =
    let offset position =
      Index.byte_offset_clamped index ~line:position.line
        ~character:position.character
    in
    (offset first, offset last, Some index)
  in
  let prefix position =
    Index.byte_offset_prefix source ~max_bytes:4096 ~line:position.line
      ~character:position.character
  in
  try
    match index with
    | Some index -> indexed index
    | None -> (
        match (prefix first, prefix last) with
        | Some start, Some stop -> (start, stop, None)
        | _ ->
            let index =
              if source == initial then Workspace.positions document
              else Index.create source
            in
            indexed index)
  with Invalid_argument _ -> Wire.invalid "invalid UTF-16 edit position"

(* Apply one ranged edit to [source], charging its bytes to [work]. The
   position index survives only when the source is unchanged. *)
let apply_range workspace document initial ~work source index
    { first; last; inserted } =
  let work = work - Source.length source in
  if work < 0 then Wire.resource ();
  let start, stop, index =
    range_offsets document initial source index first last
  in
  let removed = stop - start in
  let retained = Source.length source - removed in
  let added = String.length inserted in
  let limit = min work (Workspace.source_byte_limit workspace document) in
  if added > limit - retained then Wire.resource ();
  let next =
    match Source.replace source ~start ~removed ~inserted with
    | Ok next -> next
    | Error Invalid_range -> Wire.invalid "invalid byte range for edit"
    | Error Too_large -> Wire.resource ()
  in
  let index = if source == next then index else None in
  (next, index, work - retained - added)

(* Replay at most 4096 changes in order within 64 MiB of edit work. *)
let latest_source workspace document initial value =
  let changes =
    match Wire.required value "contentChanges" with
    | Json.Array changes -> changes
    | _ -> Wire.invalid "expected contentChanges array"
  in
  let rec latest remaining work source index = function
    | [] -> source
    | value :: rest -> (
        if remaining = 0 then Wire.resource ();
        match parse_change value with
        | Whole next -> latest (remaining - 1) work next None rest
        | Range edit ->
            let next, index, work =
              apply_range workspace document initial ~work source index edit
            in
            latest (remaining - 1) work next index rest)
  in
  latest 4096 (64 * 1024 * 1024) initial None changes

let change_snapshot workspace identifier document value =
  (* A rejected new snapshot cannot leave the old one available as if it were
     synchronized. Stale older messages above leave the current snapshot alone. *)
  try
    let version = Wire.integer (Wire.required identifier "version") in
    if version <= Workspace.version document then raise Workspace.Stale_version;
    let before = Workspace.source document in
    let source = latest_source workspace document before value in
    Workspace.change workspace document ~version source;
    before != Workspace.source document
  with
  | Workspace.Stale_version -> raise Workspace.Stale_version
  | Wire.Request_error (code, message) ->
      Workspace.close workspace document;
      raise (Wire.Request_error (code, message ^ "; reopen the document"))
  | error ->
      Workspace.close workspace document;
      raise error

exception
  Rejected_update of { uri : string; error : exn; diagnostics : Json.t list }

let closed_diagnostics sync (files @ local) uri =
  Hashtbl.remove sync.goal_entries uri;
  let dependents =
    match (files, Imports.file_path uri) with
    | Some files, Some path when Files.mem path sync.open_files ->
        sync.open_files <- Files.remove path sync.open_files;
        refresh_dependents sync files (Paths.singleton path) [@nontail]
    | _ -> []
  in
  Wire.publish ~uri [] :: dependents

(* Recheck a file only when its source changed, and then its dependents. *)
let changed_diagnostics sync (files @ local) document ~changed =
  match (files, Imports.file_path (Workspace.uri document)) with
  | Some files, Some path -> (
      match Files.find_opt path sync.open_files with
      | Some entry ->
          let report =
            match entry.checked with
            | Some checked when not changed -> checked.report
            | _ -> check_file sync files path entry
          in
          let current = diagnostics document report in
          if changed then
            current :: refresh_dependents sync files (Paths.singleton path)
          else [ current ]
      | None -> [ standalone_diagnostics document ])
  | _ -> [ standalone_diagnostics document ]

let defer_check sync uri changed =
  match
    List.find_opt
      (fun (entry : deferred) -> String.equal entry.uri uri)
      sync.deferred
  with
  | Some entry -> entry.changed <- entry.changed || changed
  | None -> sync.deferred <- { uri; changed } :: sync.deferred

let check_deferred sync (files @ local) =
  let rec check messages = function
    | [] -> List.concat (List.rev messages)
    | ({ uri; changed } : deferred) :: rest ->
        let messages =
          match Workspace.find sync.workspace ~uri with
          | Some document ->
              changed_diagnostics sync files document ~changed :: messages
          | None -> messages
        in
        check messages rest
  in
  let deferred = List.rev sync.deferred in
  sync.deferred <- [];
  check [] deferred [@nontail]

(* Forget the deferred check of a document, and return whether any of its
   deferred changes altered the text. *)
let take_deferred sync uri =
  let own, others =
    List.partition
      (fun (entry : deferred) -> String.equal entry.uri uri)
      sync.deferred
  in
  sync.deferred <- others;
  List.exists (fun entry -> entry.changed) own

let did_change ?(defer = false) sync (files @ local) value =
  let identifier, document = Wire.document sync.workspace value in
  let uri = Workspace.uri document in
  match change_snapshot sync.workspace identifier document value with
  | changed when defer ->
      defer_check sync uri changed;
      []
  | changed ->
      (* Its own earlier deferred changes count; other documents waiting
         for a check publish first, in the order they changed. *)
      let changed = take_deferred sync uri || changed in
      let earlier = check_deferred sync files in
      earlier @ (changed_diagnostics sync files document ~changed [@nontail])
  | exception error ->
      if Option.is_some (Workspace.find sync.workspace ~uri) then raise error;
      let diagnostics = closed_diagnostics sync files uri in
      raise (Rejected_update { uri; error; diagnostics })

let did_close sync (files @ local) document =
  let uri = Workspace.uri document in
  Workspace.close sync.workspace document;
  closed_diagnostics sync files uri

(* Local file URIs for the locations that navigation reports. *)
let file_path = Imports.file_path
let file_uri = Imports.file_uri

let uri_for_path sync path =
  match Files.find_opt path sync.open_files with
  | Some entry -> Some (Workspace.uri entry.document)
  | None -> file_uri path

(* Check a syntax of the document with the imports that its own check reads. A
   document that is no local file has none. *)
let with_document_imports sync (files @ local) document syntax check =
  match (files, Imports.file_path (Workspace.uri document)) with
  | Some files, Some path ->
      let source_bytes = Source.length (Lex.source (Parse.tokens syntax)) in
      fst
        (Imports.with_loader ~files ~overlay:(overlay sync) ~path ~source_bytes
           syntax (fun ~library ~load ~speculate:_ syntax ->
             check ~library ~path ~load syntax))
  | _ ->
      check ~library:Check.No_library ~path:"<source>"
        ~load:(fun _ -> Check.Missing)
        syntax

(* An editor check of a syntax of the document, with the same imports as
   its check. It leaves goals open and is never reported as a check. *)
let interaction_check ?probe sync (files @ local) document syntax =
  let max_steps = Workspace.max_steps sync.workspace in
  with_document_imports sync files document syntax
    (fun ~library ~path ~load syntax ->
      Goals.collect ?probe syntax ~check:(fun interact navigate ->
          Check.from_syntax ~library ~max_steps ~interact ~navigate ~path ~load
            syntax))

let current_check sync document =
  match Imports.file_path (Workspace.uri document) with
  | Some path -> (
      match Files.find_opt path sync.open_files with
      | Some entry -> entry.checked
      | None -> None)
  | None -> None

let goals sync (files @ local) document =
  let uri = Workspace.uri document in
  let source = Workspace.source document in
  let check = current_check sync document in
  match Hashtbl.find_opt sync.goal_entries uri with
  | Some entry when entry.goal_source == source && entry.goal_check == check ->
      entry.goals
  | _ ->
      let goals =
        match Workspace.syntax document with
        | Error failure ->
            {
              Goals.goals = [];
              failure = Some failure;
              probe = None;
              explorer = None;
            }
        | Ok syntax -> interaction_check sync files document syntax
      in
      let previous =
        (* Only the current goals keep their check for exploring. *)
        Option.map
          (fun entry -> Goals.without_explorer entry.goals)
          (Hashtbl.find_opt sync.goal_entries uri)
      in
      Hashtbl.replace sync.goal_entries uri
        { goal_source = source; goal_check = check; goals; previous };
      goals

let goals_of_source ?probe sync (files @ local) document source =
  let path = Workspace.uri document in
  match Result.bind (Check.scan ~path source) Check.parse with
  | Error failure -> Error failure
  | Ok syntax -> Ok (interaction_check ?probe sync files document syntax)

(* Proof search in an editor check: a goal it does not solve stays open, so
   every other goal is still searched. *)
let search sync (files @ local) document =
  match Workspace.syntax document with
  | Error failure -> Error failure
  | Ok syntax ->
      let max_steps = Workspace.max_steps sync.workspace in
      let interact =
        {
          Elab.goal = (fun _ _ _ -> ());
          probe_token = -1;
          waiting = (fun _ -> ());
          probe = (fun _ _ -> ());
        }
      in
      with_document_imports sync files document syntax
        (fun ~library ~path ~load syntax ->
          Prove.from_syntax ~library ~max_steps ~interact ~path ~load syntax)

let previous_goals sync document =
  Option.bind
    (Hashtbl.find_opt sync.goal_entries (Workspace.uri document))
    (fun entry -> entry.previous)
