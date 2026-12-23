(* The state and requests of the ag2o/ extension in one language server
   session. See interaction_protocol.md. *)

type t = {
  (* Whether the client declared the extension, which asks for its
     notifications. *)
  mutable client : bool;
  (* Whether the client applies [workspace/applyEdit] requests, and the
     commands waiting for its answer, by the request's id. *)
  mutable apply_edit : bool;
  mutable pending_edits : (string * Json.t) list;
  mutable next_edit : int;
  (* By open document, the diagnostics last published for it. *)
  published : (string, Json.t list) Hashtbl.t;
  (* Checked hole fills by document snapshot and goal. *)
  synthesis : Synthesize.t;
  (* Which inlay hints the client asked for. *)
  mutable hint_options : Hints.options;
  (* Short numbers of documents for explore handles, both ways; at most
     4096 documents are numbered. *)
  numbers : (string, int) Hashtbl.t;
  numbered : (int, string) Hashtbl.t;
  (* The opt-in language-model suggester's configuration. *)
  assist : Assist.t;
}

let create () =
  {
    client = false;
    apply_edit = false;
    pending_edits = [];
    next_edit = 0;
    published = Hashtbl.create 8;
    synthesis = Synthesize.create ();
    hint_options = Hints.default_options;
    numbers = Hashtbl.create 8;
    numbered = Hashtbl.create 8;
    assist = Assist.create ();
  }

let synthesis session = session.synthesis

(* The server capabilities of the standard requests in [handlers]. *)
let standard_capabilities () =
  [
    ("referencesProvider", Json.bool true);
    ("renameProvider", Wire.object_ [ ("prepareProvider", Json.bool true) ]);
    ("workspaceSymbolProvider", Json.bool true);
    ("inlayHintProvider", Json.bool true);
    ( "signatureHelpProvider",
      Wire.object_ [ ("triggerCharacters", Json.array [ Json.string " " ]) ] );
    ("codeLensProvider", Wire.object_ [ ("resolveProvider", Json.bool false) ]);
  ]

let command_names = Commands.names @ Synthesize.commands
let commands () = Json.array (List.map Json.string command_names)

let capabilities () =
  Wire.object_
    [
      ("version", Json.int 1);
      ("infoview", Json.bool true);
      ("abbreviations", Json.bool true);
      ("goalDiffs", Json.bool true);
      ("spans", Json.bool true);
      ("hoverInfo", Json.bool true);
      ("explore", Json.bool true);
      ("synthesis", Json.bool true);
      ("suggest", Json.bool true);
      ("commands", commands ());
    ]

let configure session capabilities =
  session.apply_edit <-
    Json.object_member
      (Wire.object_path capabilities [ "workspace" ])
      "applyEdit"
    = Some (Json.bool true);
  session.client <-
    Option.is_some
      (Json.object_member
         (Wire.object_path capabilities [ "experimental" ])
         "ag2o")

(* The open documents: those whose diagnostics were published. *)
let documents session workspace =
  Hashtbl.fold
    (fun uri _ documents ->
      match Workspace.find workspace ~uri with
      | Some document -> document :: documents
      | None -> documents)
    session.published []
  |> List.sort (fun left right ->
         String.compare (Workspace.uri left) (Workspace.uri right))

(* The byte ranges of the document's interaction points. *)
let holes document =
  match Workspace.tokens document with
  | Error _ -> []
  | Ok tokens ->
      List.filter_map
        (fun index ->
          if Lex.kind tokens index = Lex.Hole then
            let token = Lex.token tokens index in
            Some (token.#start, token.#length)
          else None)
        (List.init (Lex.count tokens) Fun.id)

(* Send the edit for the client to apply and answer the command once it
   replies, or return the edit unapplied to a client that cannot. *)
let edit session ~id ~reply command document ~start ~length text =
  let edit = Interaction.document_edit document ~start ~length text in
  if session.apply_edit then (
    let edit_id = "ag2o-edit-" ^ string_of_int session.next_edit in
    session.next_edit <- session.next_edit + 1;
    (* Keep the latest few waiting commands. *)
    session.pending_edits <-
      List.filteri
        (fun index _ -> index < 16)
        ((edit_id, id) :: session.pending_edits);
    [
      Json_rpc.call ~id:(Json.string edit_id) ~method_:"workspace/applyEdit"
        (Wire.object_ [ ("label", Json.string command); ("edit", edit) ]);
    ])
  else reply (Wire.object_ [ ("applied", Json.bool false); ("edit", edit) ])

(* Where the names printed for a document are declared, each site located
   once per request. *)
let locator sync workspace document =
  let located = Hashtbl.create 16 in
  fun (site : Navigation.site) ->
    let key = (site.path, site.site_start, site.site_length) in
    match Hashtbl.find_opt located key with
    | Some location -> location
    | None ->
        let location =
          Navigate.location ~file_uri:(Sync.uri_for_path sync) workspace
            document site
        in
        Hashtbl.replace located key location;
        location

let configure_hints session settings =
  session.hint_options <- Hints.parse_options settings

let configure_options session options =
  Assist.configure session.assist options;
  session.hint_options <- Hints.parse_options options

(* The prefix of the explore handles of a document's current version. *)
let handles session document =
  let uri = Workspace.uri document in
  let number =
    match Hashtbl.find_opt session.numbers uri with
    | Some number -> number
    | None ->
        let number = Hashtbl.length session.numbers in
        if number < 4096 then (
          Hashtbl.replace session.numbers uri number;
          Hashtbl.replace session.numbered number uri);
        number
  in
  string_of_int number ^ ":" ^ string_of_int (Workspace.version document)

let published session document =
  Option.value ~default:[]
    (Hashtbl.find_opt session.published (Workspace.uri document))

(* {1 Requests} *)

(* A request with what the session and the host lend for its answer. *)
type request = {
  session : t @@ global;
  sync : Sync.t @@ global;
  workspace : Workspace.t @@ global;
  files : Sync.files option;
  provider : Suggest.provider option;
  params : (string * Json.t) list @@ global;
}

let document (request @ local) =
  snd (Wire.document request.workspace request.params)

let locate (request @ local) document =
  locator request.sync request.workspace document

let navigation (request @ local) document =
  Sync.navigation request.sync request.files document

let references (request @ local) =
  References.references
    ~documents:(documents request.session request.workspace)
    request.sync request.files (document request) request.params

let prepare_rename (request @ local) =
  References.prepare_rename request.sync request.files (document request)
    request.params

let rename (request @ local) =
  References.rename
    ~documents:(documents request.session request.workspace)
    request.sync request.files (document request) request.params

let workspace_symbols (request @ local) =
  References.workspace_symbols
    (documents request.session request.workspace)
    request.params

let signature_help (request @ local) =
  let document = document request in
  Signatures.signature_help
    (navigation request document)
    document request.params

let inlay_hints (request @ local) =
  let document = document request in
  Hints.inlay_hints ~options:request.session.hint_options
    (navigation request document)
    document request.params

let code_lenses (request @ local) =
  let document = document request in
  Hints.code_lenses document
    ~published:(published request.session document)
    ~goals:(holes document)

let goals (request @ local) =
  let document = document request in
  Interaction.goals ~location:(locate request document)
    ~handles:(handles request.session document)
    ?previous:(Sync.previous_goals request.sync document)
    (Sync.goals request.sync request.files document)
    document

let infoview (request @ local) =
  let document = document request in
  Interaction.infoview ~location:(locate request document)
    ~handles:(handles request.session document)
    ~result:(Sync.goals request.sync request.files document)
    ~navigation:(fun () -> navigation request document)
    ~published:(published request.session document)
    document request.params [@nontail]

let hover_info (request @ local) =
  let document = document request in
  Navigate.hover_info ~location:(locate request document)
    (navigation request document)
    document request.params

let suggest (request @ local) =
  Assist.suggest request.session.assist ~provider:request.provider request.sync
    request.files (document request) request.params

let explain (request @ local) =
  let document = document request in
  Assist.explain request.session.assist ~provider:request.provider request.sync
    request.files
    ~published:(published request.session document)
    document request.params

let fills (request @ local) =
  Synthesize.fills request.session.synthesis request.sync request.files
    (document request) request.params

(* The goals a handle's document number and version name. *)
let explored (request @ local) number version =
  let { session; workspace; _ } = request in
  let uri = Hashtbl.find_opt session.numbered number in
  match Option.bind uri (fun uri -> Workspace.find workspace ~uri) with
  | None -> raise Workspace.Closed_document
  | Some document ->
      if Workspace.version document <> version then
        raise Workspace.Stale_version;
      (Sync.goals request.sync request.files document, locate request document)

let explore (request @ local) =
  Interaction.explore
    ~resolve:(fun number version -> explored request number version)
    request.params [@nontail]

let handlers : (string * (request @ local -> Json.t)) list =
  [
    ("textDocument/references", references);
    ("textDocument/prepareRename", prepare_rename);
    ("textDocument/rename", rename);
    ("workspace/symbol", workspace_symbols);
    ("textDocument/signatureHelp", signature_help);
    ("textDocument/inlayHint", inlay_hints);
    ("textDocument/codeLens", code_lenses);
    ("ag2o/goals", goals);
    ("ag2o/infoview", infoview);
    ("ag2o/hoverInfo", hover_info);
    ("ag2o/explore", explore);
    (Synthesize.fills_method, fills);
    (Assist.suggest_method, suggest);
    (Assist.explain_method, explain);
  ]

let abbreviations_method = "ag2o/abbreviations"
let execute_method = "workspace/executeCommand"

let serves name =
  name = abbreviations_method
  || name = execute_method
  || List.mem_assoc name handlers

(* Run a command, whose answer waits for the client when it is an edit. *)
let execute (request @ local) ~id ~reply =
  let { session; sync; workspace; files; params; _ } = request in
  let command = Wire.text (Wire.required params "command") in
  if not (List.mem command command_names) then
    Wire.invalid ("unknown command: " ^ Wire.bounded_text command);
  let arguments = Json.object_member params "arguments" in
  let document, outcome =
    if List.mem command Synthesize.commands then
      Synthesize.execute session.synthesis sync files workspace command
        arguments
    else Commands.execute sync files workspace command arguments
  in
  match outcome with
  | Commands.Display shown ->
      let location = locator sync workspace document in
      reply (Wire.object_ [ ("result", Interaction.display ~location shown) ])
  | Commands.Edit { start; length; text } ->
      edit session ~id ~reply command document ~start ~length text

let serve ?(provider @ local) session sync (files @ local) workspace ~method_
    ~id message =
  let reply value = [ Json_rpc.response ~id value ] in
  if method_ = abbreviations_method then reply (Input.json ())
  else
    let request =
      stack_
        {
          session;
          sync;
          workspace;
          files;
          provider;
          params = Wire.params message;
        }
    in
    match List.assoc_opt method_ handlers with
    | Some answer -> reply (answer request)
    | None -> execute request ~id ~reply [@nontail]

(* The client's answer to [workspace/applyEdit] completes the command that
   asked for it. *)
let response session value =
  match (Json.member value "method", Json.member value "id") with
  | None, Some (Json.String id) when List.mem_assoc id session.pending_edits ->
      let command = List.assoc id session.pending_edits in
      session.pending_edits <- List.remove_assoc id session.pending_edits;
      let applied =
        match Json.member value "result" with
        | Some result -> Json.member result "applied" = Some (Json.bool true)
        | None -> false
      in
      Some
        [
          Json_rpc.response ~id:command
            (Wire.object_ [ ("applied", Json.bool applied) ]);
        ]
  | _ -> None

(* Remember what each document's diagnostics are, for the infoview, and
   follow each versioned publication with [ag2o/didCheck] for a client of
   the extension. *)
let after_publish session workspace messages =
  List.iter
    (fun message ->
      match Interaction.published message with
      | Some (uri, Some _, diagnostics) ->
          Hashtbl.replace session.published uri diagnostics
      | Some (uri, None, _) -> Hashtbl.remove session.published uri
      | None -> ())
    messages;
  if session.client then Interaction.did_check workspace messages else messages
