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
let abbreviations_method = "ag2o/abbreviations"
let goals_method = "ag2o/goals"
let infoview_method = "ag2o/infoview"
let hover_info_method = "ag2o/hoverInfo"
let explore_method = "ag2o/explore"
let execute_method = "workspace/executeCommand"

(* Standard requests answered from the same checks, with their server
   capabilities. *)
let standard =
  [
    ("textDocument/references", "referencesProvider", Json.bool true);
    ( "textDocument/rename",
      "renameProvider",
      Wire.object_ [ ("prepareProvider", Json.bool true) ] );
    ("workspace/symbol", "workspaceSymbolProvider", Json.bool true);
    ("textDocument/inlayHint", "inlayHintProvider", Json.bool true);
    ( "textDocument/signatureHelp",
      "signatureHelpProvider",
      Wire.object_ [ ("triggerCharacters", Json.array [ Json.string " " ]) ] );
    ( "textDocument/codeLens",
      "codeLensProvider",
      Wire.object_ [ ("resolveProvider", Json.bool false) ] );
  ]

let standard_capabilities () =
  List.map (fun (_, name, value) -> (name, value)) standard

let methods =
  [
    abbreviations_method;
    goals_method;
    infoview_method;
    hover_info_method;
    explore_method;
    execute_method;
    Synthesize.fills_method;
    Assist.suggest_method;
    Assist.explain_method;
    "textDocument/prepareRename";
  ]
  @ List.map (fun (method_, _, _) -> method_) standard

let serves name = List.mem name methods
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

let open_document workspace value = snd (Wire.document workspace value)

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

(* References, rename, workspace symbols, inlay hints and code lenses. *)
let serve_standard session sync (files @ local) workspace ~method_ params =
  let document () = open_document workspace params in
  let documents () = documents session workspace in
  if method_ = "textDocument/references" then
    References.references ~documents:(documents ()) sync files (document ())
      params
  else if method_ = "textDocument/prepareRename" then
    References.prepare_rename sync files (document ()) params
  else if method_ = "textDocument/rename" then
    References.rename ~documents:(documents ()) sync files (document ()) params
  else if method_ = "workspace/symbol" then
    References.workspace_symbols (documents ()) params
  else if method_ = "textDocument/signatureHelp" then
    let document = document () in
    Signatures.signature_help
      (Sync.navigation sync files document)
      document params
  else if method_ = "textDocument/inlayHint" then
    let document = document () in
    Hints.inlay_hints ~options:session.hint_options
      (Sync.navigation sync files document)
      document params
  else
    let document = document () in
    Hints.code_lenses document
      ~published:
        (Option.value ~default:[]
           (Hashtbl.find_opt session.published (Workspace.uri document)))
      ~goals:(holes document)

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

let serve ?(provider @ local) session sync (files @ local) workspace ~method_
    ~id request =
  let reply value = [ Json_rpc.response ~id value ] in
  if method_ = abbreviations_method then reply (Input.json ())
  else
    let params = Wire.params request in
    if
      method_ = "textDocument/prepareRename"
      || List.exists (fun (name, _, _) -> name = method_) standard
    then reply (serve_standard session sync files workspace ~method_ params)
    else if method_ = goals_method then
      let document = open_document workspace params in
      reply
        (Interaction.goals
           ~location:(locator sync workspace document)
           ~handles:(handles session document)
           ?previous:(Sync.previous_goals sync document)
           (Sync.goals sync files document)
           document)
    else if method_ = infoview_method then
      let document = open_document workspace params in
      reply
        (Interaction.infoview
           ~location:(locator sync workspace document)
           ~handles:(handles session document)
           ~result:(Sync.goals sync files document)
           ~navigation:(fun () -> Sync.navigation sync files document)
           ~published:
             (Option.value ~default:[]
                (Hashtbl.find_opt session.published (Workspace.uri document)))
           document params)
    else if method_ = Assist.suggest_method then
      reply
        (Assist.suggest session.assist ~provider sync files
           (open_document workspace params)
           params)
    else if method_ = Assist.explain_method then
      let document = open_document workspace params in
      reply
        (Assist.explain session.assist ~provider sync files
           ~published:
             (Option.value ~default:[]
                (Hashtbl.find_opt session.published (Workspace.uri document)))
           document params)
    else if method_ = explore_method then
      reply
        (Interaction.explore
           ~resolve:(fun number version ->
             let document =
               match
                 Option.bind (Hashtbl.find_opt session.numbered number)
                   (fun uri -> Workspace.find workspace ~uri)
               with
               | Some document -> document
               | None -> raise Workspace.Closed_document
             in
             if Workspace.version document <> version then
               raise Workspace.Stale_version;
             (Sync.goals sync files document, locator sync workspace document))
           params)
    else if method_ = hover_info_method then
      let document = open_document workspace params in
      reply
        (Navigate.hover_info
           ~location:(locator sync workspace document)
           (Sync.navigation sync files document)
           document params)
    else if method_ = Synthesize.fills_method then
      reply
        (Synthesize.fills session.synthesis sync files
           (open_document workspace params)
           params)
    else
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
          reply
            (Wire.object_
               [
                 ( "result",
                   Interaction.display
                     ~location:(locator sync workspace document)
                     shown );
               ])
      | Commands.Edit { start; length; text } ->
          edit session ~id ~reply command document ~start ~length text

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
