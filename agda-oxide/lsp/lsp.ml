module Highlight = Navigate.Highlight

type phase = Created | Running | Shutdown | Exited of int
type watch_registration = Inactive | On_initialized | Awaiting_response

type t = {
  workspace : Workspace.t;
  sync : Sync.t;
  mutable phase : phase;
  mutable proof_actions : bool;
  mutable folding_limit : int;
  mutable hover_format : Navigate.hover_format;
  mutable watch_registration : watch_registration;
  (* By open document, the classes of its last semantic tokens, carried into
     the next revision where its check stops early. Closing forgets them. *)
  highlighted : (string, Source.t * Navigation.highlight list) Hashtbl.t;
  (* Whether the client declared the [ag2o/] extension, which asks for its
     notifications. *)
  mutable interaction_client : bool;
  (* By open document, the diagnostics last published for it. *)
  published : (string, Json.t list) Hashtbl.t;
  (* Whether the client applies [workspace/applyEdit] requests, and the
     commands waiting for its answer, by the request's id. *)
  mutable apply_edit : bool;
  mutable pending_edits : (string * Json.t) list;
  mutable next_edit : int;
}

type files = Sync.files = {
  includes : string list @@ global;
  read : string -> limit:int -> (Source.t option, Check.import_error) result
  @@ global;
}

type step = { messages : Json.t list; exit_code : int option }

let create ?workspace () =
  let workspace =
    match workspace with Some value -> value | None -> Workspace.create ()
  in
  {
    workspace;
    sync = Sync.create workspace;
    phase = Created;
    proof_actions = false;
    folding_limit = Outline.max_folding_ranges;
    hover_format = Navigate.Markdown;
    watch_registration = Inactive;
    highlighted = Hashtbl.create 8;
    interaction_client = false;
    published = Hashtbl.create 8;
    apply_edit = false;
    pending_edits = [];
    next_edit = 0;
  }

let supports_proof_actions capabilities =
  let workspace =
    Wire.object_path capabilities [ "workspace"; "workspaceEdit" ]
  in
  let versioned =
    match Json.object_member workspace "documentChanges" with
    | None | Some (Json.Bool false) -> false
    | Some (Json.Bool true) -> true
    | _ -> Wire.invalid "expected documentChanges boolean"
  in
  let actions =
    Wire.object_path capabilities [ "textDocument"; "codeAction" ]
  in
  let literals =
    match Json.object_member actions "codeActionLiteralSupport" with
    | None -> false
    | Some value ->
        ignore (Wire.require_object value);
        true
  in
  versioned && literals

let virtual_document_method = "agx/virtualDocument"
let abbreviations_method = "ag2o/abbreviations"
let goals_method = "ag2o/goals"
let infoview_method = "ag2o/infoview"

(* The [ag2o/] extension of interaction_protocol.md: its version and the features served. *)
let interaction_capabilities () =
  Wire.object_
    [
      ("version", Json.int 1);
      ("infoview", Json.bool true);
      ("abbreviations", Json.bool true);
      ("commands", Json.array (List.map Json.string Commands.names));
    ]

let hover_format capabilities =
  let hover = Wire.object_path capabilities [ "textDocument"; "hover" ] in
  match Json.object_member hover "contentFormat" with
  | None -> Navigate.Markdown
  | Some (Json.Array formats) ->
      let choose selected value =
        match (selected, Wire.text value) with
        | None, "markdown" -> Some Navigate.Markdown
        | None, "plaintext" -> Some Navigate.Plaintext
        | _ -> selected
      in
      Option.value ~default:Navigate.Markdown
        (List.fold_left choose None formats)
  | Some _ -> Wire.invalid "expected a hover contentFormat array"

let folding_limit capabilities =
  let folding =
    Wire.object_path capabilities [ "textDocument"; "foldingRange" ]
  in
  match Json.object_member folding "rangeLimit" with
  | None -> Outline.max_folding_ranges
  | Some value ->
      let limit = Wire.integer value in
      if limit < 0 then
        Wire.invalid "expected a nonnegative folding range limit";
      min limit Outline.max_folding_ranges

(* Advertise only implemented features. Synchronization accepts incremental
   changes (kind 2) in UTF-16 positions. *)
let server_capabilities ~proof_actions =
  Wire.object_
    ([
       ("positionEncoding", Json.string "utf-16");
       ( "textDocumentSync",
         Wire.object_ [ ("openClose", Json.bool true); ("change", Json.int 2) ]
       );
       ("documentFormattingProvider", Json.bool true);
       ("documentRangeFormattingProvider", Json.bool true);
       ("documentSymbolProvider", Json.bool true);
       ("foldingRangeProvider", Json.bool true);
       ("selectionRangeProvider", Json.bool true);
       ("hoverProvider", Json.bool true);
       ( "semanticTokensProvider",
         Wire.object_
           [
             ("legend", Highlight.legend);
             ("full", Json.bool true);
             ("range", Json.bool true);
           ] );
       ("definitionProvider", Json.bool true);
       ( "documentLinkProvider",
         Wire.object_ [ ("resolveProvider", Json.bool false) ] );
       ("documentHighlightProvider", Json.bool true);
       ( "executeCommandProvider",
         Wire.object_
           [ ("commands", Json.array (List.map Json.string Commands.names)) ] );
       (* Embedded builtin modules are read-only documents under their own
          URI scheme, read through [agx/virtualDocument]. *)
       ( "experimental",
         Wire.object_
           [
             ( "virtualDocuments",
               Wire.object_
                 [
                   ("scheme", Json.string Navigation.builtin_scheme);
                   ("method", Json.string virtual_document_method);
                 ] );
             ("ag2o", interaction_capabilities ());
           ] );
     ]
    @ if proof_actions then [ ("codeActionProvider", Json.bool true) ] else [])

let server_info =
  Wire.object_
    [ ("name", Json.string "agx"); ("version", Json.string "development") ]

let initialize session ~watch_files request =
  let value = Wire.params request in
  let capabilities = Wire.require_object (Wire.required value "capabilities") in
  session.folding_limit <- folding_limit capabilities;
  session.hover_format <- hover_format capabilities;
  session.proof_actions <- supports_proof_actions capabilities;
  session.apply_edit <-
    Json.object_member
      (Wire.object_path capabilities [ "workspace" ])
      "applyEdit"
    = Some (Json.bool true);
  session.interaction_client <-
    Option.is_some
      (Json.object_member
         (Wire.object_path capabilities [ "experimental" ])
         "ag2o");
  let watched_files =
    Wire.object_path capabilities [ "workspace"; "didChangeWatchedFiles" ]
  in
  if
    watch_files
    && Json.object_member watched_files "dynamicRegistration"
       = Some (Json.bool true)
  then session.watch_registration <- On_initialized;
  session.phase <- Running;
  Wire.object_
    [
      ("capabilities", server_capabilities ~proof_actions:session.proof_actions);
      ("serverInfo", server_info);
    ]

let watch_method = "workspace/didChangeWatchedFiles"
let watch_id = Json.string "agx-watch-imports"

let register_watcher session =
  match session.watch_registration with
  | Inactive | Awaiting_response -> []
  | On_initialized ->
      session.watch_registration <- Awaiting_response;
      let watchers =
        List.map
          (fun suffix ->
            Wire.object_ [ ("globPattern", Json.string ("**/*" ^ suffix)) ])
          Lex.source_suffixes
      in
      let registration =
        Wire.object_
          [
            ("id", watch_id);
            ("method", Json.string watch_method);
            ( "registerOptions",
              Wire.object_ [ ("watchers", Json.array watchers) ] );
          ]
      in
      [
        Json_rpc.call ~id:watch_id ~method_:"client/registerCapability"
          (Wire.object_ [ ("registrations", Json.array [ registration ]) ]);
      ]

(* The client's answer to [workspace/applyEdit] completes the command that
   asked for it. *)
let edit_response session value =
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

let watch_response session value =
  if
    session.watch_registration = Awaiting_response
    && Json.member value "jsonrpc" = Some (Json.string "2.0")
    && Json.member value "method" = None
    && Json.member value "id" = Some watch_id
  then
    match (Json.member value "result", Json.member value "error") with
    | Some Json.Null, None | None, Some (Json.Object _) ->
        session.watch_registration <- Inactive;
        true
    | _ -> false
  else false

let open_document session value = snd (Wire.document session.workspace value)

type method_kind =
  | Initialize
  | Initialized
  | Exit
  | Ignore
  | Open
  | Change
  | Close
  | Watched_files
  | Shutdown_request
  | Format
  | Range_format
  | Symbols
  | Folding_ranges
  | Selection_ranges
  | Actions
  | Hover
  | Definition
  | Document_links
  | Document_highlight
  | Virtual_document
  | Abbreviations
  | Goals
  | Infoview
  | Execute_command
  | Semantic_tokens
  | Semantic_tokens_range
  | Unknown

let method_kind = function
  | "initialize" -> Initialize
  | "exit" -> Exit
  | "initialized" -> Initialized
  | "$/cancelRequest" | "$/setTrace" -> Ignore
  | "textDocument/didOpen" -> Open
  | "textDocument/didChange" -> Change
  | "textDocument/didClose" -> Close
  | "workspace/didChangeWatchedFiles" -> Watched_files
  | "shutdown" -> Shutdown_request
  | "textDocument/formatting" -> Format
  | "textDocument/rangeFormatting" -> Range_format
  | "textDocument/documentSymbol" -> Symbols
  | "textDocument/foldingRange" -> Folding_ranges
  | "textDocument/selectionRange" -> Selection_ranges
  | "textDocument/codeAction" -> Actions
  | "textDocument/hover" -> Hover
  | "textDocument/definition" -> Definition
  | "textDocument/documentLink" -> Document_links
  | "textDocument/documentHighlight" -> Document_highlight
  | "textDocument/semanticTokens/full" -> Semantic_tokens
  | "textDocument/semanticTokens/range" -> Semantic_tokens_range
  | name when String.equal name virtual_document_method -> Virtual_document
  | name when String.equal name abbreviations_method -> Abbreviations
  | name when String.equal name goals_method -> Goals
  | name when String.equal name infoview_method -> Infoview
  | "workspace/executeCommand" -> Execute_command
  | _ -> Unknown

let is_notification = function
  | Initialized | Exit | Ignore | Open | Change | Close | Watched_files -> true
  | Initialize | Shutdown_request | Format | Range_format | Symbols
  | Folding_ranges | Selection_ranges | Actions | Hover | Definition
  | Document_links | Document_highlight | Virtual_document | Abbreviations
  | Goals | Infoview | Execute_command | Semantic_tokens | Semantic_tokens_range
  | Unknown ->
      false

(* The response, or for a notification the log message, that reports a
   handler failure. Unexpected exceptions propagate. *)
let rec report session ~reject = function
  | Sync.Rejected_update { uri; error; diagnostics } ->
      Hashtbl.remove session.highlighted uri;
      report session ~reject error @ diagnostics
  | Wire.Request_error (code, message) -> reject code message
  | Json.Duplicate_member name ->
      reject (-32602) ("duplicate field: " ^ Wire.bounded_text name)
  | Workspace.Stale_version -> reject (-32602) "stale document version ignored"
  | Workspace.Already_open -> reject (-32602) "document is already open"
  | Workspace.Closed_document -> reject (-32602) "document is closed"
  | Workspace.Resource_exhausted _ | Index.Resource_exhausted
  | Json.Resource_exhausted ->
      reject (-32001)
        "request resource budget exhausted; reopen any rejected document update"
  | Invalid_argument message -> reject (-32602) (Wire.bounded_text message)
  | error -> raise error

let valid_request_id = function
  | None | Some (Json.String _) -> true
  | Some (Json.Number _ as value) -> (
      match Json.integer value with
      | Some value -> value >= -2147483648 && value <= 2147483647
      | None -> false)
  | Some _ -> false

(* Serve one message between initialization and shutdown. *)
let serve session (files @ local) (request : Json_rpc.request) method_ ~reply
    ~reject =
  let notification = request.id = None in
  if is_notification method_ && not notification then
    raise (Wire.Request_error (-32600, "method requires a notification"));
  match method_ with
  | Initialized -> register_watcher session
  | Ignore -> []
  | Open ->
      Sync.did_open session.sync files (Sync.parse_open (Wire.params request))
  | Change -> Sync.did_change session.sync files (Wire.params request)
  | Close ->
      let document = open_document session (Wire.params request) in
      Hashtbl.remove session.highlighted (Workspace.uri document);
      Sync.did_close session.sync files document
  | Watched_files ->
      Sync.did_change_watched_files session.sync files (Wire.params request)
  | Shutdown_request when not notification ->
      session.phase <- Shutdown;
      reply Json.null
  | (Format | Range_format) when not notification ->
      let value = Wire.params request in
      let document =
        Edits.formatting_document (open_document session value) value
      in
      reply
        (if method_ = Range_format then Edits.range_formatting document value
         else Edits.formatting document)
  | Symbols when not notification ->
      reply (Outline.symbols (open_document session (Wire.params request)))
  | Folding_ranges when not notification ->
      reply
        (Outline.folding_ranges ~limit:session.folding_limit
           (open_document session (Wire.params request)))
  | Selection_ranges when not notification ->
      let value = Wire.params request in
      reply
        (Outline.selection_ranges
           (open_document session value)
           (Wire.required value "positions"))
  | Actions when (not notification) && session.proof_actions ->
      let value = Wire.params request in
      let document = open_document session value in
      reply
        (Edits.proof_actions
           ~prove:(Sync.prove session.sync files)
           document
           (Edits.parse_code_actions value))
  | Document_links when not notification ->
      let document = open_document session (Wire.params request) in
      let resolutions = Sync.resolutions session.sync files document in
      let file_uri = Sync.uri_for_path session.sync in
      reply
        (Outline.document_links document ~target:(fun ~start ~length ->
             Navigate.import_target ~file_uri resolutions ~start ~length))
  | (Hover | Definition | Document_highlight) when not notification ->
      let value = Wire.params request in
      let document = open_document session value in
      let index = Sync.navigation session.sync files document in
      reply
        (if method_ = Hover then
           Navigate.hover ~format:session.hover_format index document value
         else if method_ = Definition then
           Navigate.definition
             ~file_uri:(Sync.uri_for_path session.sync)
             session.workspace index document value
         else Navigate.document_highlight index document value)
  | (Semantic_tokens | Semantic_tokens_range) when not notification -> (
      let value = Wire.params request in
      let document = open_document session value in
      let range =
        if method_ = Semantic_tokens then None
        else
          let selection = Edits.selected_range (Wire.required value "range") in
          Some
            (Edits.selection_offsets document selection
               ~error:"invalid UTF-16 semantic token position")
      in
      match range with
      | Some (start, stop) when start = stop -> reply Highlight.empty
      | _ ->
          let uri = Workspace.uri document in
          let tokens, classes =
            Highlight.tokens ?range
              ?previous:(Hashtbl.find_opt session.highlighted uri)
              document
              (Check.navigation_highlights
                 (Sync.resolutions session.sync files document))
          in
          Hashtbl.replace session.highlighted uri classes;
          reply tokens)
  | Virtual_document when not notification ->
      reply (Navigate.virtual_document (Wire.params request))
  | Abbreviations when not notification -> reply (Input.json ())
  | Goals when not notification ->
      let document = open_document session (Wire.params request) in
      reply
        (Interaction.goals (Sync.goals session.sync files document) document)
  | Execute_command when not notification -> (
      let value = Wire.params request in
      let command = Wire.text (Wire.required value "command") in
      if not (List.mem command Commands.names) then
        Wire.invalid ("unknown command: " ^ Wire.bounded_text command);
      let document, outcome =
        Commands.execute session.sync files session.workspace command
          (Json.object_member value "arguments")
      in
      match outcome with
      | Commands.Display text ->
          reply (Wire.object_ [ ("result", Interaction.display text) ])
      | Commands.Edit { start; length; text } -> (
          let edit = Interaction.document_edit document ~start ~length text in
          match request.id with
          | Some id when session.apply_edit ->
              let edit_id = "ag2o-edit-" ^ string_of_int session.next_edit in
              session.next_edit <- session.next_edit + 1;
              (* Keep the latest few waiting commands. *)
              session.pending_edits <-
                List.filteri
                  (fun index _ -> index < 16)
                  ((edit_id, id) :: session.pending_edits);
              [
                Json_rpc.call ~id:(Json.string edit_id)
                  ~method_:"workspace/applyEdit"
                  (Wire.object_
                     [ ("label", Json.string command); ("edit", edit) ]);
              ]
          | _ ->
              reply
                (Wire.object_ [ ("applied", Json.bool false); ("edit", edit) ]))
      )
  | Infoview when not notification ->
      let value = Wire.params request in
      let document = open_document session value in
      let uri = Workspace.uri document in
      reply
        (Interaction.infoview
           ~result:(Sync.goals session.sync files document)
           ~navigation:(fun () -> Sync.navigation session.sync files document)
           ~published:
             (Option.value ~default:[] (Hashtbl.find_opt session.published uri))
           document value)
  | Initialize -> reject (-32600) "server is already initialized"
  | _ ->
      if notification then [] else reject (-32601) "method is not implemented"

(* Remember what each document's diagnostics are, for the infoview, and
   follow each versioned publication with [ag2o/didCheck] for a client of the
   extension. *)
let after_publish session messages =
  List.iter
    (fun message ->
      match Interaction.published message with
      | Some (uri, Some _, diagnostics) ->
          Hashtbl.replace session.published uri diagnostics
      | Some (uri, None, _) -> Hashtbl.remove session.published uri
      | None -> ())
    messages;
  if session.interaction_client then
    Interaction.did_check session.workspace messages
  else messages

let dispatch session (files @ local) (request : Json_rpc.request) =
  let notification = request.id = None in
  let reply value =
    match request.id with
    | None -> []
    | Some id -> [ Json_rpc.response ~id value ]
  in
  let reject code message =
    match request.id with
    | None -> [ Wire.log message ]
    | Some id -> [ Json_rpc.error ~id ~code message ]
  in
  try
    if not (valid_request_id request.id) then
      raise (Wire.Request_error (-32600, "invalid LSP request ID"));
    let method_ = method_kind request.method_ in
    if method_ = Exit && notification then (
      let code = if session.phase = Shutdown then 0 else 1 in
      session.phase <- Exited code;
      [])
    else
      match session.phase with
      | Exited _ -> []
      | Created ->
          if method_ = Initialize && not notification then
            let watch_files =
              match files with Some _ -> true | None -> false
            in
            reply (initialize session ~watch_files request)
          else if notification then []
          else reject (-32002) "server is not initialized"
      | Shutdown ->
          if notification then [] else reject (-32600) "server is shut down"
      | Running -> serve session files request method_ ~reply ~reject
  with error -> report session ~reject error

let dispatch session (files @ local) request =
  after_publish session (dispatch session files request)

let step session messages =
  {
    messages;
    exit_code =
      (match session.phase with Exited code -> Some code | _ -> None);
  }

let handle ?(files @ local) session value =
  match session.phase with
  | Exited _ -> step session []
  | Created | Running | Shutdown ->
      let messages =
        try
          match edit_response session value with
          | Some messages -> messages
          | None ->
              if watch_response session value then []
              else dispatch session files (Json_rpc.request value)
        with Json_rpc.Invalid_request | Json.Duplicate_member _ ->
          [ Json_rpc.error ~id:Json.null ~code:(-32600) "invalid request" ]
      in
      step session messages

let receive ?(files @ local) session body =
  match session.phase with
  | Exited _ -> step session []
  | Created | Running | Shutdown -> (
      try handle ?files session (Json.parse body) with
      | Json.Error _ ->
          step session
            [ Json_rpc.error ~id:Json.null ~code:(-32700) "invalid JSON" ]
      | Json.Resource_exhausted ->
          step session
            [
              Json_rpc.error ~id:Json.null ~code:(-32001)
                "message resource budget exhausted";
            ])

let encode message =
  try Json.render message
  with Json.Resource_exhausted ->
    let fallback =
      match Json.member message "id" with
      | Some id ->
          Json_rpc.error ~id ~code:(-32001) "response resource budget exhausted"
      | None -> Wire.log "notification resource budget exhausted"
    in
    Json.render fallback

let run ?(files @ local) session ~(next @ local) ~(send @ local) =
  let rec send_messages = function
    | [] -> ()
    | [ message ] -> send (encode message)
    | message :: rest ->
        send (encode message);
        send_messages rest
  in
  let rec loop () =
    match next () with
    | None -> 1
    | Some body -> (
        let result = receive ?files session body in
        send_messages result.messages;
        match result.exit_code with Some code -> code | None -> loop ())
  in
  match session.phase with
  | Exited code -> code
  | Created | Running | Shutdown -> loop () [@nontail]
