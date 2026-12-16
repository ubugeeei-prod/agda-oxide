(* Share one language server session between the editor and the infoview
   pages, and follow the editor's cursor for them. *)

type client = int

type input =
  | Editor of string
  | Page of client * string
  | Opened of client
  | Closed of client

type output =
  | To_editor of string
  | To_page of client * string
  | Listen
  | Exit of int

let open_command = "ag2o.openInfoview"
let max_pending = 1024

(* Ids the bridge gives its own requests and the pages' requests. An
   editor never sees the page ids, and the session never sees the bridge's. *)
let own_prefix = "ag2o-infoview:"

type t = {
  session : Lsp.t;
  cursor : Cursor.tracker;
  open_on_start : bool;
  mutable pages : client list;
  pending : (string, client * Json.t) Hashtbl.t;
  mutable next_id : int;
  mutable initialize_id : Json.t option;
  mutable capabilities : Json.t option;
  mutable show_document : bool;
  mutable listen_requested : bool;
  mutable url : string option;
  mutable waiting : Json.t list;
}

let create ?(open_on_start = false) session =
  {
    session;
    cursor = Cursor.create ();
    open_on_start;
    pages = [];
    pending = Hashtbl.create 16;
    next_id = 0;
    initialize_id = None;
    capabilities = None;
    show_document = false;
    listen_requested = false;
    url = None;
    waiting = [];
  }

let fresh_id t =
  t.next_id <- t.next_id + 1;
  own_prefix ^ string_of_int t.next_id

let text = function Some (Json.String text) -> Some text | _ -> None
let member value name = Option.bind value (fun value -> Json.member value name)

(* Replace or add one member of an object; other values are left alone. *)
let with_member value name replacement =
  match value with
  | Json.Object fields ->
      let fields =
        if List.mem_assoc name fields then
          List.map
            (fun (key, field) ->
              if key = name then (key, replacement) else (key, field))
            fields
        else fields @ [ (name, replacement) ]
      in
      Json.object_ fields
  | other -> other

let rec update value path change =
  match path with
  | [] -> change value
  | name :: rest -> (
      match value with
      | Json.Object _ ->
          let inner =
            Option.value (Json.member value name) ~default:(Json.object_ [])
          in
          with_member value name (update inner rest change)
      | other -> other)

let append_string value name =
  match value with
  | Json.Array items when not (List.mem (Json.string name) items) ->
      Json.array (items @ [ Json.string name ])
  | other -> other

let to_pages t message =
  let body = Lsp.encode message in
  List.rev_map (fun page -> To_page (page, body)) t.pages

(* {1 The editor's initialization} *)

(* Advertise the bridge's command and capability, and remember the
   session's interaction capabilities for the pages. *)
let initialized_result t result =
  let result =
    update result [ "capabilities"; "executeCommandProvider"; "commands" ]
      (fun commands -> append_string commands open_command)
  in
  let result =
    update result [ "capabilities"; "experimental"; "ag2o" ] (fun ag2o ->
        match ag2o with
        | Json.Object _ ->
            update
              (with_member ag2o "infoviewServer" (Json.bool true))
              [ "commands" ]
              (fun commands -> append_string commands open_command)
        | other -> other)
  in
  t.capabilities <-
    member (member (member (Some result) "capabilities") "experimental") "ag2o";
  result

let note_client_capabilities t params =
  let window = member (member params "capabilities") "window" in
  t.show_document <-
    member (member window "showDocument") "support" = Some (Json.bool true)

(* {1 Routing the session's messages} *)

let route t (step : Lsp.step) =
  let messages =
    List.concat_map
      (fun message ->
        let id = Json.member message "id" in
        let is_response = Json.member message "method" = None in
        match (id, is_response) with
        | Some (Json.String key), true when Hashtbl.mem t.pending key ->
            let page, original = Hashtbl.find t.pending key in
            Hashtbl.remove t.pending key;
            if List.mem page t.pages then
              [ To_page (page, Lsp.encode (with_member message "id" original)) ]
            else []
        | Some id, true when Some id = t.initialize_id -> (
            t.initialize_id <- None;
            match Json.member message "result" with
            | Some result ->
                let message =
                  with_member message "result" (initialized_result t result)
                in
                To_editor (Lsp.encode message)
                :: to_pages t
                     (Json_rpc.notification ~method_:"infoview/capabilities"
                        (Json.object_
                           [
                             ( "capabilities",
                               Option.value t.capabilities ~default:Json.null );
                           ]))
            | None -> [ To_editor (Lsp.encode message) ])
        | _ -> (
            let out = [ To_editor (Lsp.encode message) ] in
            match text (Json.member message "method") with
            | Some ("textDocument/publishDiagnostics" | "ag2o/didCheck") ->
                out @ to_pages t message
            | _ -> out))
      step.messages
  in
  match step.exit_code with
  | Some code -> messages @ [ Exit code ]
  | None -> messages

(* {1 Opening the page} *)

let show_url t url =
  if t.show_document then
    [
      To_editor
        (Lsp.encode
           (Json_rpc.call
              ~id:(Json.string (fresh_id t))
              ~method_:"window/showDocument"
              (Json.object_
                 [ ("uri", Json.string url); ("external", Json.bool true) ])));
    ]
  else
    [
      To_editor
        (Lsp.encode
           (Json_rpc.notification ~method_:"window/showMessage"
              (Json.object_
                 [
                   ("type", Json.int 3);
                   ("message", Json.string ("Ag2O infoview: " ^ url));
                 ])));
    ]

let answer_open id url =
  To_editor
    (Lsp.encode
       (Json_rpc.response ~id (Json.object_ [ ("url", Json.string url) ])))

let request_open t id =
  match t.url with
  | Some url -> show_url t url @ [ answer_open id url ]
  | None ->
      t.waiting <- id :: t.waiting;
      if t.listen_requested then []
      else (
        t.listen_requested <- true;
        [ Listen ])

let listening t ~url =
  t.url <- Some url;
  let waiting = List.rev t.waiting in
  t.waiting <- [];
  show_url t url @ List.map (fun id -> answer_open id url) waiting

(* {1 Inputs} *)

let command_name params =
  match member params "command" with
  | Some (Json.String name) -> Some name
  | _ -> None

let from_editor ?(files @ local) ?(provider @ local) ?defer t body =
  match Json.parse body with
  | exception (Json.Error _ | Json.Resource_exhausted) ->
      route t (Lsp.receive ?files ?provider t.session body)
  | message -> (
      let moved =
        if Cursor.observe t.cursor message then
          match Cursor.current t.cursor with
          | Some cursor ->
              to_pages t
                (Json_rpc.notification ~method_:"infoview/cursor"
                   (Cursor.to_json cursor))
          | None -> []
        else []
      in
      let method_ = text (Json.member message "method") in
      let params = Json.member message "params" in
      let id = Json.member message "id" in
      match (method_, id) with
      | None, Some (Json.String key)
        when String.starts_with ~prefix:own_prefix key ->
          moved
      | Some "ag2o/cursor", None -> moved
      | Some "workspace/executeCommand", Some id
        when command_name params = Some open_command ->
          moved @ request_open t id
      | Some "initialize", Some id ->
          t.initialize_id <- Some id;
          note_client_capabilities t params;
          route t (Lsp.handle ?files ?provider t.session message)
      | Some "initialized", None ->
          let out = route t (Lsp.handle ?files ?provider t.session message) in
          if t.open_on_start && not t.listen_requested then (
            t.listen_requested <- true;
            out @ [ Listen ])
          else out
      | _ ->
          route t (Lsp.handle ?files ?provider ?defer t.session message) @ moved
      )

(* The requests a page may make: the extension's queries, navigation, and
   the session's commands. Pages never edit documents or end the session. *)
let page_may t method_ params =
  match method_ with
  | "ag2o/cursor" -> false
  | "textDocument/hover" | "textDocument/definition" -> true
  | "workspace/executeCommand" -> (
      match (command_name params, member t.capabilities "commands") with
      | Some name, Some (Json.Array commands) ->
          name <> open_command && List.mem (Json.string name) commands
      | _ -> false)
  | name -> String.starts_with ~prefix:"ag2o/" name

let connection t =
  Json.object_
    [
      ("capabilities", Option.value t.capabilities ~default:Json.null);
      ( "cursor",
        match Cursor.current t.cursor with
        | Some cursor -> Cursor.to_json cursor
        | None -> Json.null );
      ( "host",
        Json.object_
          [
            ("name", Json.string "ag2o"); ("reveal", Json.bool t.show_document);
          ] );
    ]

let reveal t params =
  if not t.show_document then []
  else
    match (member params "uri", member params "range") with
    | Some (Json.String _ as uri), Some range ->
        let take_focus =
          Option.value (member params "takeFocus") ~default:(Json.bool true)
        in
        [
          To_editor
            (Lsp.encode
               (Json_rpc.call
                  ~id:(Json.string (fresh_id t))
                  ~method_:"window/showDocument"
                  (Json.object_
                     [
                       ("uri", uri);
                       ("selection", range);
                       ("takeFocus", take_focus);
                     ])));
        ]
    | _ -> []

let from_page ?(files @ local) ?(provider @ local) t page body =
  let reply message = [ To_page (page, Lsp.encode message) ] in
  match Json.parse ~max_bytes:Routes.max_body body with
  | exception (Json.Error _ | Json.Resource_exhausted) ->
      reply (Json_rpc.error ~id:Json.null ~code:(-32700) "invalid JSON")
  | message -> (
      match (text (Json.member message "method"), Json.member message "id") with
      | Some "infoview/connect", Some id ->
          reply (Json_rpc.response ~id (connection t))
      | Some "infoview/reveal", Some id ->
          reveal t (Json.member message "params")
          @ reply (Json_rpc.response ~id Json.null)
      | Some method_, Some id
        when page_may t method_ (Json.member message "params") ->
          if Hashtbl.length t.pending >= max_pending then
            reply
              (Json_rpc.error ~id ~code:(-32001) "too many infoview requests")
          else
            let key = fresh_id t in
            Hashtbl.replace t.pending key (page, id);
            route t
              (Lsp.handle ?files ?provider t.session
                 (with_member message "id" (Json.string key)))
      | Some _, Some id ->
          reply
            (Json_rpc.error ~id ~code:(-32601) "not available to the infoview")
      | _ -> [])

let step ?(files @ local) ?(provider @ local) ?defer t input =
  try
    match input with
    | Editor body -> from_editor ?files ?provider ?defer t body
    | Page (page, body) -> from_page ?files ?provider t page body
    | Opened page ->
        t.pages <- page :: List.filter (( <> ) page) t.pages;
        [
          To_page
            ( page,
              Lsp.encode
                (Json_rpc.notification ~method_:"infoview/hello"
                   (Json.object_
                      [ ("client", Json.string (string_of_int page)) ])) );
        ]
    | Closed page ->
        t.pages <- List.filter (( <> ) page) t.pages;
        Hashtbl.filter_map_inplace
          (fun _ (owner, id) -> if owner = page then None else Some (owner, id))
          t.pending;
        []
  with Json.Duplicate_member _ -> (
    match input with
    | Editor body -> route t (Lsp.receive ?files ?provider t.session body)
    | Page (page, _) ->
        [
          To_page
            ( page,
              Lsp.encode
                (Json_rpc.error ~id:Json.null ~code:(-32600) "invalid request")
            );
        ]
    | Opened _ | Closed _ -> [])
