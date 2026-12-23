(* Request fields and protocol values shared by every handler. *)

exception Request_error of int * string

let invalid message = raise (Request_error (-32602, message))

let bounded_text value =
  let length = Utf8.prefix_length value ~limit:4096 in
  if length = String.length value then value else String.sub value 0 length

let failed message = raise (Request_error (-32803, bounded_text message))

let resource () =
  raise (Request_error (-32001, "request resource budget exhausted"))

let object_ = Json.object_

let require_object = function
  | Json.Object fields -> fields
  | _ -> invalid "expected an object"

let required value name =
  match Json.object_member value name with
  | Some value -> value
  | None -> invalid ("missing field: " ^ name)

let text = function
  | Json.String value -> value
  | _ -> invalid "expected a string"

let integer value =
  match Json.integer value with
  | Some value when value >= -2147483648 && value <= 2147483647 -> value
  | _ -> invalid "expected a signed 32-bit integer"

let params (request : Json_rpc.request) =
  match request.params with
  | Some value -> require_object value
  | None -> invalid "missing parameters"

let member_at value path =
  List.fold_left
    (fun value name -> Option.bind value (fun value -> Json.member value name))
    (Some value) path

let point line character =
  object_ [ ("line", Json.int line); ("character", Json.int character) ]

let position_offset document value =
  let position = require_object value in
  let line = integer (required position "line") in
  let character = integer (required position "character") in
  if line < 0 || character < 0 then invalid "negative editor position";
  try Index.byte_offset_clamped (Workspace.positions document) ~line ~character
  with Invalid_argument _ -> invalid "invalid UTF-16 position"

let range document start length =
  let index = Workspace.positions document in
  let first = Index.position index ~offset:start in
  let last = Index.position index ~offset:(start + length) in
  object_
    [
      ("start", point first.#line first.#character);
      ("end", point last.#line last.#character);
    ]

let diagnostic_at range ~severity message =
  object_
    [
      ("range", range);
      ("severity", Json.int severity);
      ("source", Json.string "agx");
      ("message", Json.string (bounded_text message));
    ]

let diagnostic document ~severity ~start ~length message =
  diagnostic_at (range document start length) ~severity message

(* An error reported at the start of the document because its range lies in
   another file or cannot be computed. *)
let unplaced_error =
  let zero_range = object_ [ ("start", point 0 0); ("end", point 0 0) ] in
  fun message -> diagnostic_at zero_range ~severity:1 message

let publish ~uri ?version diagnostics =
  Json_rpc.notification ~method_:"textDocument/publishDiagnostics"
    (object_
       ([ ("uri", Json.string uri); ("diagnostics", Json.array diagnostics) ]
       @
       match version with
       | None -> []
       | Some version -> [ ("version", Json.int version) ]))

let object_path value path =
  List.fold_left
    (fun value name ->
      match Json.object_member value name with
      | None -> []
      | Some value -> require_object value)
    value path

let log message =
  Json_rpc.notification ~method_:"window/logMessage"
    (object_
       [ ("type", Json.int 1); ("message", Json.string (bounded_text message)) ])

(* The open document a request names, with its identifier object. *)
let document workspace value =
  let identifier = require_object (required value "textDocument") in
  let uri = text (required identifier "uri") in
  match Workspace.find workspace ~uri with
  | Some document -> (identifier, document)
  | None -> invalid "document is not open; reopen it before requesting analysis"

let command_target workspace arguments =
  let value =
    match arguments with
    | Some (Json.Array [ value ]) -> require_object value
    | _ -> invalid "expected one command argument object"
  in
  let document =
    match Workspace.find workspace ~uri:(text (required value "uri")) with
    | Some document -> document
    | None -> raise Workspace.Closed_document
  in
  if integer (required value "version") <> Workspace.version document then
    raise Workspace.Stale_version;
  (value, document)

let character_width lead =
  let byte = Char.code lead in
  if byte < 0x80 then 1
  else if byte < 0xe0 then 2
  else if byte < 0xf0 then 3
  else 4

let utf16_offsets text =
  let length = String.length text in
  let offsets = Array.make (length + 1) 0 in
  let units = ref 0 in
  for index = 0 to length - 1 do
    offsets.(index) <- !units;
    let byte = Char.code (String.unsafe_get text index) in
    if byte land 0xc0 <> 0x80 then
      units := !units + if byte >= 0xf0 then 2 else 1
  done;
  offsets.(length) <- !units;
  offsets

let text_edit document ~start ~length text =
  object_
    [ ("range", range document start length); ("newText", Json.string text) ]

let versioned_edits document edits =
  object_
    [
      ( "textDocument",
        object_
          [
            ("uri", Json.string (Workspace.uri document));
            ("version", Json.int (Workspace.version document));
          ] );
      ("edits", Json.array edits);
    ]

let workspace_edit changes = object_ [ ("documentChanges", Json.array changes) ]
