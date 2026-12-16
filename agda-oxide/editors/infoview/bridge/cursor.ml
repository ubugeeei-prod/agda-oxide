(* Learn the editor's cursor from the messages it already sends. *)

type position = { line : int; character : int }
type t = { uri : string; position : position }
type tracker = { mutable cursor : t option; mutable explicit : bool }

let create () = { cursor = None; explicit = false }
let current tracker = tracker.cursor

(* The UTF-16 code units of UTF-8 text: four-byte scalars take two, and
   continuation bytes none. *)
let utf16_length text =
  let units = ref 0 in
  String.iter
    (fun byte ->
      let code = Char.code byte in
      if code land 0xC0 <> 0x80 then
        units := !units + if code >= 0xF0 then 2 else 1)
    text;
  !units

let end_of_insertion start text =
  match String.rindex_opt text '\n' with
  | None -> { start with character = start.character + utf16_length text }
  | Some last ->
      let breaks =
        String.fold_left
          (fun count c -> if c = '\n' then count + 1 else count)
          0 text
      in
      {
        line = start.line + breaks;
        character =
          utf16_length
            (String.sub text (last + 1) (String.length text - last - 1));
      }

let field value name = Option.bind value (fun value -> Json.member value name)

let natural value =
  match Option.bind value Json.integer with
  | Some n when n >= 0 -> Some n
  | _ -> None

let position value =
  match (natural (field value "line"), natural (field value "character")) with
  | Some line, Some character -> Some { line; character }
  | _ -> None

let uri params =
  match field (field params "textDocument") "uri" with
  | Some (Json.String uri) -> Some uri
  | _ -> None

(* The latest change with a range: the cursor ends after its text. A full
   replacement says nothing about the cursor. *)
let last_edit params =
  match field params "contentChanges" with
  | Some (Json.Array changes) ->
      List.fold_left
        (fun found change ->
          let change = Some change in
          match
            ( position (field (field change "range") "start"),
              field change "text" )
          with
          | Some start, Some (Json.String text) ->
              Some (end_of_insertion start text)
          | _ -> found)
        None changes
  | _ -> None

(* A selection's cursor is the end its range ends at; an empty range is the
   cursor itself. *)
let range_cursor params = position (field (field params "range") "end")

let inferred method_ params =
  match method_ with
  | "textDocument/hover" | "textDocument/documentHighlight"
  | "textDocument/definition" | "textDocument/typeDefinition"
  | "textDocument/completion" | "textDocument/signatureHelp"
  | "textDocument/references" | "textDocument/prepareRename" ->
      position (field params "position")
  | "textDocument/codeAction" -> range_cursor params
  | "textDocument/didChange" -> last_edit params
  | _ -> None

let learn tracker message =
  let method_ =
    match Json.member message "method" with
    | Some (Json.String name) -> Some name
    | _ -> None
  in
  let params = Json.member message "params" in
  let found =
    match method_ with
    | Some "ag2o/cursor" ->
        tracker.explicit <- true;
        position (field params "position")
    | Some "textDocument/didOpen" when tracker.cursor = None ->
        Some { line = 0; character = 0 }
    | Some _ when tracker.explicit -> None
    | Some name -> inferred name params
    | None -> None
  in
  match (found, uri params) with
  | Some position, Some uri ->
      let cursor = Some { uri; position } in
      if cursor = tracker.cursor then false
      else (
        tracker.cursor <- cursor;
        true)
  | _ -> false

(* A field repeated in a message makes the message say nothing here. *)
let observe tracker message =
  try learn tracker message with Json.Duplicate_member _ -> false

let to_json { uri; position } =
  Json.object_
    [
      ("uri", Json.string uri);
      ( "position",
        Json.object_
          [
            ("line", Json.int position.line);
            ("character", Json.int position.character);
          ] );
    ]
