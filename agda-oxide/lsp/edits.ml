(* Requests answered with text edits: formatting and checked proof actions. *)

let checked_tool = function
  | Ok value -> value
  | Error (error : Check.diagnostic) ->
      raise
        (Wire.Request_error
           ( (if error.kind = Check.Resource then -32001 else -32803),
             Wire.bounded_text error.message ))

let formatting_document document value =
  let options = Wire.require_object (Wire.required value "options") in
  if Wire.integer (Wire.required options "tabSize") <= 0 then
    Wire.invalid "tabSize must be positive";
  (match Wire.required options "insertSpaces" with
  | Json.Bool _ -> ()
  | _ -> Wire.invalid "expected insertSpaces boolean");
  document

let text_edit document ~start ~length replacement =
  Wire.object_
    [
      ("range", Wire.range document start length);
      ("newText", Json.string replacement);
    ]

let format_edits document edits =
  if List.length edits > 4096 then Wire.resource ();
  Json.array
    (List.map
       (fun (edit : Fmt.edit) ->
         text_edit document ~start:edit.start ~length:edit.removed edit.inserted)
       edits)

let formatting document =
  format_edits document (checked_tool (Workspace.fmt document))

type selected_range = {
  first_line : int;
  first_column : int;
  last_line : int;
  last_column : int;
}

let selected_range value =
  let value = Wire.require_object value in
  let position name =
    let value = Wire.require_object (Wire.required value name) in
    let line = Wire.integer (Wire.required value "line") in
    let column = Wire.integer (Wire.required value "character") in
    if line < 0 || column < 0 then Wire.invalid "negative editor position";
    (line, column)
  in
  let first_line, first_column = position "start" in
  let last_line, last_column = position "end" in
  if
    first_line > last_line
    || (first_line = last_line && first_column > last_column)
  then Wire.invalid "reversed editor range";
  { first_line; first_column; last_line; last_column }

let range_formatting document value =
  let selection = selected_range (Wire.required value "range") in
  let index = Workspace.positions document in
  let offset ~line ~character =
    try Index.byte_offset_clamped index ~line ~character
    with Invalid_argument _ ->
      Wire.invalid "invalid UTF-16 formatting position"
  in
  let first =
    offset ~line:selection.first_line ~character:selection.first_column
  in
  let last =
    offset ~line:selection.last_line ~character:selection.last_column
  in
  if first = last then Json.array []
  else
    checked_tool (Workspace.fmt document)
    |> List.filter (fun (edit : Fmt.edit) ->
           edit.start >= first && edit.start + edit.removed <= last)
    |> format_edits document

(* Editor positions as [(line, character)], ordered line first. *)
let before (line, character) (other_line, other_character) =
  line < other_line || (line = other_line && character < other_character)

(* A cursor touches a token it is inside or at either end of. A selection
   touches a token it overlaps by at least one character. *)
let touches document selection (token : Lex.token) =
  let index = Workspace.positions document in
  let first = Index.position index ~offset:token.#start in
  let last = Index.position index ~offset:(token.#start + token.#length) in
  let token_first = (first.#line, first.#character) in
  let token_last = (last.#line, last.#character) in
  let selected_first = (selection.first_line, selection.first_column) in
  let selected_last = (selection.last_line, selection.last_column) in
  if selected_first = selected_last then
    not (before selected_last token_first || before token_last selected_first)
  else before token_first selected_last && before selected_first token_last

let wants_quickfix context =
  let context = Wire.require_object context in
  (match Wire.required context "diagnostics" with
  | Json.Array _ -> ()
  | _ -> Wire.invalid "expected diagnostics array");
  match Json.object_member context "only" with
  | None -> true
  | Some (Json.Array kinds) ->
      List.fold_left
        (fun accepts kind ->
          let kind = Wire.text kind in
          accepts || kind = "" || kind = "quickfix")
        false kinds
  | _ -> Wire.invalid "expected code action kinds array"

type code_actions = Skip | Quickfix of selected_range

let parse_code_actions value =
  let selection = selected_range (Wire.required value "range") in
  if wants_quickfix (Wire.required value "context") then Quickfix selection
  else Skip

(* Replace every solved goal, within 1 MiB of replacement text in total. *)
let goal_edits document tokens solutions =
  let remaining = ref (1024 * 1024) in
  List.map
    (fun (solution : Prove.solution) ->
      if String.length solution.replacement > !remaining then Wire.resource ();
      remaining := !remaining - String.length solution.replacement;
      let token = Lex.token tokens solution.token in
      text_edit document ~start:token.#start ~length:token.#length
        solution.replacement)
    solutions

(* One quick fix that edits exactly the document version that was checked. *)
let fill_goals document edits =
  let document_edit =
    Wire.object_
      [
        ( "textDocument",
          Wire.object_
            [
              ("uri", Json.string (Workspace.uri document));
              ("version", Json.int (Workspace.version document));
            ] );
        ("edits", Json.array edits);
      ]
  in
  Wire.object_
    [
      ("title", Json.string "Fill checked goals in this document");
      ("kind", Json.string "quickfix");
      ( "edit",
        Wire.object_ [ ("documentChanges", Json.array [ document_edit ]) ] );
    ]

let proof_actions ?(prove @ local = Workspace.prove) document = function
  | Skip -> Json.array []
  | Quickfix selection -> (
      match prove document with
      | Error error when error.kind = Check.Resource -> Wire.resource ()
      | Error _ -> Json.array []
      | Ok result ->
          let tokens = Parse.tokens (Check.syntax result.checked) in
          let selected (solution : Prove.solution) =
            touches document selection (Lex.token tokens solution.token)
          in
          if not (List.exists selected result.solutions) then Json.array []
          else
            Json.array
              [
                fill_goals document
                  (goal_edits document tokens result.solutions);
              ])
