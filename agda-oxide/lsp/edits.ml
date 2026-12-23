(* Requests answered with text edits: formatting and checked proof actions. *)

let checked_tool = function
  | Ok value -> value
  | Error { Check.kind = Check.Resource; message; _ } ->
      raise (Wire.Request_error (-32001, Wire.bounded_text message))
  | Error { message; _ } -> Wire.failed message

let formatting_document document value =
  let options = Wire.require_object (Wire.required value "options") in
  if Wire.integer (Wire.required options "tabSize") <= 0 then
    Wire.invalid "tabSize must be positive";
  (match Wire.required options "insertSpaces" with
  | Json.Bool _ -> ()
  | _ -> Wire.invalid "expected insertSpaces boolean");
  document

let format_edits document edits =
  if List.length edits > 4096 then Wire.resource ();
  Json.array
    (List.map
       (fun (edit : Fmt.edit) ->
         Wire.text_edit document ~start:edit.start ~length:edit.removed
           edit.inserted)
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

let selection_offsets document selection ~error =
  let index = Workspace.positions document in
  let offset ~line ~character =
    try Index.byte_offset_clamped index ~line ~character
    with Invalid_argument _ -> Wire.invalid error
  in
  let first =
    offset ~line:selection.first_line ~character:selection.first_column
  in
  let last =
    offset ~line:selection.last_line ~character:selection.last_column
  in
  (first, last)

let range_formatting document value =
  let selection = selected_range (Wire.required value "range") in
  let first, last =
    selection_offsets document selection
      ~error:"invalid UTF-16 formatting position"
  in
  if first = last then Json.array []
  else
    checked_tool (Workspace.fmt document)
    |> List.filter (fun (edit : Fmt.edit) ->
           edit.start >= first && edit.start + edit.removed <= last)
    |> format_edits document

(* Resolve both endpoints once, before proof search. Clamping can turn
   a selection into a cursor, which touches either end of a goal. *)
let touches document selection =
  let first, last =
    selection_offsets document selection
      ~error:"invalid UTF-16 code action position"
  in
  fun (token : Lex.token) ->
    let start = token.#start in
    let stop = start + token.#length in
    if first = last then start <= first && first <= stop
    else start < last && first < stop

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
      Wire.text_edit document ~start:token.#start ~length:token.#length
        solution.replacement)
    solutions

(* One quick fix that edits exactly the document version that was checked. *)
let fill_goals document edits =
  Wire.object_
    [
      ("title", Json.string "Fill checked goals in this document");
      ("kind", Json.string "quickfix");
      ("edit", Wire.workspace_edit [ Wire.versioned_edits document edits ]);
    ]

let proof_actions ?(prove @ local = Workspace.prove) document = function
  | Skip -> Json.array []
  | Quickfix selection -> (
      let touches_goal = touches document selection in
      match prove document with
      | Error error when error.kind = Check.Resource -> Wire.resource ()
      | Error _ -> Json.array []
      | Ok result ->
          let tokens = Parse.tokens (Check.syntax result.checked) in
          let selected (solution : Prove.solution) =
            touches_goal (Lex.token tokens solution.token)
          in
          if not (List.exists selected result.solutions) then Json.array []
          else
            Json.array
              [
                fill_goals document
                  (goal_edits document tokens result.solutions);
              ])
