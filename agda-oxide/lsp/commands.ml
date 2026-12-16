(* Agda's interaction commands at a goal, answered by editor checks of the
   document with the goal changed. See interaction_protocol.md. *)

type outcome =
  | Display of Goals.display
  | Edit of { start : int; length : int; text : string }

let give = "ag2o.give"
let refine = "ag2o.refine"
let elaborate_and_give = "ag2o.elaborateAndGive"
let infer_type = "ag2o.inferType"
let normalize = "ag2o.normalize"
let goal_type_and_context = "ag2o.goalTypeAndContext"
let case_split = "ag2o.caseSplit"

let names =
  [
    goal_type_and_context;
    infer_type;
    normalize;
    give;
    elaborate_and_give;
    refine;
    case_split;
  ]

let edits = [ give; elaborate_and_give; refine; case_split ]

let failed message =
  raise (Wire.Request_error (-32803, Wire.bounded_text message))

type request = {
  document : Workspace.document;
  goal : Goals.goal;
  original : Goals.t;
  expression : string option;
}

(* The single argument object, naming the version the client saw. *)
let parse workspace ~goals arguments =
  let value =
    match arguments with
    | Some (Json.Array [ value ]) -> Wire.require_object value
    | _ -> Wire.invalid "expected one command argument object"
  in
  let uri = Wire.text (Wire.required value "uri") in
  let document =
    match Workspace.find workspace ~uri with
    | Some document -> document
    | None -> raise Workspace.Closed_document
  in
  if Wire.integer (Wire.required value "version") <> Workspace.version document
  then raise Workspace.Stale_version;
  let id = Wire.text (Wire.required value "goal") in
  (match Json.object_member value "mode" with
  | None -> ()
  | Some mode -> (
      match Wire.text mode with
      | "simplified" | "normalised" | "instantiated" | "headNormal" -> ()
      | _ -> Wire.invalid "unknown normalisation mode"));
  let original : Goals.t = goals document in
  let goal =
    match
      List.find_opt
        (fun (goal : Goals.goal) -> string_of_int goal.number = id)
        original.goals
    with
    | Some goal -> goal
    | None -> Wire.invalid "unknown goal"
  in
  let expression =
    match Json.object_member value "expression" with
    | Some text -> (
        match String.trim (Wire.text text) with "" -> None | text -> Some text)
    | None -> goal.contents
  in
  { document; goal; original; expression }

(* The document with a byte range replaced, by default the goal's. *)
let replaced (request : request) ?(start = request.goal.start)
    ?(removed = request.goal.length) text =
  match
    Source.replace
      (Workspace.source request.document)
      ~start ~removed ~inserted:text
  with
  | Ok source -> source
  | Error _ -> Wire.invalid "goal outside the document"

(* The end of the declaration around a goal: the next line that starts at
   the first column. *)
let declaration_end source ~start =
  let text = Source.bytes source in
  let length = String.length text in
  let rec scan offset =
    match String.index_from_opt text offset '\n' with
    | None -> length
    | Some newline -> (
        let next = newline + 1 in
        if next >= length then length
        else
          match text.[next] with
          | ' ' | '\t' | '\n' | '\r' -> scan next
          | _ -> next)
  in
  if start >= length then length else scan start

(* Whether the goal check of the changed source keeps the declaration around
   the goal free of new errors: an error in the inserted text, or a new one
   before the declaration ends, rejects the change. A rejection names the
   offset of an error inside the inserted text. *)
let accepted (request : request) ~start ~removed ~inserted (result : Goals.t) =
  match result.failure with
  | None -> Ok ()
  | Some failure when Option.is_some failure.file ->
      Error (failure.message, None)
  | Some failure ->
      let stop = start + inserted in
      if failure.start >= start && failure.start < stop then
        Error (failure.message, Some (failure.start - start))
      else
        let mapped =
          if failure.start >= stop then failure.start - inserted + removed
          else failure.start
        in
        let same_as_before =
          match request.original.failure with
          | Some before -> before.file = None && before.start = mapped
          | None -> false
        in
        let ends = declaration_end (Workspace.source request.document) ~start in
        if same_as_before || mapped >= ends then Ok ()
        else Error (failure.message, None)

let check_region ?probe sync (files @ local) (request : request) ~start ~removed
    text =
  match
    Sync.goals_of_source ?probe sync files request.document
      (replaced request ~start ~removed text)
  with
  | Error failure -> Error (failure.message, None)
  | Ok result -> (
      match
        accepted request ~start ~removed ~inserted:(String.length text) result
      with
      | Ok () -> Ok result
      | Error rejection -> Error rejection)

let check ?probe sync (files @ local) (request : request) text =
  match
    check_region ?probe sync files request ~start:request.goal.start
      ~removed:request.goal.length text
  with
  | Ok result -> Ok result
  | Error (message, _) -> Error message

(* A given expression needs parentheses unless it is atomic or fills a
   whole right-hand side or bracket. *)
let given (request : request) text =
  let source = Source.bytes (Workspace.source request.document) in
  let rec before offset =
    if offset < 0 then None
    else
      match source.[offset] with
      | ' ' | '\t' -> before (offset - 1)
      | char -> Some (offset, char)
  in
  let rec after offset =
    if offset >= String.length source then None
    else
      match source.[offset] with
      | ' ' | '\t' -> after (offset + 1)
      | c -> Some c
  in
  let opens =
    match before (request.goal.start - 1) with
    | None -> true
    | Some (_, ('=' | '(' | '{' | ';' | '\n')) -> true
    | Some (offset, _) -> offset >= 2 && String.sub source (offset - 2) 3 = "→"
  in
  let closes =
    match after (request.goal.start + request.goal.length) with
    | None | Some ('\n' | '\r' | ')' | '}' | ';') -> true
    | Some _ -> false
  in
  let atomic =
    not (String.exists (function ' ' | '\t' | '\n' -> true | _ -> false) text)
  in
  (* An expression already in one pair of parentheses, as [(b + c)]. *)
  let enclosed =
    let length = String.length text in
    let rec scan index depth =
      index < length
      &&
      match text.[index] with
      | '(' -> scan (index + 1) (depth + 1)
      | ')' when depth = 1 -> index = length - 1
      | ')' -> scan (index + 1) (depth - 1)
      | _ -> depth > 0 && scan (index + 1) depth
    in
    length >= 2 && text.[0] = '(' && scan 0 0
  in
  if atomic || enclosed || (opens && closes) then text else "(" ^ text ^ ")"

let fill sync (files @ local) request text =
  let text = given request text in
  match check sync files request text with
  | Ok _ ->
      Edit { start = request.goal.start; length = request.goal.length; text }
  | Error message -> failed message

let reached (request : request) =
  if not request.goal.reached then
    failed
      (match request.original.failure with
      | Some failure -> failure.message
      | None -> "the goal was not reached")

let expression (request : request) =
  match request.expression with
  | Some text -> text
  | None -> Wire.invalid "expected an expression or goal contents"

(* The type and normal form of an expression in the goal's context, as
   Agda infers it: the right-hand side of a [let] in the goal's place, whose
   type nothing else constrains, probed while the check elaborates it. *)
let evaluated sync (files @ local) (request : request) text =
  let prefix = "(let ag2o-term = " in
  let inserted = prefix ^ "(" ^ text ^ ") in ?)" in
  let probe = request.goal.start + String.length prefix in
  match check ~probe sync files request inserted with
  | Error message -> failed message
  | Ok { probe = Some probed; _ } -> probed
  | Ok { probe = None; _ } ->
      failed "the expression could not be checked at the goal"

(* Agda's goal buffer: the goal, a rule, and the context innermost first,
   with the names aligned below ten characters. *)
let goal_and_context (goal : Goals.goal) =
  let width text =
    String.fold_left
      (fun count char ->
        if Char.code char land 0xc0 = 0x80 then count else count + 1)
      0 text
  in
  let plain = Goals.plain in
  let rows =
    List.concat_map
      (fun (entry : Goals.entry) ->
        let extras = if entry.hidden then "  (not in scope)" else "" in
        (entry.name, [ plain ": "; entry.type_; plain extras ])
        ::
        (match entry.value with
        | Some value -> [ (entry.name, [ plain "= "; value ]) ]
        | None -> []))
      (List.rev goal.context)
  in
  let column =
    List.fold_left
      (fun widest (name, _) ->
        let name = width name in
        if name < 10 then max widest name else widest)
      0 rows
  in
  let row (name, text) =
    let name_width = width name in
    let lead =
      if name_width <= column then
        name ^ String.make (column + 1 - name_width) ' '
      else name ^ "\n" ^ String.make (column + 1) ' '
    in
    plain ("\n" ^ lead) :: text
  in
  Goals.concat
    ([
       plain "Goal: ";
       goal.type_;
       plain ("\n" ^ String.concat "" (List.init 60 (fun _ -> "—")));
     ]
    @ List.concat_map row rows)

let execute sync (files @ local) workspace command arguments =
  let request =
    parse workspace
      ~goals:(fun document -> Sync.goals sync files document)
      arguments
  in
  let outcome =
    if command = goal_type_and_context then (
      reached request;
      Display (goal_and_context request.goal))
    else if command = infer_type then (
      reached request;
      Display (evaluated sync files request (expression request)).probe_type)
    else if command = normalize then (
      reached request;
      Display (evaluated sync files request (expression request)).normal_form)
    else if command = give then (
      reached request;
      fill sync files request (expression request))
    else if command = elaborate_and_give then (
      reached request;
      let probed = evaluated sync files request (expression request) in
      fill sync files request probed.normal_form.text)
    else if command = refine then (
      reached request;
      match request.expression with
      | None -> (
          match request.goal.intro with
          | Ok text -> fill sync files request text
          | Error message -> failed message)
      | Some text ->
          (* As Agda, apply the expression to as many new goals as it needs,
             trying at most ten. *)
          let rec attempt arguments =
            let candidate =
              String.concat " " (text :: List.init arguments (fun _ -> "?"))
            in
            let candidate = given request candidate in
            match check sync files request candidate with
            | Ok _ ->
                Edit
                  {
                    start = request.goal.start;
                    length = request.goal.length;
                    text = candidate;
                  }
            | Error message ->
                if arguments = 10 then failed message
                else attempt (arguments + 1)
          in
          attempt 0)
    else if command = case_split then (
      reached request;
      let variables =
        match request.expression with
        | None -> []
        | Some text ->
            String.split_on_char ' ' text
            |> List.filter (fun word -> word <> "")
      in
      let check ~start ~removed text =
        Result.map ignore (check_region sync files request ~start ~removed text)
      in
      let syntax =
        match Workspace.syntax request.document with
        | Ok syntax -> syntax
        | Error failure -> failed failure.message
      in
      match Case_split.split ~check syntax request.goal variables with
      | Ok (start, length, text) -> Edit { start; length; text }
      | Error message -> failed message)
    else raise (Wire.Request_error (-32601, "unknown command"))
  in
  (request.document, outcome)
