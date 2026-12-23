type config = {
  program : string;
  arguments : string list;
  model : string option;
  send_context : bool;
  send_source : bool;
  source_lines : int;
  timeout : float;
  max_suggestions : int;
}

let invalid message = Error ("ag2o.suggest: " ^ message)
let ( let* ) = Result.bind

(* A provider's program and arguments; none when no command is given. *)
let parse_command member =
  match member "command" with
  | Some (Json.Array (_ :: _ as words)) ->
      List.fold_right
        (fun word words ->
          match (word, words) with
          | Json.String text, Ok words when text <> "" -> Ok (text :: words)
          | _, (Error _ as failure) -> failure
          | _ -> invalid "command must hold nonempty strings")
        words (Ok [])
  | None | Some Json.Null -> Ok []
  | Some _ -> invalid "command must be a nonempty array of strings"

let parse_text member name =
  match member name with
  | None | Some Json.Null -> Ok None
  | Some (Json.String text) when text <> "" -> Ok (Some text)
  | Some _ -> invalid (name ^ " must be a nonempty string")

let parse_flag member name ~default =
  match member name with
  | None -> Ok default
  | Some (Json.Bool value) -> Ok value
  | Some _ -> invalid (name ^ " must be a Boolean")

let parse_bounded member name ~default ~low ~high =
  match member name with
  | None -> Ok default
  | Some value -> (
      match Json.integer value with
      | Some number when number >= low && number <= high -> Ok number
      | _ ->
          invalid
            (Printf.sprintf "%s must be an integer from %d to %d" name low high)
      )

let parse_config value =
  match value with
  | None | Some Json.Null -> Ok None
  | Some (Json.Object fields) -> (
      let member name = Json.object_member fields name in
      let* command = parse_command member in
      let* model = parse_text member "model" in
      let* send_context = parse_flag member "sendContext" ~default:true in
      let* send_source = parse_flag member "sendSource" ~default:false in
      let* source_lines =
        parse_bounded member "sourceLines" ~default:5 ~low:0 ~high:40
      in
      let* timeout =
        parse_bounded member "timeoutSeconds" ~default:20 ~low:1 ~high:60
      in
      let* max_suggestions =
        parse_bounded member "maxSuggestions" ~default:5 ~low:1 ~high:16
      in
      match command with
      | [] -> Ok None
      | program :: arguments ->
          Ok
            (Some
               {
                 program;
                 arguments;
                 model;
                 send_context;
                 send_source;
                 source_lines;
                 timeout = float_of_int timeout;
                 max_suggestions;
               }))
  | Some _ -> invalid "expected an object"

type task = Fill | Explain
type entry = { name : string; type_ : string }

type subject = {
  goal_type : string option;
  context : entry list;
  source : string option;
  diagnostic : string option;
  rejected : (string * string) list;
}

let max_request_bytes = 256 * 1024
let max_field_bytes = 16 * 1024

(* A prefix of at most [limit] bytes that does not split a UTF-8 scalar. *)
let cut ?(limit = max_field_bytes) text =
  if String.length text <= limit then text
  else
    let rec boundary index =
      if index = 0 then 0
      else
        match Char.code text.[index] land 0xC0 with
        | 0x80 -> boundary (index - 1)
        | _ -> index
    in
    String.sub text 0 (boundary limit) ^ "…"

let request (config : config) task subject =
  let string text = Json.string (cut text) in
  let optional name = function
    | Some text -> [ (name, string text) ]
    | None -> []
  in
  let context =
    if config.send_context then
      [
        ( "context",
          Json.array
            (List.filteri (fun index _ -> index < 256) subject.context
            |> List.map (fun entry ->
                   Json.object_
                     [
                       ("name", string entry.name); ("type", string entry.type_);
                     ])) );
      ]
    else []
  in
  let source =
    if config.send_source then optional "source" subject.source else []
  in
  let rejected =
    match subject.rejected with
    | [] -> []
    | rejected ->
        [
          ( "rejected",
            Json.array
              (List.filteri (fun index _ -> index < 16) rejected
              |> List.map (fun (text, reason) ->
                     Json.object_
                       [ ("text", string text); ("reason", string reason) ])) );
        ]
  in
  let fields ~context ~source =
    [
      ("protocol", Json.string "ag2o-suggest/1");
      ( "task",
        Json.string (match task with Fill -> "fill" | Explain -> "explain") );
      ("language", Json.string "agda");
    ]
    @ optional "model" config.model
    @ [ ("maxSuggestions", Json.int config.max_suggestions) ]
    @ optional "goal" subject.goal_type
    @ context @ source
    @ optional "diagnostic" subject.diagnostic
    @ rejected
  in
  (* A request past the budget drops the context and the source first. *)
  try
    Json.render ~max_bytes:max_request_bytes
      (Json.object_ (fields ~context ~source))
  with Json.Resource_exhausted ->
    Json.render ~max_bytes:max_request_bytes
      (Json.object_ (fields ~context:[] ~source:[]))

type reply = { suggestions : string list; explanation : string option }

let max_reply_bytes = 1024 * 1024
let max_suggestion_bytes = 4096

let parse_reply (config : config) text =
  match Json.parse ~max_bytes:max_reply_bytes (String.trim text) with
  | exception Json.Error error ->
      Error ("the provider's reply is not JSON: " ^ error.message)
  | exception Json.Resource_exhausted ->
      Error "the provider's reply is too large"
  | exception Json.Duplicate_member name ->
      Error ("the provider's reply repeats " ^ name)
  | Json.Object fields -> (
      match Json.object_member fields "error" with
      | Some (Json.String message) ->
          Error ("the provider failed: " ^ cut message)
      | _ ->
          let usable text =
            let text = String.trim text in
            if
              text <> ""
              && String.length text <= max_suggestion_bytes
              && not (String.contains text '\n')
            then Some text
            else None
          in
          let suggestions =
            match Json.object_member fields "suggestions" with
            | Some (Json.Array values) ->
                List.filter_map
                  (function Json.String text -> usable text | _ -> None)
                  values
                |> List.filteri (fun index _ -> index < config.max_suggestions)
            | _ -> []
          in
          let explanation =
            match Json.object_member fields "explanation" with
            | Some (Json.String text) when String.trim text <> "" ->
                Some (cut ~limit:(64 * 1024) (String.trim text))
            | _ -> None
          in
          Ok { suggestions; explanation })
  | _ -> Error "the provider's reply is not a JSON object"

type invocation = {
  program : string;
  arguments : string list;
  input : string;
  timeout : float;
  output_limit : int;
}

type provider = invocation -> (string, string) result

let invocation (config : config) input =
  {
    program = config.program;
    arguments = config.arguments;
    input;
    timeout = config.timeout;
    output_limit = max_reply_bytes;
  }
