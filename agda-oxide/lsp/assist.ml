(* The opt-in language-model suggester. See interaction_protocol.md and
   agda-oxide/suggest/README.md. *)

type state = Off | Invalid of string | On of Suggest.config
type t = { mutable state : state }

let create () = { state = Off }

let configure t options =
  let suggest =
    match options with
    | Some (Json.Object fields) -> (
        match Json.object_member fields "ag2o" with
        | Some (Json.Object ag2o) -> Json.object_member ag2o "suggest"
        | _ -> None)
    | _ -> None
  in
  t.state <-
    (match Suggest.parse_config suggest with
    | Ok None -> Off
    | Ok (Some config) -> On config
    | Error message -> Invalid message)

let enabled t = match t.state with On _ -> true | Off | Invalid _ -> false
let suggest_method = "ag2o/suggest"
let explain_method = "ag2o/explain"

let failed message =
  raise (Wire.Request_error (-32803, Wire.bounded_text message))

let config t =
  match t.state with
  | On config -> config
  | Off ->
      failed
        "AI suggestions are off: set initializationOptions.ag2o.suggest.command"
  | Invalid message -> failed message

let ask ~(provider @ local) config task subject =
  match provider with
  | None -> failed "this host cannot run a suggestion provider"
  | Some provider -> (
      let input = Suggest.request config task subject in
      match provider (Suggest.invocation config input) with
      | Error message -> failed ("the suggestion provider failed: " ^ message)
      | Ok output -> (
          match Suggest.parse_reply config output with
          | Ok reply -> reply
          | Error message -> failed message))

(* The lines around a byte offset, as many before and after as configured. *)
let nearby (config : Suggest.config) source ~offset =
  let text = Source.bytes source in
  let lines = String.split_on_char '\n' text in
  let line =
    let count = ref 0 in
    String.iteri
      (fun index byte -> if index < offset && byte = '\n' then incr count)
      text;
    !count
  in
  lines
  |> List.filteri (fun index _ ->
         index >= line - config.source_lines
         && index <= line + config.source_lines)
  |> String.concat "\n"

let goal_view sync (files @ local) document (goal : Fill.goal) =
  List.find_opt
    (fun (found : Goals.goal) -> found.start = goal.start)
    (Sync.goals sync files document).goals

let subject config sync (files @ local) document ~offset ?diagnostic goal =
  let view =
    match goal with
    | Some goal -> goal_view sync files document goal
    | None -> None
  in
  {
    Suggest.goal_type =
      Option.bind view (fun (goal : Goals.goal) ->
          if goal.reached then Some goal.type_.text else None);
    context =
      (match view with
      | Some goal ->
          List.map
            (fun (entry : Goals.entry) ->
              { Suggest.name = entry.name; type_ = entry.type_.text })
            goal.context
      | None -> []);
    source = Some (nearby config (Workspace.source document) ~offset);
    diagnostic;
    rejected = [];
  }

let goal_at document ~offset =
  match Workspace.tokens document with
  | Ok tokens -> Fill.goal_at tokens ~offset
  | Error _ -> None

let unverified (config : Suggest.config) = function
  | None -> []
  | Some text ->
      [
        ( "explanation",
          Wire.object_
            [
              ("text", Json.string text);
              ("verified", Json.bool false);
              ( "source",
                Json.string
                  (Wire.bounded_text ("suggestion provider " ^ config.program))
              );
            ] );
      ]

let suggest t ~(provider @ local) sync (files @ local) document value =
  let config = config t in
  let offset = Wire.position_offset document (Wire.required value "position") in
  let goal =
    match goal_at document ~offset with
    | Some goal -> goal
    | None -> Wire.invalid "no goal at this position"
  in
  let subject = subject config sync files document ~offset (Some goal) in
  let reply = ask ~provider config Suggest.Fill subject in
  let source = Workspace.source document in
  let max_steps = Workspace.max_steps (Sync.workspace sync) in
  let result =
    Sync.with_imports sync files document (fun ~library ~path ~rewind ->
        let check ~solve source =
          Check.run ~library ~max_steps ~solve ~path ~load:(rewind ()) source
        in
        Fill.check_texts ~max_rechecks:config.max_suggestions
          ~path:(Workspace.uri document) ~check source ~offset:goal.start
          reply.suggestions)
  in
  match result with
  | Error failure -> failed failure.message
  | Ok result ->
      Wire.object_
        ([
           ("version", Json.int (Workspace.version document));
           ("range", Wire.range document goal.start goal.length);
           ( "fills",
             Json.array
               (List.map
                  (fun (fill : Fill.fill) ->
                    Wire.object_
                      [
                        ("text", Json.string fill.expression);
                        ("replacement", Json.string fill.replacement);
                        ( "edit",
                          Interaction.document_edit document ~start:goal.start
                            ~length:goal.length fill.replacement );
                      ])
                  result.fills) );
           ( "rejected",
             Json.array
               (List.map
                  (fun (rejection : Fill.rejection) ->
                    Wire.object_
                      [
                        ("text", Json.string rejection.candidate);
                        ( "reason",
                          Json.string (Wire.bounded_text rejection.reason) );
                      ])
                  result.rejected) );
         ]
        @ unverified config reply.explanation)

(* The messages of the published diagnostics whose lines include [line]. *)
let messages_at published ~line =
  List.filter_map
    (fun diagnostic ->
      let line_of edge =
        Option.bind (Json.member diagnostic "range") (fun range ->
            Option.bind (Json.member range edge) (fun point ->
                Option.bind (Json.member point "line") Json.integer))
      in
      match
        (line_of "start", line_of "end", Json.member diagnostic "message")
      with
      | Some first, Some last, Some (Json.String message)
        when first <= line && line <= last ->
          Some message
      | _ -> None)
    published

let explain t ~(provider @ local) sync (files @ local) ~published document value
    =
  let config = config t in
  let position = Wire.required value "position" in
  let offset = Wire.position_offset document position in
  let line =
    match Json.member position "line" with
    | Some line -> Option.value ~default:0 (Json.integer line)
    | None -> 0
  in
  let diagnostic =
    match messages_at published ~line with
    | [] -> None
    | messages -> Some (String.concat "\n" messages)
  in
  let goal = goal_at document ~offset in
  if goal = None && diagnostic = None then
    Wire.invalid "no goal or diagnostic at this position";
  let subject = subject config sync files document ~offset ?diagnostic goal in
  let reply = ask ~provider config Suggest.Explain subject in
  Wire.object_
    (("version", Json.int (Workspace.version document))
    ::
    (match unverified config reply.explanation with
    | [] -> [ ("explanation", Json.null) ]
    | fields -> fields))
