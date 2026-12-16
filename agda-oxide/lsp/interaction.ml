(* The ag2o/ extension: goals, the infoview at a position, and the
   notification that a document version was checked. See
   interaction_protocol.md. *)

let did_check_method = "ag2o/didCheck"
let max_context = 256
let display text = Wire.object_ [ ("text", Json.string text) ]
let goal_id (goal : Goals.goal) = string_of_int goal.number

let entry_json (entry : Goals.entry) =
  Wire.object_
    ([ ("name", Json.string entry.name); ("type", display entry.type_) ]
    @ (match entry.value with
      | Some value -> [ ("value", display value) ]
      | None -> [])
    @ [
        ( "kind",
          Json.string
            (if Option.is_some entry.value then "letBound" else "local") );
      ]
    @ if entry.hidden then [ ("hidden", Json.bool true) ] else [])

(* The innermost entries matter most: a longer context keeps its last
   [max_context] entries. *)
let bounded_context context =
  let extra = List.length context - max_context in
  if extra <= 0 then context
  else List.filteri (fun index _ -> index >= extra) context

let unreached (result : Goals.t) =
  let reason =
    match result.failure with
    | Some failure -> ": " ^ Wire.bounded_text failure.message
    | None -> ""
  in
  display ("The editor check stopped before this goal" ^ reason)

(* The type a goal had in the previous goal list, when the goal with the
   same number was reached there with another type. *)
let previous_type (previous : Goals.t option) (goal : Goals.goal) =
  match previous with
  | Some previous -> (
      match
        List.find_opt
          (fun (other : Goals.goal) -> other.number = goal.number)
          previous.goals
      with
      | Some other
        when other.reached && goal.reached && other.type_ <> goal.type_ ->
          [ ("previous", display other.type_) ]
      | Some _ | None -> [])
  | None -> []

let goal_json ?previous document (result : Goals.t) (goal : Goals.goal) =
  Wire.object_
    ([
       ("id", Json.string (goal_id goal));
       ("range", Wire.range document goal.start goal.length);
       ("type", display goal.type_);
       ( "context",
         Json.array (List.map entry_json (bounded_context goal.context)) );
     ]
    @ previous_type previous goal
    @ (if goal.reached then []
       else [ ("constraints", Json.array [ unreached result ]) ])
    @
    match goal.contents with
    | Some contents -> [ ("contents", Json.string contents) ]
    | None -> [])

let version document = ("version", Json.int (Workspace.version document))

let goals ?previous (result : Goals.t) document =
  Wire.object_
    [
      version document;
      ( "goals",
        Json.array (List.map (goal_json ?previous document result) result.goals)
      );
    ]

(* Diagnostics are compared in editor positions: those of the request,
   clamped to its line, and those the server published. *)
let position_json value =
  let value = Wire.require_object value in
  ( Wire.integer (Wire.required value "line"),
    Wire.integer (Wire.required value "character") )

let contains (line, character) diagnostic =
  match Json.member diagnostic "range" with
  | Some range -> (
      match (Json.member range "start", Json.member range "end") with
      | Some first, Some last ->
          let first = position_json first and last = position_json last in
          compare first (line, character) <= 0
          && compare (line, character) last <= 0
      | _ -> false)
  | None -> false

let messages (result : Goals.t) =
  match result.failure with
  | Some ({ file = Some path; _ } as failure) ->
      [
        Wire.object_
          [
            ("severity", Json.int 1);
            ( "text",
              Json.string
                (Wire.bounded_text
                   (Printf.sprintf "%s:%d:%d: %s" path failure.line
                      failure.column failure.message)) );
          ];
      ]
  | Some { file = None; _ } | None -> []

let infoview ~(result : Goals.t) ~navigation ~published document value =
  let offset = Wire.position_offset document (Wire.required value "position") in
  let position =
    let point = Index.position (Workspace.positions document) ~offset in
    (point.#line, point.#character)
  in
  let goal =
    match Goals.goal_at result ~offset with
    | Some goal -> [ ("goal", goal_json document result goal) ]
    | None -> []
  in
  let term =
    match Navigation.at_cursor (navigation ()) ~offset with
    | Some { start; length; symbol = { type_ = Some type_; _ } } ->
        [
          ( "term",
            Wire.object_
              [
                ("range", Wire.range document start length);
                ("type", display type_);
              ] );
        ]
    | Some _ | None -> []
  in
  Wire.object_
    ((version document :: goal) @ term
    @ [
        ("diagnostics", Json.array (List.filter (contains position) published));
        ("messages", Json.array (messages result));
      ])

let goal_count workspace uri =
  match Workspace.find workspace ~uri with
  | None -> 0
  | Some document -> (
      match Workspace.tokens document with
      | Error _ -> 0
      | Ok tokens ->
          let count = ref 0 in
          for index = 0 to Lex.count tokens - 1 do
            if Lex.kind tokens index = Lex.Hole then incr count
          done;
          !count)

let published message =
  match (Json.member message "method", Json.member message "params") with
  | Some (Json.String "textDocument/publishDiagnostics"), Some params -> (
      match
        ( Json.member params "uri",
          Json.member params "version",
          Json.member params "diagnostics" )
      with
      | Some (Json.String uri), Some version, Some (Json.Array diagnostics) ->
          Some (uri, Some version, diagnostics)
      | Some (Json.String uri), None, Some (Json.Array diagnostics) ->
          Some (uri, None, diagnostics)
      | _ -> None)
  | _ -> None

let did_check workspace messages =
  List.concat_map
    (fun message ->
      match published message with
      | Some (uri, Some version, _) ->
          [
            message;
            Json_rpc.notification ~method_:did_check_method
              (Wire.object_
                 [
                   ("uri", Json.string uri);
                   ("version", version);
                   ("goalCount", Json.int (goal_count workspace uri));
                 ]);
          ]
      | Some (_, None, _) | None -> [ message ])
    messages

let document_edit document ~start ~length text =
  Wire.object_
    [
      ( "documentChanges",
        Json.array
          [
            Wire.object_
              [
                ( "textDocument",
                  Wire.object_
                    [
                      ("uri", Json.string (Workspace.uri document));
                      ("version", Json.int (Workspace.version document));
                    ] );
                ( "edits",
                  Json.array
                    [
                      Wire.object_
                        [
                          ("range", Wire.range document start length);
                          ("newText", Json.string text);
                        ];
                    ] );
              ];
          ] );
    ]
