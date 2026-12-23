(* Checked hole fills over the ag2o/ protocol. See interaction_protocol.md. *)

let fills_method = "ag2o/fills"
let auto = "ag2o.auto"
let solve_one = "ag2o.solveOne"
let commands = [ auto; solve_one ]

(* One search at one goal of one document snapshot. *)
type entry = {
  source : Source.t;
  goal : Fill.goal;
  result : (Fill.t, Check.diagnostic) result;
}

type t = { cache : (string, entry list) Hashtbl.t }

let create () = { cache = Hashtbl.create 8 }
let forget t ~uri = Hashtbl.remove t.cache uri
let entries_per_document = 8

let goal_at document ~offset =
  match Workspace.tokens document with
  | Ok tokens -> Fill.goal_at tokens ~offset
  | Error _ -> None

let cached t document (goal : Fill.goal) =
  let source = Workspace.source document in
  List.find_opt
    (fun entry -> entry.source == source && entry.goal.start = goal.start)
    (Option.value ~default:[]
       (Hashtbl.find_opt t.cache (Workspace.uri document)))

let with_checker sync (files @ local) document run =
  let max_steps = Workspace.max_steps (Sync.workspace sync) in
  Sync.with_imports sync files document (fun ~library ~path ~rewind ->
      run (fun ~solve source ->
          Check.run ~library ~max_steps ~solve ~path ~load:(rewind ()) source))

let search t sync (files @ local) document (goal : Fill.goal) =
  match cached t document goal with
  | Some entry -> entry.result
  | None ->
      let source = Workspace.source document in
      let uri = Workspace.uri document in
      let result =
        with_checker sync files document (fun check ->
            Fill.run ~path:uri ~check source ~offset:goal.start)
      in
      let kept =
        List.filteri
          (fun index _ -> index < entries_per_document - 1)
          (Option.value ~default:[] (Hashtbl.find_opt t.cache uri))
      in
      Hashtbl.replace t.cache uri ({ source; goal; result } :: kept);
      result

(* What a fill's check covered: the whole document, or its declaration
   when a later one has an error the document had before. *)
let scope_json (fill : Fill.fill) =
  match fill.scope with
  | Fill.Document -> [ ("scope", Json.string "document") ]
  | Fill.Declaration diagnostic ->
      [
        ("scope", Json.string "declaration");
        ("laterError", Json.string (Wire.bounded_text diagnostic.message));
        ("laterErrorLine", Json.int diagnostic.line);
      ]

let checked_detail (fill : Fill.fill) =
  match fill.scope with
  | Fill.Document -> "checked fill"
  | Fill.Declaration _ -> "fill checked in its declaration"

let rejections rejected =
  Json.array
    (List.map
       (fun (rejection : Fill.rejection) ->
         Wire.object_
           [
             ("text", Json.string rejection.candidate);
             ("reason", Json.string (Wire.bounded_text rejection.reason));
           ])
       rejected)

let fill_json document (goal : Fill.goal) (fill : Fill.fill) =
  Wire.object_
    ([
       ("text", Json.string fill.expression);
       ("replacement", Json.string fill.replacement);
       ("cost", Json.int fill.cost);
       ( "edit",
         Interaction.document_edit document ~start:goal.start
           ~length:goal.length fill.replacement );
     ]
    @ scope_json fill)

let fills t sync (files @ local) document value =
  let offset = Wire.position_offset document (Wire.required value "position") in
  let version = ("version", Json.int (Workspace.version document)) in
  match goal_at document ~offset with
  | None -> Wire.object_ [ version; ("fills", Json.array []) ]
  | Some goal -> (
      let range = ("range", Wire.range document goal.start goal.length) in
      match search t sync files document goal with
      | Error failure ->
          Wire.object_
            [
              version;
              range;
              ("fills", Json.array []);
              ("error", Json.string (Wire.bounded_text failure.message));
            ]
      | Ok result ->
          Wire.object_
            [
              version;
              range;
              ( "fills",
                Json.array (List.map (fill_json document goal) result.fills) );
              ("rejected", rejections result.rejected);
              ("exhausted", Json.bool result.exhausted);
              ("steps", Json.int result.search_steps);
            ])

let command_goal sync (files @ local) workspace arguments =
  let value, document = Wire.command_target workspace arguments in
  let id = Wire.text (Wire.required value "goal") in
  match
    List.find_opt
      (fun goal -> String.equal (Interaction.goal_id goal) id)
      (Sync.goals sync files document).goals
  with
  | None -> Wire.invalid "unknown goal"
  | Some (goal : Goals.goal) -> (
      match goal_at document ~offset:goal.start with
      | Some goal -> (document, goal)
      | None -> Wire.invalid "unknown goal")

let execute t sync (files @ local) workspace command arguments =
  let document, goal = command_goal sync files workspace arguments in
  let edit (fill : Fill.fill) =
    ( document,
      Commands.Edit
        { start = goal.start; length = goal.length; text = fill.replacement } )
  in
  match search t sync files document goal with
  | Error failure -> Wire.failed failure.message
  | Ok { fills = []; _ } ->
      Wire.failed "no checked fill found within the search budget"
  | Ok { fills = [ fill ]; exhausted = false; _ } -> edit fill
  | Ok { fills = fill :: _; _ } ->
      if String.equal command solve_one then
        Wire.failed "no unique checked fill within the search budget"
      else edit fill

let offers_quickfix context =
  match Json.object_member context "only" with
  | None -> true
  | Some (Json.Array kinds) ->
      List.exists
        (fun kind ->
          let kind = Wire.text kind in
          kind = "" || kind = "quickfix")
        kinds
  | Some _ -> Wire.invalid "expected a code action kind array"

let max_quickfixes = 5

let quickfix document (goal : Fill.goal) index (fill : Fill.fill) =
  Wire.object_
    [
      ( "title",
        Json.string (Wire.bounded_text ("Fill goal with " ^ fill.expression)) );
      ("kind", Json.string "quickfix");
      ("isPreferred", Json.bool (index = 0));
      ( "edit",
        Interaction.document_edit document ~start:goal.start ~length:goal.length
          fill.replacement );
    ]

(* A cursor touches a goal at either end; a selection must overlap it. *)
let goal_in_range document ~first ~last =
  if first = last then goal_at document ~offset:first
  else
    match Workspace.tokens document with
    | Error _ -> None
    | Ok tokens ->
        List.find_opt
          (fun (goal : Fill.goal) ->
            goal.start < last && first < goal.start + goal.length)
          (Fill.goals tokens)

let code_actions t sync (files @ local) document value =
  let context = Wire.require_object (Wire.required value "context") in
  let range = Wire.require_object (Wire.required value "range") in
  let first = Wire.position_offset document (Wire.required range "start")
  and last = Wire.position_offset document (Wire.required range "end") in
  let automatic =
    match Json.object_member context "triggerKind" with
    | Some kind -> Wire.integer kind = 2
    | None -> false
  in
  match goal_in_range document ~first ~last with
  | Some goal when offers_quickfix context -> (
      let result =
        if automatic then
          Option.map (fun entry -> entry.result) (cached t document goal)
        else Some (search t sync files document goal)
      in
      match result with
      | Some (Ok result) ->
          List.filteri (fun index _ -> index < max_quickfixes) result.fills
          |> List.mapi (quickfix document goal)
      | Some (Error _) | None -> [])
  | _ -> []

let completion_item document (goal : Fill.goal) ~hole index (fill : Fill.fill) =
  let detail = Printf.sprintf "%s, cost %d" (checked_detail fill) fill.cost in
  Wire.object_
    [
      ("label", Json.string fill.expression);
      ("kind", Json.int 12);
      ("detail", Json.string detail);
      ("sortText", Json.string (Printf.sprintf "%04d" index));
      ("filterText", Json.string hole);
      ( "textEdit",
        Wire.text_edit document ~start:goal.start ~length:goal.length
          fill.replacement );
    ]

let completion t sync (files @ local) document value =
  let offset = Wire.position_offset document (Wire.required value "position") in
  match goal_at document ~offset with
  | None -> Json.null
  | Some goal ->
      let hole =
        Option.value ~default:"?"
          (Source.slice
             (Workspace.source document)
             ~start:goal.start ~length:goal.length)
      in
      let items =
        match search t sync files document goal with
        | Error _ -> []
        | Ok result ->
            List.mapi (completion_item document goal ~hole) result.fills
      in
      Wire.object_
        [ ("isIncomplete", Json.bool false); ("items", Json.array items) ]
