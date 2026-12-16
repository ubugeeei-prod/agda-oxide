(* The state and requests of the ag2o/ extension in one language server
   session. See interaction_protocol.md. *)

type t = {
  (* Whether the client declared the extension, which asks for its
     notifications. *)
  mutable client : bool;
  (* Whether the client applies [workspace/applyEdit] requests, and the
     commands waiting for its answer, by the request's id. *)
  mutable apply_edit : bool;
  mutable pending_edits : (string * Json.t) list;
  mutable next_edit : int;
  (* By open document, the diagnostics last published for it. *)
  published : (string, Json.t list) Hashtbl.t;
  (* Checked hole fills by document snapshot and goal. *)
  synthesis : Synthesize.t;
}

let create () =
  {
    client = false;
    apply_edit = false;
    pending_edits = [];
    next_edit = 0;
    published = Hashtbl.create 8;
    synthesis = Synthesize.create ();
  }

let synthesis session = session.synthesis
let abbreviations_method = "ag2o/abbreviations"
let goals_method = "ag2o/goals"
let infoview_method = "ag2o/infoview"
let execute_method = "workspace/executeCommand"

let methods =
  [
    abbreviations_method;
    goals_method;
    infoview_method;
    execute_method;
    Synthesize.fills_method;
  ]

let serves name = List.mem name methods
let command_names = Commands.names @ Synthesize.commands
let commands () = Json.array (List.map Json.string command_names)

let capabilities () =
  Wire.object_
    [
      ("version", Json.int 1);
      ("infoview", Json.bool true);
      ("abbreviations", Json.bool true);
      ("goalDiffs", Json.bool true);
      ("synthesis", Json.bool true);
      ("commands", commands ());
    ]

let configure session capabilities =
  session.apply_edit <-
    Json.object_member
      (Wire.object_path capabilities [ "workspace" ])
      "applyEdit"
    = Some (Json.bool true);
  session.client <-
    Option.is_some
      (Json.object_member
         (Wire.object_path capabilities [ "experimental" ])
         "ag2o")

let open_document workspace value = snd (Wire.document workspace value)

(* Send the edit for the client to apply and answer the command once it
   replies, or return the edit unapplied to a client that cannot. *)
let edit session ~id ~reply command document ~start ~length text =
  let edit = Interaction.document_edit document ~start ~length text in
  if session.apply_edit then (
    let edit_id = "ag2o-edit-" ^ string_of_int session.next_edit in
    session.next_edit <- session.next_edit + 1;
    (* Keep the latest few waiting commands. *)
    session.pending_edits <-
      List.filteri
        (fun index _ -> index < 16)
        ((edit_id, id) :: session.pending_edits);
    [
      Json_rpc.call ~id:(Json.string edit_id) ~method_:"workspace/applyEdit"
        (Wire.object_ [ ("label", Json.string command); ("edit", edit) ]);
    ])
  else reply (Wire.object_ [ ("applied", Json.bool false); ("edit", edit) ])

let serve session sync (files @ local) workspace ~method_ ~id request =
  let reply value = [ Json_rpc.response ~id value ] in
  if method_ = abbreviations_method then reply (Input.json ())
  else
    let params = Wire.params request in
    if method_ = goals_method then
      let document = open_document workspace params in
      reply
        (Interaction.goals
           ?previous:(Sync.previous_goals sync document)
           (Sync.goals sync files document)
           document)
    else if method_ = infoview_method then
      let document = open_document workspace params in
      reply
        (Interaction.infoview
           ~result:(Sync.goals sync files document)
           ~navigation:(fun () -> Sync.navigation sync files document)
           ~published:
             (Option.value ~default:[]
                (Hashtbl.find_opt session.published (Workspace.uri document)))
           document params)
    else if method_ = Synthesize.fills_method then
      reply
        (Synthesize.fills session.synthesis sync files
           (open_document workspace params)
           params)
    else
      let command = Wire.text (Wire.required params "command") in
      if not (List.mem command command_names) then
        Wire.invalid ("unknown command: " ^ Wire.bounded_text command);
      let arguments = Json.object_member params "arguments" in
      let document, outcome =
        if List.mem command Synthesize.commands then
          Synthesize.execute session.synthesis sync files workspace command
            arguments
        else Commands.execute sync files workspace command arguments
      in
      match outcome with
      | Commands.Display text ->
          reply (Wire.object_ [ ("result", Interaction.display text) ])
      | Commands.Edit { start; length; text } ->
          edit session ~id ~reply command document ~start ~length text

(* The client's answer to [workspace/applyEdit] completes the command that
   asked for it. *)
let response session value =
  match (Json.member value "method", Json.member value "id") with
  | None, Some (Json.String id) when List.mem_assoc id session.pending_edits ->
      let command = List.assoc id session.pending_edits in
      session.pending_edits <- List.remove_assoc id session.pending_edits;
      let applied =
        match Json.member value "result" with
        | Some result -> Json.member result "applied" = Some (Json.bool true)
        | None -> false
      in
      Some
        [
          Json_rpc.response ~id:command
            (Wire.object_ [ ("applied", Json.bool applied) ]);
        ]
  | _ -> None

(* Remember what each document's diagnostics are, for the infoview, and
   follow each versioned publication with [ag2o/didCheck] for a client of
   the extension. *)
let after_publish session workspace messages =
  List.iter
    (fun message ->
      match Interaction.published message with
      | Some (uri, Some _, diagnostics) ->
          Hashtbl.replace session.published uri diagnostics
      | Some (uri, None, _) -> Hashtbl.remove session.published uri
      | None -> ())
    messages;
  if session.client then Interaction.did_check workspace messages else messages
