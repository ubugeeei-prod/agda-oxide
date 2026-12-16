(* The messages a serial session has read ahead, in arrival order. *)

type kind = Change | Cancel of Json.t | Request of Json.t | Other

type item = {
  body : string;
  value : Json.t option;
  kind : kind;
  mutable cancelled : bool;
}

type t = {
  items : item Queue.t;
  max_messages : int;
  max_bytes : int;
  mutable bytes : int;
}

let cancelled_code = -32800

let create ?(max_messages = 1024) ?(max_bytes = 64 * 1024 * 1024) () =
  if max_messages < 1 || max_bytes < 0 then
    invalid_arg "Schedule.create: invalid bound";
  { items = Queue.create (); max_messages; max_bytes; bytes = 0 }

let has_room queue =
  Queue.length queue.items < queue.max_messages && queue.bytes < queue.max_bytes

let is_empty queue = Queue.is_empty queue.items

(* Only the members the queue acts on are read; the session validates the
   message when it handles it. *)
let kind value =
  let method_ = Json.member value "method" and id = Json.member value "id" in
  match (method_, id) with
  | Some (Json.String "textDocument/didChange"), None -> Change
  | Some (Json.String "$/cancelRequest"), None -> (
      match
        Option.bind (Json.member value "params") (fun params ->
            Json.member params "id")
      with
      | Some ((Json.Number _ | Json.String _) as id) -> Cancel id
      | _ -> Other)
  | Some (Json.String _), Some ((Json.Number _ | Json.String _) as id) ->
      Request id
  | _ -> Other

let is_change value = kind value = Change

let is_change_body body =
  match Json.parse body with
  | value -> is_change value
  | exception (Json.Error _ | Json.Resource_exhausted) -> false

let push queue body =
  let value =
    match Json.parse body with
    | value -> Some value
    | exception (Json.Error _ | Json.Resource_exhausted) -> None
  in
  let kind = match value with Some value -> kind value | None -> Other in
  (match kind with
  | Cancel id ->
      Queue.iter
        (fun item ->
          match item.kind with
          | Request queued when queued = id -> item.cancelled <- true
          | Request _ | Change | Cancel _ | Other -> ())
        queue.items
  | Change | Request _ | Other -> ());
  queue.bytes <- queue.bytes + String.length body;
  Queue.push { body; value; kind; cancelled = false } queue.items

type next =
  | Message of { body : string; value : Json.t option; defer : bool }
  | Cancelled of Json.t

let pop queue =
  match Queue.take_opt queue.items with
  | None -> None
  | Some item -> (
      queue.bytes <- queue.bytes - String.length item.body;
      match item.kind with
      | Request id when item.cancelled -> Some (Cancelled id)
      | Change | Request _ | Cancel _ | Other ->
          let defer =
            item.kind = Change
            &&
            match Queue.peek_opt queue.items with
            | Some { kind = Change; _ } -> true
            | Some _ | None -> false
          in
          Some (Message { body = item.body; value = item.value; defer }))
