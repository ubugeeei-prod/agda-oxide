(* The language server's process I/O, a part of the executable root beside
   agx.ml: framed messages on the standard streams and, on request, the
   infoview's loopback server. One thread reads the editor, one accepts
   connections, one serves each connection, and the calling thread alone
   runs the session and writes to the editor. *)

module JsonRpc = Json_rpc
module Bridge = Infoview_bridge.Bridge
module Routes = Infoview_bridge.Routes

(* {1 Bounded queues between threads} *)

type 'a channel = {
  items : 'a Queue.t;
  limit : int;
  lock : Mutex.t;
  filled : Condition.t;
  drained : Condition.t;
}

let channel limit =
  {
    items = Queue.create ();
    limit;
    lock = Mutex.create ();
    filled = Condition.create ();
    drained = Condition.create ();
  }

(* Wait for room: the editor's reader slows down rather than drop input. *)
let send channel item =
  Mutex.protect channel.lock (fun () ->
      while Queue.length channel.items >= channel.limit do
        Condition.wait channel.drained channel.lock
      done;
      Queue.push item channel.items;
      Condition.signal channel.filled)

(* Refuse when full: pages are told to retry instead. *)
let offer channel item =
  Mutex.protect channel.lock (fun () ->
      Queue.length channel.items < channel.limit
      &&
      (Queue.push item channel.items;
       Condition.signal channel.filled;
       true))

(* Whether the oldest waiting item satisfies [test], without taking it. *)
let next_is channel test =
  Mutex.protect channel.lock (fun () ->
      match Queue.peek_opt channel.items with
      | Some item -> test item
      | None -> false)

let receive channel =
  Mutex.protect channel.lock (fun () ->
      while Queue.is_empty channel.items do
        Condition.wait channel.filled channel.lock
      done;
      let item = Queue.pop channel.items in
      Condition.signal channel.drained;
      item)

(* {1 The editor's stream} *)

type event =
  | Input of Bridge.input
  | Editor_closed
  | Editor_failed of exn * Printexc.raw_backtrace

(* The editor's bytes go through an owned buffer rather than [stdin], so
   the session can tell whether the next message is already waiting. One
   thread reads at a time: the session thread, then the reader thread once
   the loopback server runs, which takes over between two messages. *)
type editor = { bytes : Bytes.t; mutable start : int; mutable stop : int }

let editor = { bytes = Bytes.create 65536; start = 0; stop = 0 }

let rec refill () =
  match Unix.read Unix.stdin editor.bytes 0 (Bytes.length editor.bytes) with
  | count ->
      editor.start <- 0;
      editor.stop <- count;
      count
  | exception Unix.Unix_error (Unix.EINTR, _, _) -> refill ()

let read_byte () =
  if editor.start = editor.stop && refill () = 0 then raise End_of_file;
  let byte = Bytes.get editor.bytes editor.start in
  editor.start <- editor.start + 1;
  byte

let read_body length =
  let body = Bytes.create length in
  let rec fill offset =
    if offset < length then (
      if editor.start = editor.stop && refill () = 0 then
        raise (JsonRpc.Framing_error "truncated message body");
      let count = min (length - offset) (editor.stop - editor.start) in
      Bytes.blit editor.bytes editor.start body offset count;
      editor.start <- editor.start + count;
      fill (offset + count))
  in
  fill 0;
  Bytes.unsafe_to_string body

let read_frame () = Option.map read_body (JsonRpc.read_length read_byte)

(* Whether bytes of another message are waiting: buffered, or readable now.
   A host where standard input cannot be polled reports none. *)
let editor_ready () =
  editor.start < editor.stop
  ||
  match Unix.select [ Unix.stdin ] [] [] 0. with
  | [], _, _ -> false
  | _ -> true
  | exception Unix.Unix_error _ -> false

let write_frame body =
  output_string stdout (JsonRpc.frame_header (String.length body));
  output_string stdout body;
  Stdlib.flush stdout

let next_editor_event () =
  match read_frame () with
  | None -> Editor_closed
  | Some body -> Input (Bridge.Editor body)
  | exception error -> Editor_failed (error, Printexc.get_raw_backtrace ())

let rec read_editor events =
  match next_editor_event () with
  | Input _ as event ->
      send events event;
      read_editor events
  | last -> send events last

(* {1 The loopback server} *)

let max_connections = 32
let max_queued = 1024
let idle_seconds = 15.

type page = { outbox : string option channel; fd : Unix.file_descr }

type server = {
  config : Routes.config;
  pages : (int, page) Hashtbl.t;
  lock : Mutex.t;
  mutable next_page : int;
  mutable connections : int;
}

let close fd = try Unix.close fd with Unix.Unix_error _ -> ()

let rec write_all fd bytes offset =
  if offset < Bytes.length bytes then
    let written = Unix.write fd bytes offset (Bytes.length bytes - offset) in
    write_all fd bytes (offset + written)

let write fd text = write_all fd (Bytes.of_string text) 0

(* Read until the head is complete; the rest is the start of the body. *)
let read_head fd =
  let buffer = Bytes.create 4096 in
  let rec more received =
    match Http.head_end received with
    | Some length ->
        Result.map
          (fun request ->
            ( request,
              String.sub received length (String.length received - length) ))
          (Result.map_error
             (function Http.Too_large -> 431 | Http.Malformed _ -> 400)
             (Http.parse_head (String.sub received 0 length)))
    | None when String.length received >= Http.max_head_bytes -> Error 431
    | None ->
        let count = Unix.read fd buffer 0 (Bytes.length buffer) in
        if count = 0 then Error 400
        else more (received ^ Bytes.sub_string buffer 0 count)
  in
  more ""

let read_body fd start length =
  let body = Buffer.create length in
  Buffer.add_string body (String.sub start 0 (min length (String.length start)));
  let buffer = Bytes.create 65536 in
  while Buffer.length body < length do
    let count =
      Unix.read fd buffer 0
        (min (Bytes.length buffer) (length - Buffer.length body))
    in
    if count = 0 then raise End_of_file;
    Buffer.add_subbytes body buffer 0 count
  done;
  Buffer.contents body

(* Write a page's events until its stream fails or the session drops it. *)
let stream server events fd =
  let page = { outbox = channel max_queued; fd } in
  let id =
    Mutex.protect server.lock (fun () ->
        server.next_page <- server.next_page + 1;
        Hashtbl.replace server.pages server.next_page page;
        server.next_page)
  in
  let rec loop () =
    match receive page.outbox with
    | Some event ->
        write fd event;
        loop ()
    | None -> ()
  in
  Fun.protect
    ~finally:(fun () ->
      Mutex.protect server.lock (fun () -> Hashtbl.remove server.pages id);
      send events (Input (Bridge.Closed id)))
    (fun () ->
      write fd Routes.stream_head;
      send events (Input (Bridge.Opened id));
      try loop () with Unix.Unix_error _ | Sys_error _ -> ())

let serve_connection server events fd =
  Unix.setsockopt_float fd Unix.SO_RCVTIMEO 10.;
  Unix.setsockopt_float fd Unix.SO_SNDTIMEO 10.;
  match read_head fd with
  | Error status -> write fd (Routes.refuse status)
  | Ok (request, start) -> (
      match Routes.route server.config request with
      | Routes.Respond response -> write fd response
      | Routes.Events -> stream server events fd
      | Routes.Message { client; length } ->
          let body = read_body fd start length in
          if offer events (Input (Bridge.Page (client, body))) then
            write fd Routes.accepted
          else write fd (Routes.refuse 503))

(* Take a place among the served connections, if one is free. *)
let admit server =
  Mutex.protect server.lock (fun () ->
      server.connections < max_connections
      &&
      (server.connections <- server.connections + 1;
       true))

let release server =
  Mutex.protect server.lock (fun () ->
      server.connections <- server.connections - 1)

let connection server events fd =
  Fun.protect
    ~finally:(fun () ->
      release server;
      close fd)
    (fun () ->
      try serve_connection server events fd
      with Unix.Unix_error _ | Sys_error _ | End_of_file -> ())

(* The client can have gone away already. The socket is closed all the same. *)
let refuse_connection fd =
  Fun.protect
    ~finally:(fun () -> close fd)
    (fun () -> try write fd (Routes.refuse 503) with Unix.Unix_error _ -> ())

(* The thread owns the socket and its place. When the system cannot start
   one, both are given back here. *)
let start_connection server events fd =
  match Thread.create (connection server events) fd with
  | (_ : Thread.t) -> ()
  | exception (Sys_error _ | Out_of_memory) ->
      release server;
      refuse_connection fd

let rec accept server events socket =
  match Unix.accept ~cloexec:true socket with
  | fd, _ ->
      if admit server then start_connection server events fd
      else refuse_connection fd;
      accept server events socket
  | exception
      Unix.Unix_error
        ((Unix.EINTR | Unix.ECONNABORTED | Unix.EMFILE | Unix.ENFILE), _, _) ->
      Thread.delay 0.05;
      accept server events socket

(* Streams with nothing to say still write a comment now and then, which
   finds the pages that went away. *)
let rec keep_alive server =
  Thread.delay idle_seconds;
  let pages =
    Mutex.protect server.lock (fun () ->
        Hashtbl.fold (fun _ page acc -> page :: acc) server.pages [])
  in
  List.iter
    (fun page -> ignore (offer page.outbox (Some (Http.comment "ping"))))
    pages;
  keep_alive server

(* 256 random bits from the system, as hexadecimal. *)
let random_token () =
  let bytes =
    try
      In_channel.with_open_bin "/dev/urandom" (fun channel ->
          really_input_string channel 32)
    with Sys_error _ | End_of_file ->
      let state = Random.State.make_self_init () in
      String.init 32 (fun _ -> Char.chr (Random.State.int state 256))
  in
  String.concat ""
    (List.init 32 (fun k -> Printf.sprintf "%02x" (Char.code bytes.[k])))

let listen events =
  (* A page that closes its tab must not end the session. *)
  (try Sys.Safe.set_signal Sys.sigpipe Sys.Signal_ignore
   with Invalid_argument _ -> ());
  let socket = Unix.socket ~cloexec:true Unix.PF_INET Unix.SOCK_STREAM 0 in
  Unix.bind socket (Unix.ADDR_INET (Unix.inet_addr_loopback, 0));
  Unix.listen socket 16;
  let port =
    match Unix.getsockname socket with
    | Unix.ADDR_INET (_, port) -> port
    | _ -> 0
  in
  let server =
    {
      config = { port; token = random_token () };
      pages = Hashtbl.create 8;
      lock = Mutex.create ();
      next_page = 0;
      connections = 0;
    }
  in
  ignore (Thread.create (fun () -> accept server events socket) () : Thread.t);
  ignore (Thread.create keep_alive server : Thread.t);
  server

let deliver server page body =
  match
    Mutex.protect server.lock (fun () -> Hashtbl.find_opt server.pages page)
  with
  | None -> ()
  | Some page ->
      (* A page that cannot keep up is closed; its tab reconnects. *)
      if not (offer page.outbox (Some (Http.event body))) then (
        ignore (offer page.outbox None);
        try Unix.shutdown page.fd Unix.SHUTDOWN_ALL
        with Unix.Unix_error _ -> ())

(* {1 The session} *)

let run ~infoview ~files ~provider session =
  let bridge = Bridge.create ~open_on_start:infoview session in
  let events = channel 256 in
  let server = ref None in
  (* Carry out the bridge's outputs in order; [Some status] once the
     session exited. *)
  let rec perform = function
    | [] -> None
    | Bridge.To_editor body :: rest ->
        write_frame body;
        perform rest
    | Bridge.To_page (page, body) :: rest ->
        Option.iter (fun server -> deliver server page body) !server;
        perform rest
    | Bridge.Listen :: rest -> (
        match listen events with
        | started ->
            (* From now on pages speak too: a reader thread takes over the
               editor's stream, between two of its messages. *)
            ignore (Thread.create read_editor events : Thread.t);
            server := Some started;
            perform
              (Bridge.listening bridge ~url:(Routes.url started.config) @ rest)
        | exception Unix.Unix_error (error, _, _) ->
            prerr_endline
              ("ag2o: the infoview server did not start: "
             ^ Unix.error_message error);
            perform rest)
    | Bridge.Exit status :: _ -> Some status
  in
  (* Until the server starts, the session thread reads the editor itself,
     as a session without the infoview always does, keeping at most one
     message it read ahead. *)
  let ahead = ref None in
  let next () =
    match !ahead with
    | Some event ->
        ahead := None;
        event
    | None ->
        if Option.is_some !server then receive events else next_editor_event ()
  in
  let change = function
    | Input (Bridge.Editor body) -> Schedule.is_change_body body
    | Input _ | Editor_closed | Editor_failed _ -> false
  in
  (* Whether a change is waiting right behind the current message. *)
  let change_waiting () =
    match !ahead with
    | Some event -> change event
    | None when Option.is_some !server -> next_is events change
    | None ->
        editor_ready ()
        &&
        let event = next_editor_event () in
        ahead := Some event;
        change event
  in
  let rec loop () =
    match next () with
    | Editor_closed -> 1
    | Editor_failed (error, backtrace) ->
        Printexc.raise_with_backtrace error backtrace
    | Input input -> (
        (* A change directly followed by another waiting change is checked
           with the later one: typing is checked once per burst. *)
        let defer = change_waiting () in
        match perform (Bridge.step ~files ~provider ~defer bridge input) with
        | Some status -> status
        | None -> loop ())
  in
  loop ()
