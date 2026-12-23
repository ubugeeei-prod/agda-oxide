let describe, assert_eq, require, contains =
  Test.(describe, assert_eq, require, contains)

(* [ag2o lsp --infoview] end to end: an editor on the standard streams and a
   page on the loopback server share one session. *)

let program =
  match Sys.argv with
  | [| _; program |] ->
      if Filename.is_relative program then
        Filename.concat (Sys.getcwd ()) program
      else program
  | _ -> Test.fail "agx_serve_test expects the ag2o executable"

type editor = { input : out_channel; output : in_channel; pid : int }

let start ?(arguments = [ "--infoview" ]) () =
  let child_in, input = Unix.pipe ~cloexec:true () in
  let output, child_out = Unix.pipe ~cloexec:true () in
  let pid =
    Unix.create_process program
      (Array.of_list (program :: "lsp" :: arguments))
      child_in child_out Unix.stderr
  in
  Unix.close child_in;
  Unix.close child_out;
  {
    input = Unix.out_channel_of_descr input;
    output = Unix.in_channel_of_descr output;
    pid;
  }

let send editor text =
  output_string editor.input (Json_rpc.frame_header (String.length text));
  output_string editor.input text;
  flush editor.input

let receive editor =
  match Json_rpc.read_length (fun () -> input_char editor.output) with
  | None -> Test.fail "the server closed its output"
  | Some length -> Json.parse (really_input_string editor.output length)

let rec receive_method editor name =
  let message = receive editor in
  if Json.member message "method" = Some (Json.string name) then message
  else receive_method editor name

let field value path =
  List.fold_left
    (fun value name ->
      match Json.member value name with
      | Some v -> v
      | None -> Test.fail ("no field " ^ name))
    value path

let connect port =
  let socket = Unix.socket ~cloexec:true Unix.PF_INET Unix.SOCK_STREAM 0 in
  Unix.setsockopt_float socket Unix.SO_RCVTIMEO 20.;
  Unix.connect socket (Unix.ADDR_INET (Unix.inet_addr_loopback, port));
  socket

let write socket text =
  let bytes = Bytes.of_string text in
  ignore (Unix.write socket bytes 0 (Bytes.length bytes))

let read_all socket =
  let buffer = Buffer.create 4096 and chunk = Bytes.create 4096 in
  let rec loop () =
    match Unix.read socket chunk 0 4096 with
    | 0 -> Buffer.contents buffer
    | count ->
        Buffer.add_subbytes buffer chunk 0 count;
        loop ()
  in
  let text = loop () in
  Unix.close socket;
  text

let http port ?(host = Printf.sprintf "127.0.0.1:%d" port) ?(headers = "")
    ?(body = "") method_ target =
  let socket = connect port in
  write socket
    (Printf.sprintf
       "%s %s HTTP/1.1\r\nHost: %s\r\n%sContent-Length: %d\r\n\r\n%s" method_
       target host headers (String.length body) body);
  read_all socket

(* Read the event stream until an event's data satisfies [wanted]. *)
let rec blank_line text k =
  if k + 1 >= String.length text then None
  else if text.[k] = '\n' && text.[k + 1] = '\n' then Some k
  else blank_line text (k + 1)

(* The stream's HTTP head precedes its first event and has no data lines. *)
let rec next_event socket pending wanted =
  match blank_line !pending 0 with
  | Some at ->
      let block = String.sub !pending 0 at in
      pending := String.sub !pending (at + 2) (String.length !pending - at - 2);
      let data =
        String.split_on_char '\n' block
        |> List.filter_map (fun line ->
               if String.starts_with ~prefix:"data: " line then
                 Some (String.sub line 6 (String.length line - 6))
               else None)
        |> String.concat "\n"
      in
      if data <> "" && wanted (Json.parse data) then Json.parse data
      else next_event socket pending wanted
  | _ ->
      let chunk = Bytes.create 4096 in
      let count = Unix.read socket chunk 0 4096 in
      if count = 0 then Test.fail "the event stream ended";
      pending := !pending ^ Bytes.sub_string chunk 0 count;
      next_event socket pending wanted

(* The port and token of the address that the server shows an editor which
   cannot open documents. *)
let shown_address editor =
  let message =
    Json.render
      (field
         (receive_method editor "window/showMessage")
         [ "params"; "message" ])
  in
  let rec find k =
    if String.sub message k 7 = "http://" then k else find (k + 1)
  in
  let start = find 0 in
  let url =
    String.sub message start (String.index_from message start '"' - start)
  in
  Scanf.sscanf url "http://127.0.0.1:%d/#token=%s" (fun port token ->
      (port, token))

let method_is name message =
  Json.member message "method" = Some (Json.string name)

let open_stream port token =
  let events = connect port in
  let pending = ref "" in
  match
    write events
      (Printf.sprintf
         "GET /events?token=%s HTTP/1.1\r\nHost: 127.0.0.1:%d\r\n\r\n" token
         port);
    next_event events pending (method_is "infoview/hello")
  with
  | hello -> (events, pending, hello)
  | exception error ->
      Unix.close events;
      raise error

(* VmSize reports KiB regardless of the kernel's page size. *)
let address_space pid =
  match open_in (Printf.sprintf "/proc/%d/status" pid) with
  | exception Sys_error _ -> None
  | channel ->
      let rec find () =
        match input_line channel with
        | line when String.starts_with ~prefix:"VmSize:" line ->
            Scanf.sscanf line "VmSize: %d kB" (fun kib -> Some (kib * 1024))
        | _ -> find ()
        | exception End_of_file -> Test.fail "missing VmSize in process status"
      in
      Fun.protect ~finally:(fun () -> close_in channel) find

(* Set the soft limit alone, so that it can be raised again. *)
let limit_address_space pid limit =
  Sys.command (Printf.sprintf "prlimit --pid %d --as=%s: 2>/dev/null" pid limit)
  = 0

let () =
  describe "agx_serve" @@ fun it ->
  it "should check a burst of waiting changes once without the infoview"
    (fun () ->
      let editor = start ~arguments:[] () in
      send editor
        {|{"jsonrpc":"2.0","id":1,"method":"initialize","params":{"capabilities":{}}}|};
      ignore (receive editor);
      let text version =
        Json.render
          (Json.string
             (Printf.sprintf "module A where\n\nx%d : Set\\u2081\nx%d = Set\n"
                version version))
      in
      send editor
        (Printf.sprintf
           {|{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{"textDocument":{"uri":"file:///A.agda","languageId":"agda","version":1,"text":%s}}}|}
           (text 1));
      ignore (receive_method editor "textDocument/publishDiagnostics");
      let frame text = Json_rpc.frame_header (String.length text) ^ text in
      let change version =
        frame
          (Printf.sprintf
             {|{"jsonrpc":"2.0","method":"textDocument/didChange","params":{"textDocument":{"uri":"file:///A.agda","version":%d},"contentChanges":[{"text":%s}]}}|}
             version (text version))
      in
      (* One write: every change is waiting when the first is read. *)
      output_string editor.input
        (change 2 ^ change 3 ^ change 4
        ^ frame {|{"jsonrpc":"2.0","id":2,"method":"shutdown"}|});
      flush editor.input;
      let rec published versions =
        let message = receive editor in
        if Json.member message "id" = Some (Json.int 2) then List.rev versions
        else
          match Json.member message "params" with
          | Some params
            when Json.member message "method"
                 = Some (Json.string "textDocument/publishDiagnostics") ->
              published (field params [ "version" ] :: versions)
          | _ -> published versions
      in
      assert_eq
        ~show:(fun versions ->
          String.concat ", " (List.map Json.render versions))
        ~expected:[ Json.int 4 ]
        (published []);
      send editor {|{"jsonrpc":"2.0","method":"exit"}|};
      match Unix.waitpid [] editor.pid with
      | _, Unix.WEXITED 0 -> ()
      | _ -> Test.fail "the session did not exit cleanly");
  it "should serve the infoview beside the editor's session" (fun () ->
      let editor = start () in
      send editor
        {|{"jsonrpc":"2.0","id":1,"method":"initialize","params":{"capabilities":{}}}|};
      let initialized = receive editor in
      require
        (contains (Json.render initialized) "ag2o.openInfoview")
        "the open command is advertised";
      send editor {|{"jsonrpc":"2.0","method":"initialized","params":{}}|};
      let port, token = shown_address editor in
      assert_eq ~expected:64 (String.length token);

      let page = http port "GET" "/" in
      require (String.starts_with ~prefix:"HTTP/1.1 200" page) "page";
      require
        (contains page "Content-Security-Policy: default-src 'none'")
        "policy";
      require (contains page "infoview.js") "script";
      require
        (String.starts_with ~prefix:"HTTP/1.1 403"
           (http port ~host:"evil.example" "GET" "/"))
        "foreign host";
      require
        (String.starts_with ~prefix:"HTTP/1.1 401"
           (http port "GET" "/events?token=wrong"))
        "wrong token";

      let events, pending, hello = open_stream port token in
      let client =
        match field hello [ "params"; "client" ] with
        | Json.String c -> c
        | _ -> ""
      in
      let post body =
        http port "POST" "/rpc" ~body
          ~headers:
            (Printf.sprintf
               "Authorization: Bearer %s\r\n\
                Content-Type: application/json\r\n\
                X-Ag2o-Client: %s\r\n"
               token client)
      in
      require
        (String.starts_with ~prefix:"HTTP/1.1 204"
           (post
              {|{"jsonrpc":"2.0","id":"c","method":"infoview/connect","params":{}}|}))
        "accepted";
      let id_is id message = Json.member message "id" = Some (Json.string id) in
      let connection = next_event events pending (id_is "c") in
      assert_eq ~expected:(Json.bool true)
        (field connection [ "result"; "capabilities"; "infoviewServer" ]);

      (* The editor opens a file; the page follows and asks for its goals. *)
      send editor
        (Printf.sprintf
           {|{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{"textDocument":{"uri":"file:///A.agda","languageId":"agda","version":1,"text":%s}}}|}
           (Json.render
              (Json.string
                 "module A where\n\npostulate T : Set\n\nx : T\nx = ?\n")));
      ignore (next_event events pending (method_is "infoview/cursor"));
      ignore
        (post
           {|{"jsonrpc":"2.0","id":"g","method":"ag2o/goals","params":{"textDocument":{"uri":"file:///A.agda"}}}|});
      (match
         field (next_event events pending (id_is "g")) [ "result"; "goals" ]
       with
      | Json.Array [ goal ] ->
          require
            (contains (Json.render (field goal [ "type"; "text" ])) "T")
            "goal type"
      | _ -> Test.fail "one goal");

      send editor {|{"jsonrpc":"2.0","id":2,"method":"shutdown"}|};
      send editor {|{"jsonrpc":"2.0","method":"exit"}|};
      Unix.close events;
      match Unix.waitpid [] editor.pid with
      | _, Unix.WEXITED 0 -> ()
      | _ -> Test.fail "the session did not exit cleanly");
  it "should close the sockets of refused clients that went away" (fun () ->
      let editor = start () in
      send editor
        {|{"jsonrpc":"2.0","id":1,"method":"initialize","params":{"capabilities":{}}}|};
      ignore (receive editor);
      send editor {|{"jsonrpc":"2.0","method":"initialized","params":{}}|};
      let port, token = shown_address editor in
      (* Wait for each admission. A silent client can hit the request
         timeout while the reset connections are still being drained. *)
      let admitted =
        List.init 32 (fun _ ->
            let events, _, _ = open_stream port token in
            events)
      in
      let refused () =
        require
          (String.starts_with ~prefix:"HTTP/1.1 503" (read_all (connect port)))
          "a client beyond the limit is refused"
      in
      refused ();
      let descriptors = Printf.sprintf "/proc/%d/fd" editor.pid in
      let open_descriptors () =
        if Sys.file_exists descriptors then
          Array.length (Sys.readdir descriptors)
        else 0
      in
      let before = open_descriptors () in
      (* These clients reset at once, so writing the refusal can fail. *)
      for _ = 1 to 500 do
        let socket = connect port in
        Unix.setsockopt_optint socket Unix.SO_LINGER (Some 0);
        Unix.close socket
      done;
      refused ();
      require (open_descriptors () <= before) "every refused socket is closed";
      List.iter Unix.close admitted;
      send editor {|{"jsonrpc":"2.0","id":2,"method":"shutdown"}|};
      send editor {|{"jsonrpc":"2.0","method":"exit"}|};
      match Unix.waitpid [] editor.pid with
      | _, Unix.WEXITED 0 -> ()
      | _ -> Test.fail "the session did not exit cleanly");
  it "should keep accepting after a connection's thread cannot start" (fun () ->
      let editor = start () in
      send editor
        {|{"jsonrpc":"2.0","id":1,"method":"initialize","params":{"capabilities":{}}}|};
      ignore (receive editor);
      send editor {|{"jsonrpc":"2.0","method":"initialized","params":{}}|};
      let port, token = shown_address editor in
      (* The runtime still needs space to allocate and collect during all
         33 refusals. Budget less than a typical 8 MiB thread stack. *)
      let headroom = 4 * 1024 * 1024 in
      (match address_space editor.pid with
      | Some bytes
        when limit_address_space editor.pid (string_of_int (bytes + headroom))
        ->
          (* More clients than the connection limit: none may keep its place. *)
          for _ = 1 to 33 do
            require
              (String.starts_with ~prefix:"HTTP/1.1 503"
                 (read_all (connect port)))
              "a client without a thread is refused"
          done;
          require
            (limit_address_space editor.pid "unlimited")
            "the limit is lifted"
      | Some _ | None -> ());
      let events, _, _ = open_stream port token in
      Unix.close events;
      send editor {|{"jsonrpc":"2.0","id":2,"method":"shutdown"}|};
      send editor {|{"jsonrpc":"2.0","method":"exit"}|};
      match Unix.waitpid [] editor.pid with
      | _, Unix.WEXITED 0 -> ()
      | _ -> Test.fail "the session did not exit cleanly")
