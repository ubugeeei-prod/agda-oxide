(* The observer never takes the worktree lock. The detached supervisor owns
 the run lock until the foreground command's exit code is published. *)
let root = ".tools/test_runs"
let latest = Filename.concat root "latest"
let path id name = Filename.concat (Filename.concat root id) name
let log id = path id "progress.log"
let result id = path id "exit"

let publish file text =
  let temporary = file ^ ".tmp" in
  Out_channel.with_open_bin temporary (fun out -> output_string out text);
  Sys.rename temporary file

let read file =
  In_channel.with_open_bin file (fun channel ->
      let n = in_channel_length channel in
      if n = 0 || n > 128 then failwith ("invalid test record: " ^ file);
      really_input_string channel n)

let current () =
  if not (Sys.file_exists latest) then failwith "no background test run";
  read latest

let with_lock name command work =
  let fd =
    Unix.openfile
      (Filename.concat root name)
      [ Unix.O_CREAT; Unix.O_RDWR; Unix.O_CLOEXEC ]
      0o600
  in
  Fun.protect
    ~finally:(fun () -> Unix.close fd)
    (fun () ->
      let rec acquire () =
        try
          Unix.lockf fd command 0;
          true
        with
        | Unix.Unix_error (Unix.EINTR, _, _) -> acquire ()
        | Unix.Unix_error ((Unix.EACCES | Unix.EAGAIN), _, _) -> false
      in
      work (acquire ()))

let hint id =
  Printf.printf
    "  Log     %s\n\
    \  Status  ./x test --status %s\n\
    \  Wait    ./x test --wait %s\n\
     %!"
    (log id) id id

let supervise ready =
  ignore (Unix.setsid ());
  with_lock "active" Unix.F_TLOCK (fun acquired ->
      if not acquired then output_string ready "busy\n"
      else
        let directory = Filename.temp_dir ~temp_dir:root "run_" "" in
        let id = Filename.basename directory in
        let input = Unix.openfile "/dev/null" [ Unix.O_RDONLY ] 0 in
        let output =
          Unix.openfile (log id)
            [ Unix.O_WRONLY; Unix.O_CREAT; Unix.O_EXCL ]
            0o600
        in
        Unix.dup2 input Unix.stdin;
        Unix.dup2 output Unix.stdout;
        Unix.dup2 output Unix.stderr;
        Unix.close input;
        Unix.close output;
        (* The bootstrap can also run this file with the OCaml interpreter. *)
        let prefix =
          if Filename.check_suffix Sys.argv.(0) ".ocaml" then
            [| Sys.executable_name; "-I"; "+unix"; "unix.cma" |]
          else [||]
        in
        (* Only the final --background flag belongs to the supervisor. *)
        let worker = Array.sub Sys.argv 0 (Array.length Sys.argv - 1) in
        let argv = Array.append prefix worker in
        let failed error =
          Printf.eprintf "x: %s\n%!" (Printexc.to_string error);
          output_string ready ("error " ^ log id ^ "\n")
        in
        let pid =
          try
            Unix.create_process Sys.executable_name argv Unix.stdin Unix.stdout
              Unix.stderr
          with error ->
            failed error;
            close_out_noerr ready;
            Unix._exit 1
        in
        (* A disconnected caller must not stop result collection. *)
        ignore (Unix.sigprocmask Unix.SIG_BLOCK [ Sys.sigpipe ]);
        (try
           publish latest id;
           output_string ready (id ^ "\n")
         with error -> failed error);
        close_out_noerr ready;
        let rec wait () =
          match Unix.waitpid [] pid with
          | _, Unix.WEXITED code -> code
          | _, (Unix.WSIGNALED _ | Unix.WSTOPPED _) -> 1
          | exception Unix.Unix_error (Unix.EINTR, _, _) -> wait ()
        in
        publish (result id) (string_of_int (wait ())))

let remaining deadline =
  let seconds = deadline -. Unix.gettimeofday () in
  if seconds <= 0. then
    failwith "test launch not confirmed, check ./x test --status";
  seconds

let launch ~status deadline =
  let reader, writer = Unix.pipe ~cloexec:true () in
  flush_all ();
  match Unix.fork () with
  | 0 ->
      Unix.close reader;
      let ready = Unix.out_channel_of_descr writer in
      (try supervise ready
       with error -> Printf.eprintf "x: %s\n%!" (Printexc.to_string error));
      close_out_noerr ready;
      Unix._exit 0
  | _ -> (
      Unix.close writer;
      let channel = Unix.in_channel_of_descr reader in
      let reply =
        Fun.protect
          ~finally:(fun () -> close_in_noerr channel)
          (fun () ->
            match Unix.select [ reader ] [] [] (remaining deadline) with
            | [], _, _ ->
                failwith "test launch not confirmed, check ./x test --status"
            | _ -> In_channel.input_line channel)
      in
      match reply with
      | Some "busy" ->
          let id = current () in
          if Sys.file_exists (result id) then false
          else (
            status "›" "36" "Native tests already running · no new run started";
            hint id;
            true)
      | Some message when String.starts_with ~prefix:"error " message ->
          failwith
            ("test launch failed, see "
            ^ String.sub message 6 (String.length message - 6))
      | Some id ->
          status "›" "36" ("Native tests started in background · " ^ id);
          hint id;
          true
      | None -> failwith "could not start native tests")

let start ~status ~ensure_directory =
  ensure_directory root;
  (* Reserve missing standard descriptors before opening locks or pipes.
     Otherwise redirecting a closed stdin could release the run lock. *)
  List.iter
    (fun fd ->
      try ignore (Unix.fstat fd)
      with Unix.Unix_error (Unix.EBADF, _, _) ->
        ignore (Unix.openfile "/dev/null" [ Unix.O_RDWR ] 0))
    [ Unix.stdin; Unix.stdout; Unix.stderr ];
  (* Serialize only the handshake so a simultaneous launcher cannot read
     the previous run ID while the supervisor publishes the new one. *)
  let deadline = Unix.gettimeofday () +. 2. in
  let rec attempt () =
    if
      with_lock "launch" Unix.F_TLOCK (fun acquired ->
          acquired && launch ~status deadline)
    then ()
    else (
      Unix.sleepf (min 0.01 (remaining deadline));
      attempt ())
  in
  attempt ()

(* Read a fixed window even if the worker is still appending. Prefer
   whole lines, but keep the tail of a single very long diagnostic. *)
let recent channel buffer =
  let length = in_channel_length channel in
  let count = min length (Bytes.length buffer) in
  seek_in channel (length - count);
  really_input channel buffer 0 count;
  let rec boundary i =
    if i < count && Char.code (Bytes.get buffer i) land 0xc0 = 0x80 then
      boundary (i + 1)
    else i
  in
  let start =
    if count = length then 0
    else
      match Bytes.index_opt buffer '\n' with
      | Some i when i + 1 < count -> i + 1
      | _ ->
          print_string "…";
          boundary 0
  in
  output stdout buffer start (count - start);
  if count > 0 && Bytes.get buffer (count - 1) <> '\n' then print_newline ()

let observe ~status ~wait selected =
  let id = match selected with [] -> current () | id :: _ -> id in
  if
    not
      (String.starts_with ~prefix:"run_" id
      && Filename.basename id = id
      && Sys.file_exists (log id))
  then failwith "unknown test run";
  let finished () =
    if Sys.file_exists (result id) then true
    else if
      with_lock "active" Unix.F_TEST (fun available -> not available)
      && current () = id
    then false
    else if Sys.file_exists (result id) then true
    else failwith ("test run interrupted, see " ^ log id)
  in
  In_channel.with_open_bin (log id) (fun channel ->
      let buffer = Bytes.create 8192 in
      let rec drain () =
        let count = input channel buffer 0 (Bytes.length buffer) in
        if count > 0 then (
          output stdout buffer 0 count;
          drain ())
        else flush stdout
      in
      let rec follow () =
        let done_ = finished () in
        if wait then drain () else recent channel buffer;
        if done_ then
          let text = read (result id) in
          match int_of_string_opt text with
          | Some 0 when text = "0" ->
              status "✓" "32" ("Native tests passed · " ^ id);
              0
          | Some n when n > 0 && n <= 255 && text = string_of_int n ->
              status "✗" "31"
                (Printf.sprintf "Native tests failed · %s · exit %d" id n);
              n
          | _ -> failwith "invalid test exit status"
        else if wait then (
          Unix.sleepf 0.2;
          follow ())
        else (
          status "›" "36" ("Native tests running · " ^ id);
          hint id;
          3)
      in
      follow ())
