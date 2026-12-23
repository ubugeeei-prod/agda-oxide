type status = Exited of int | Signaled of int | Timed_out
type result = { status : status; stdout : string; stderr : string }
type stream = Stdout | Stderr

let within ~directory path =
  String.equal path directory
  || String.starts_with ~prefix:(directory ^ "/") path

let read_file path = In_channel.with_open_bin path In_channel.input_all

let write_file path text =
  Out_channel.with_open_bin path (fun channel ->
      Out_channel.output_string channel text)

let rec make_directories path =
  if path <> "" && path <> "." && not (Sys.file_exists path) then (
    make_directories (Filename.dirname path);
    Sys.mkdir path 0o755)

let rec remove_tree path =
  match (Unix.lstat path).Unix.st_kind with
  | Unix.S_DIR ->
      Sys.readdir path
      |> Array.iter (fun name -> remove_tree (Filename.concat path name));
      Unix.rmdir path
  | _ -> Unix.unlink path

let with_directory action =
  let directory = Filename.temp_file "agx_" "" in
  Sys.remove directory;
  Unix.mkdir directory 0o700;
  Fun.protect
    ~finally:(fun () -> remove_tree directory)
    (fun () -> action directory)

let capture_limit_exceeded () = failwith "Exec.run: capture limit exceeded"

(* Start [program] with its standard streams redirected to the capture files.
   The child holds its own copies, so the parent closes its descriptors as soon
   as the process exists or the spawn fails. *)
let spawn path environment program arguments =
  let descriptors = ref [] in
  let open_file name flags =
    let descriptor = Unix.openfile (path name) flags 0o600 in
    descriptors := descriptor :: !descriptors;
    descriptor
  in
  Fun.protect
    ~finally:(fun () -> List.iter Unix.close !descriptors)
    (fun () ->
      let input = open_file "input" [ Unix.O_RDONLY ] in
      let output = open_file "output" [ Unix.O_WRONLY; Unix.O_CREAT ] in
      let error = open_file "error" [ Unix.O_WRONLY; Unix.O_CREAT ] in
      Unix.create_process_env program (Array.of_list arguments) environment
        input output error)

(* A capture file read from where the previous drain stopped. *)
type reader = {
  stream : stream;
  descriptor : Unix.file_descr;
  mutable received : int;
}

(* Pass every byte the child has written since the previous drain to [emit],
   in order within each stream. *)
let drain ~max_output buffer emit readers =
  List.iter
    (fun reader ->
      let rec read () =
        let length =
          Unix.read reader.descriptor buffer 0 (Bytes.length buffer)
        in
        if length > 0 then (
          if length > max_output - reader.received then
            capture_limit_exceeded ();
          reader.received <- reader.received + length;
          emit reader.stream (Bytes.sub_string buffer 0 length);
          read ())
      in
      read ())
    readers

let check_capture_size path ~max_output name =
  if (Unix.stat (path name)).Unix.st_size > max_output then
    capture_limit_exceeded ()

let captures = [ (Stdout, "output"); (Stderr, "error") ]

(* Open a reader for each capture file. [readers] receives each descriptor as
   soon as it is open, so the caller closes it even if a later open fails. *)
let open_readers path readers =
  List.iter
    (fun (stream, name) ->
      let descriptor = Unix.openfile (path name) [ Unix.O_RDONLY ] 0 in
      readers := { stream; descriptor; received = 0 } :: !readers)
    captures

(* The direct child, killed and reaped at most once. *)
type child = { pid : int; mutable reaped : bool }

let stop child =
  if not child.reaped then (
    (try Unix.kill child.pid Sys.sigkill
     with Unix.Unix_error (Unix.ESRCH, _, _) -> ());
    ignore (Unix.waitpid [] child.pid);
    child.reaped <- true)

(* Split the first 10 ms into five waits for short commands. The extra
   probes check exit and timeout only. Keep capture checks every 10 ms
   and always check both sizes again before reading the final output. *)
let rec wait child ~deadline ~poll ~short_waits =
  match Unix.waitpid [ Unix.WNOHANG ] child.pid with
  | 0, _ ->
      if Unix.gettimeofday () >= deadline then (
        stop child;
        Timed_out)
      else
        let delay = if short_waits > 0 then 0.002 else 0.01 in
        ignore (Unix.select [] [] [] delay);
        let short_waits = max 0 (short_waits - 1) in
        if short_waits = 0 then poll ();
        wait child ~deadline ~poll ~short_waits
  | _, status -> (
      child.reaped <- true;
      match status with
      | Unix.WEXITED code -> Exited code
      | Unix.WSIGNALED signal | Unix.WSTOPPED signal -> Signaled signal)

let environment_with replacements =
  let replaced entry =
    List.exists
      (fun (name, _) -> String.starts_with ~prefix:(name ^ "=") entry)
      replacements
  in
  let assignments =
    List.filter_map
      (fun (name, value) -> Option.map (fun value -> name ^ "=" ^ value) value)
      replacements
  in
  Array.of_list
    (assignments
    @ List.filter
        (fun entry -> not (replaced entry))
        (Array.to_list (Unix.environment ())))

let absolute path =
  if Filename.is_relative path then Filename.concat (Sys.getcwd ()) path
  else path

let in_directory directory action =
  let previous = Sys.getcwd () in
  Unix.chdir directory;
  Fun.protect ~finally:(fun () -> Unix.chdir previous) action

let run ?(environment = Unix.environment ()) ?(input = "") ?(timeout = 30.)
    ?(max_output = 16 * 1024 * 1024) ?on_output arguments =
  if timeout <= 0. || (not (Float.is_finite timeout)) || max_output < 0 then
    invalid_arg "Exec.run: invalid capture limit";
  match arguments with
  | [] -> invalid_arg "Exec.run: missing executable"
  | program :: _ ->
      with_directory (fun directory ->
          let path name = Filename.concat directory name in
          Out_channel.with_open_bin (path "input") (fun channel ->
              output_string channel input);
          let child =
            { pid = spawn path environment program arguments; reaped = false }
          in
          let readers = ref [] in
          let close () =
            stop child;
            List.iter (fun reader -> Unix.close reader.descriptor) !readers
          in
          Fun.protect ~finally:close (fun () ->
              let drain =
                match on_output with
                | None -> ignore
                | Some emit ->
                    open_readers path readers;
                    let buffer = Bytes.create 8192 in
                    fun () -> drain ~max_output buffer emit !readers
              in
              let poll () =
                drain ();
                List.iter
                  (fun (_, name) -> check_capture_size path ~max_output name)
                  captures
              in
              (* Streaming callbacks still run before every exit check. *)
              let short_waits = if Option.is_some on_output then 0 else 5 in
              let deadline = Unix.gettimeofday () +. timeout in
              poll ();
              let status = wait child ~deadline ~poll ~short_waits in
              drain ();
              let read name =
                check_capture_size path ~max_output name;
                In_channel.with_open_bin (path name) In_channel.input_all
              in
              { status; stdout = read "output"; stderr = read "error" }))
