(* The native build and test run of a verification: in the foreground with
   live progress, or in the background while the proofs are checked, with
   its streams kept in logs that the native phase replays. *)

type verification = Incremental | Full | Uncached

let fail, read_file = Logged_command.(fail, read_file)

let failed_with_logs, next_log_base =
  Logged_command.(failed_with_logs, next_log_base)

let progress_environment ~mode =
  Exec.environment_with
    (("AGX_TEST_PROGRESS", Some "1")
    :: (if mode = Uncached then [ ("DUNE_CACHE", Some "disabled") ] else []))

let native_label = "Native build and tests"
let native_timeout = 5400.
let native_output_limit = 64 * 1024 * 1024

(* A native build that runs while the proofs are checked. Its streams go to
   retained logs; the native phase replays and follows them afterwards. *)
type background = {
  pid : int;
  arguments : string list;
  base : string;
  started : float;
  mutable status : Unix.process_status option;
}

let start_background ~mode arguments =
  let base = next_log_base () in
  let descriptors = ref [] in
  let open_file path flags =
    let descriptor = Unix.openfile path flags 0o600 in
    descriptors := descriptor :: !descriptors;
    descriptor
  in
  let pid =
    Fun.protect
      ~finally:(fun () -> List.iter Unix.close !descriptors)
      (fun () ->
        let input = open_file "/dev/null" [ Unix.O_RDONLY ] in
        let log suffix =
          open_file (base ^ suffix)
            [ Unix.O_WRONLY; Unix.O_CREAT; Unix.O_TRUNC ]
        in
        let stdout = log ".stdout.log" in
        let stderr = log ".stderr.log" in
        Unix.create_process_env (List.hd arguments) (Array.of_list arguments)
          (progress_environment ~mode)
          input stdout stderr)
  in
  { pid; arguments; base; started = Unix.gettimeofday (); status = None }

(* Interrupt the build so that Dune stops its own children, then reap it. *)
let stop_background background =
  if background.status = None then (
    (try Unix.kill background.pid Sys.sigint
     with Unix.Unix_error (Unix.ESRCH, _, _) -> ());
    let deadline = Unix.gettimeofday () +. 10. in
    let rec reap () =
      match Unix.waitpid [ Unix.WNOHANG ] background.pid with
      | 0, _ when Unix.gettimeofday () < deadline ->
          ignore (Unix.select [] [] [] 0.05);
          reap ()
      | 0, _ ->
          (try Unix.kill background.pid Sys.sigkill
           with Unix.Unix_error (Unix.ESRCH, _, _) -> ());
          ignore (Unix.waitpid [] background.pid)
      | _ -> ()
    in
    reap ();
    background.status <- Some (Unix.WEXITED 130))

let background_failure background =
  let read suffix = read_file (background.base ^ suffix) in
  failed_with_logs background.arguments background.base
    ~stdout:(read ".stdout.log") ~stderr:(read ".stderr.log")

let native_build ~mode ~format =
  let flags =
    match mode with
    | Incremental -> []
    | Full -> [ "--force" ]
    | Uncached -> [ "--force"; "--cache=disabled" ]
  in
  let targets =
    if format then [ "@all"; "@runtest"; "@fmt"; "@lint"; "@@self" ]
    else [ "@runtest" ]
  in
  [ "dune"; "build"; "--no-buffer" ] @ flags @ targets

(* Replay what the concurrent build has written so far, then follow it until
   it exits. The phase reports the build's own elapsed time. *)
let follow_native ?(foreground = false) progress background =
  let label = if foreground then "Native tests" else native_label in
  Progress.start ~persistent:true ~since:background.started progress label;
  if foreground then
    Printf.printf "  Logs  %s/\n%!" (Filename.dirname background.base);
  let readers =
    List.map
      (fun (stream, suffix) ->
        ( stream,
          Unix.openfile (background.base ^ suffix) [ Unix.O_RDONLY ] 0,
          ref 0 ))
      [ (Exec.Stdout, ".stdout.log"); (Exec.Stderr, ".stderr.log") ]
  in
  let close () =
    List.iter (fun (_, descriptor, _) -> Unix.close descriptor) readers
  in
  let buffer = Bytes.create 65536 in
  let drain () =
    List.iter
      (fun (stream, descriptor, received) ->
        let rec read () =
          let length = Unix.read descriptor buffer 0 (Bytes.length buffer) in
          if length > 0 then (
            received := !received + length;
            if !received > native_output_limit then
              fail "native build output exceeded its capture limit";
            Progress.feed progress stream (Bytes.sub_string buffer 0 length);
            read ())
        in
        read ())
      readers
  in
  let rec wait () =
    drain ();
    match background.status with
    | Some status -> status
    | None -> (
        match Unix.waitpid [ Unix.WNOHANG ] background.pid with
        | 0, _ ->
            if Unix.gettimeofday () -. background.started >= native_timeout then (
              stop_background background;
              fail "native build timed out")
            else (
              Progress.native_tick progress;
              ignore (Unix.select [] [] [] 0.02);
              wait ())
        | _, status ->
            background.status <- Some status;
            wait ())
  in
  match Fun.protect ~finally:close wait with
  | Unix.WEXITED 0 ->
      Progress.finish ~empty_detail:"test targets current" progress
  | _ ->
      Progress.fail progress;
      background_failure background
  | exception error ->
      stop_background background;
      Progress.fail progress;
      raise error

let run_native ~mode progress arguments =
  let build = start_background ~mode arguments in
  Fun.protect
    ~finally:(fun () -> stop_background build)
    (fun () -> follow_native ~foreground:true progress build)
