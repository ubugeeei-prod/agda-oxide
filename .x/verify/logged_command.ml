(* Commands that verification runs with retained logs. Arguments never pass
   through a shell. *)

exception Failed of string

let fail message = raise (Failed message)

(* Concise output for logs and AI agents, which [x --output] sets. *)
let compact_output () = Sys.getenv_opt "AGX_DEV_OUTPUT" = Some "compact"
let excerpt_limit () = if compact_output () then 1600 else 8000

let rec make_directory path =
  if path <> "." && not (Sys.file_exists path) then (
    make_directory (Filename.dirname path);
    try Unix.mkdir path 0o755
    with Unix.Unix_error (Unix.EEXIST, _, _) when Sys.is_directory path -> ())

let read_file = Exec.read_file

(* Reserve the directory before naming any logs. An existing PID directory
   belongs to an earlier run, even when it is empty. *)
let reserve_directory pid =
  let root = ".tools/check_logs" in
  make_directory root;
  let name = string_of_int pid in
  let path = Filename.concat root name in
  try
    Unix.mkdir path 0o755;
    path
  with Unix.Unix_error (Unix.EEXIST, _, _) ->
    Filename.temp_dir ~temp_dir:root ~perms:0o755 (name ^ "_") ""

type logs = {
  pid : int;
  workspace : string;
  directory : string;
  mutable number : int;
}

let active_logs = ref None

let current_logs () =
  let pid = Unix.getpid () and workspace = Sys.getcwd () in
  match !active_logs with
  | Some logs when logs.pid = pid && String.equal logs.workspace workspace ->
      logs
  | _ ->
      let logs =
        { pid; workspace; directory = reserve_directory pid; number = 0 }
      in
      active_logs := Some logs;
      logs

let log_directory () = (current_logs ()).directory

(* The path, without an extension, of the next command's logs. *)
let next_log_base () =
  let logs = current_logs () in
  logs.number <- logs.number + 1;
  Printf.sprintf "%s/command_%04d" logs.directory logs.number

(* Fail with the command, its logs, and an excerpt of its output. *)
let failed_with_logs arguments base ~stdout ~stderr =
  fail
    (Printf.sprintf "%s failed; full logs: %s.*.log\n%s"
       (String.concat " " arguments)
       base
       (Progress.failure_excerpt ~limit:(excerpt_limit ()) ~stdout ~stderr))

let spawn_logged arguments =
  let path = next_log_base () ^ ".log" in
  let descriptor =
    Unix.openfile path [ Unix.O_WRONLY; Unix.O_CREAT; Unix.O_TRUNC ] 0o600
  in
  let process =
    Fun.protect
      ~finally:(fun () -> Unix.close descriptor)
      (fun () ->
        Unix.create_process arguments.(0) arguments Unix.stdin descriptor
          descriptor)
  in
  (process, path)

let command_output ~expected arguments status path =
  let output = read_file path in
  match status with
  | Unix.WEXITED code when code = expected -> output
  | _ ->
      let excerpt =
        Progress.failure_excerpt ~limit:(excerpt_limit ()) ~stdout:output
          ~stderr:""
      in
      fail
        (Printf.sprintf "%s failed; expected exit %d; full log: %s\n%s"
           (String.concat " " arguments)
           expected path excerpt)

let run ?(expected = 0) arguments =
  let process, path = spawn_logged (Array.of_list arguments) in
  let _, status = Unix.waitpid [] process in
  command_output ~expected arguments status path

(* Keep both streams of a captured command as evidence, including failed and
   cold-cache requests, and fail unless it exited successfully. *)
let log_and_check arguments (result : Exec.result) =
  let base = next_log_base () in
  List.iter
    (fun (suffix, text) ->
      Out_channel.with_open_bin (base ^ suffix) (fun channel ->
          output_string channel text))
    [ (".stdout.log", result.stdout); (".stderr.log", result.stderr) ];
  if result.status <> Exec.Exited 0 then
    failed_with_logs arguments base ~stdout:result.stdout ~stderr:result.stderr

(* Machine-readable output must never include progress messages from stderr. *)
let run_stdout arguments =
  let result = Exec.run ~timeout:300. ~max_output:8_388_608 arguments in
  log_and_check arguments result;
  result.stdout
