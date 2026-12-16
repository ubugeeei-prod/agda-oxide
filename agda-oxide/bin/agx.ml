module Io = Agx_cli.Cli_io

(* The process root: every channel, file, directory, environment, process,
   and clock operation of the command line lives here. *)

(* {1 Reading sources} *)

(* The runtime allocates a fresh byte array for every call. *)
external create_owned_bytes : int -> bytes @ unique @@ portable
  = "caml_create_bytes"

(* The channel fills the checked slice during the call and keeps no reference
   to the buffer. This is the runtime operation behind [Stdlib.input]. *)
external input_slice : in_channel -> bytes @ local -> int -> int -> int
  @@ portable = "caml_ml_input"

let[@zero_alloc strict] publish_bytes (bytes @ unique) =
  Bytes.unsafe_to_string bytes

let copy_source (input @ local) length =
  let bytes = create_owned_bytes length in
  Bytes.blit input 0 (borrow_ bytes) 0 length;
  Source.of_string (publish_bytes bytes)

let rec fill_source channel (bytes @ local) ~used ~length =
  if used = length then used
  else
    let count = input_slice channel bytes used (length - used) in
    if count = 0 then used
    else fill_source channel bytes ~used:(used + count) ~length

let rec read_chunks channel limit build buffer =
  let remaining = limit - Build.length build in
  let length =
    input channel buffer 0 (min (Bytes.length buffer) (remaining + 1))
  in
  if length = 0 then Ok (Source.of_string (Build.contents build))
  else if length > remaining then Error Io.Input_limit
  else (
    Build.append_bytes_slice build buffer ~start:0 ~length;
    read_chunks channel limit build buffer)

let read_channel channel limit =
  let build = Build.create ~initial_capacity:(min 4096 limit) ~limit in
  let buffer = Bytes.create (max 1 (min 65536 limit)) in
  read_chunks channel limit build buffer

let read_sized channel ~length ~limit =
  let bytes = create_owned_bytes length in
  let used = fill_source channel (borrow_ bytes) ~used:0 ~length in
  if used < length then Ok (copy_source (borrow_ bytes) used)
  else
    (* A file can change after the size was read. *)
    match In_channel.input_char channel with
    | None -> Ok (Source.of_string (publish_bytes bytes))
    | Some _ when used = limit -> Error Io.Input_limit
    | Some byte ->
        let build = Build.create ~initial_capacity:(used + 1) ~limit in
        Build.append_bytes_slice build bytes ~start:0 ~length:used;
        let buffer = Bytes.create (min 65536 limit) in
        Bytes.set buffer 0 byte;
        Build.append_bytes_slice build buffer ~start:0 ~length:1;
        read_chunks channel limit build buffer

(* A regular file whose size fits the limit is read into one buffer of that
   size. Other inputs are read in chunks. *)
let read_opened channel (stat : Unix.LargeFile.stats) ~limit =
  if
    stat.st_kind = Unix.S_REG && stat.st_size > 0L
    && stat.st_size <= Int64.of_int limit
  then read_sized channel ~length:(Int64.to_int stat.st_size) ~limit
  else read_channel channel limit

let read_file path limit =
  if limit < 0 || limit > Sys.max_string_length then
    invalid_arg "read_file: source byte limit";
  In_channel.with_open_bin path (fun channel ->
      match Unix.LargeFile.fstat (Unix.descr_of_in_channel channel) with
      | stat -> read_opened channel stat ~limit
      | exception Unix.Unix_error _ -> read_channel channel limit)

let read_import path ~limit =
  match
    Unix.openfile path [ Unix.O_RDONLY; Unix.O_NONBLOCK; Unix.O_CLOEXEC ] 0
  with
  | exception Unix.Unix_error (Unix.ENOENT, _, _) -> Ok None
  | fd ->
      let channel =
        match Unix.in_channel_of_descr fd with
        | channel -> channel
        | exception error ->
            Unix.close fd;
            raise error
      in
      Fun.protect
        ~finally:(fun () -> close_in_noerr channel)
        (fun () ->
          let stat = Unix.LargeFile.fstat fd in
          if stat.st_kind <> Unix.S_REG then
            Error (Io.Io_error (path ^ ": expected a regular import file"))
          else Result.map Option.some (read_opened channel stat ~limit))

module AgdaLib = Agda_lib

(* A directory's library files, for finding the library that owns a module.
   As in Agda, a directory that cannot be listed for lack of permission ends
   the search. At most a few names are kept: two already make the directory
   ambiguous. *)
let list_directory path =
  match Unix.realpath path with
  | exception
      Unix.Unix_error
        ((Unix.ENOENT | Unix.ENOTDIR | Unix.EACCES | Unix.EPERM), _, _) ->
      Ok None
  | path -> (
      match Unix.opendir path with
      | exception Unix.Unix_error ((Unix.EACCES | Unix.EPERM), _, _) -> Ok None
      | handle ->
          let is_library name =
            Filename.check_suffix name ".agda-lib"
            &&
            match Unix.stat (Filename.concat path name) with
            | stat -> stat.st_kind = Unix.S_REG
            | exception Unix.Unix_error _ -> false
          in
          let rec entries found =
            match Unix.readdir handle with
            | exception End_of_file -> found
            | name ->
                if List.length found < 8 && is_library name then
                  entries (name :: found)
                else entries found
          in
          let library_files =
            Fun.protect
              ~finally:(fun () -> Unix.closedir handle)
              (fun () -> entries [])
          in
          let parent = Filename.dirname path in
          Ok
            (Some
               {
                 AgdaLib.path;
                 parent =
                   (if String.equal parent path then None else Some parent);
                 library_files = List.sort String.compare library_files;
               }))

(* The subdirectories beside a library, where its dependencies may be. *)
let list_subdirectories path =
  match Unix.opendir path with
  | exception
      Unix.Unix_error
        ((Unix.ENOENT | Unix.ENOTDIR | Unix.EACCES | Unix.EPERM), _, _) ->
      Ok []
  | handle ->
      let is_directory name =
        (not (String.equal name "." || String.equal name ".."))
        &&
        match Unix.stat (Filename.concat path name) with
        | stat -> stat.st_kind = Unix.S_DIR
        | exception Unix.Unix_error _ -> false
      in
      let rec entries count found =
        if count >= Io.subdirectory_limit then found
        else
          match Unix.readdir handle with
          | exception End_of_file -> found
          | name ->
              if is_directory name then entries (count + 1) (name :: found)
              else entries count found
      in
      Ok
        (List.sort String.compare
           (Fun.protect
              ~finally:(fun () -> Unix.closedir handle)
              (fun () -> entries 0 [])))

let read : type a. a Io.input -> limit:int -> (a, Io.read_error) result =
 fun input ~limit ->
  try
    match input with
    | Io.Stdin -> read_channel stdin limit
    | Io.File path -> read_file path limit
    | Io.Import path -> read_import path ~limit
    | Io.Canonical_directory path -> (
        match Unix.realpath path with
        | path -> Ok (Some path)
        | exception Unix.Unix_error ((Unix.ENOENT | Unix.ENOTDIR), _, _) ->
            Ok None)
    | Io.Directory path -> list_directory path
    | Io.Subdirectories path -> list_subdirectories path
    | Io.Environment name -> Ok (Sys.getenv_opt name)
    | Io.Executable -> Ok (Unix.realpath Sys.executable_name)
    | Io.Entry path -> (
        match Unix.stat path with
        | { st_kind = Unix.S_DIR; _ } -> Ok Io.Directory
        | { st_kind = Unix.S_REG; _ } -> (
            match Unix.access path [ Unix.X_OK ] with
            | () -> Ok Io.Executable_file
            | exception Unix.Unix_error _ -> Ok Io.Regular_file)
        | _ -> Ok Io.Other_entry
        | exception Unix.Unix_error ((Unix.ENOENT | Unix.ENOTDIR), _, _) ->
            Ok Io.Missing)
  with
  | Sys_error message -> Error (Io.Io_error message)
  | Unix.Unix_error (error, _, path) ->
      Error (Io.Io_error (path ^ ": " ^ Unix.error_message error))

(* {1 The language server} *)

module JsonRpc = Json_rpc

let read_lsp_frame () =
  match JsonRpc.read_length (fun () -> input_char stdin) with
  | None -> None
  | Some length -> (
      try Some (really_input_string stdin length)
      with End_of_file ->
        raise (JsonRpc.Framing_error "truncated message body"))

let write_lsp_frame body =
  output_string stdout (JsonRpc.frame_header (String.length body));
  output_string stdout body;
  Stdlib.flush stdout

let serve_lsp includes =
  let workspace = Workspace.create ~hash_seed:(Random.bits ()) () in
  let includes =
    let cwd = Sys.getcwd () in
    List.map
      (fun path ->
        if Filename.is_relative path then Filename.concat cwd path else path)
      includes
  in
  let files : Lsp.files =
    {
      includes;
      read =
        (fun path ~limit ->
          read (Io.Import path) ~limit
          |> Result.map_error (function
               | Io.Input_limit -> Check.Import_limit path
               | Io.Io_error message -> Check.Import_read message));
    }
  in
  Lsp.run (Lsp.create ~workspace ()) ~files ~next:read_lsp_frame
    ~send:write_lsp_frame

(* {1 Linking a host executable} *)

let rec wait_for_child pid =
  match Unix.waitpid [] pid with
  | _, status -> status
  | exception Unix.Unix_error (Unix.EINTR, _, _) -> wait_for_child pid

let rec create_link_directory parent attempts =
  let path =
    Filename.concat parent
      (Printf.sprintf ".agx-link-%d-%08x" (Unix.getpid ()) (Random.bits ()))
  in
  match Unix.mkdir path 0o700 with
  | () -> path
  | exception Unix.Unix_error (Unix.EEXIST, _, _) when attempts > 1 ->
      create_link_directory parent (attempts - 1)

let remove_link_file path =
  try Unix.unlink path with Unix.Unix_error (Unix.ENOENT, _, _) -> ()

module CliLink = Agx_cli.Cli_link

let write_entry_wrapper path result ~arena =
  Out_channel.with_open_bin path (fun channel ->
      Out_channel.output_string channel (CliLink.wrapper_source result ~arena))

let run_host_linker ~wrapper ~object_path ~program =
  let arguments = [| "cc"; "-o"; program; wrapper; object_path |] in
  let pid =
    Unix.create_process "cc" arguments Unix.stdin Unix.stderr Unix.stderr
  in
  match wait_for_child pid with
  | Unix.WEXITED 0 -> Ok ()
  | Unix.WEXITED status ->
      Error (Printf.sprintf "host cc exited with status %d" status)
  | Unix.WSIGNALED signal | Unix.WSTOPPED signal ->
      Error (Printf.sprintf "host cc interrupted by signal %d" signal)

let link ~output (object_file : Lower.object_file) =
  let output =
    if Filename.is_relative output then Filename.concat (Sys.getcwd ()) output
    else output
  in
  try
    let directory = create_link_directory (Filename.dirname output) 16 in
    let wrapper = Filename.concat directory "main.c" in
    let object_path = Filename.concat directory "entry.o" in
    let program = Filename.concat directory "program" in
    Fun.protect
      ~finally:(fun () ->
        List.iter remove_link_file [ wrapper; object_path; program ];
        Unix.rmdir directory)
      (fun () ->
        write_entry_wrapper wrapper object_file.result_kind
          ~arena:object_file.arena;
        Out_channel.with_open_bin object_path (fun channel ->
            output_string channel object_file.bytes);
        match run_host_linker ~wrapper ~object_path ~program with
        | Error _ as failure -> failure
        | Ok () ->
            Unix.link program output;
            Ok ())
  with
  | Sys_error message -> Error message
  | Unix.Unix_error (error, operation, path) ->
      Error
        (Printf.sprintf "%s %s: %s" operation path (Unix.error_message error))

(* Each file is written beside its final path and renamed into place, so a
   reader never sees a partial module. *)
let write_files files =
  let write (path, bytes) =
    let temporary =
      Printf.sprintf "%s.agx-%d-%08x" path (Unix.getpid ()) (Random.bits ())
    in
    match
      Out_channel.with_open_bin temporary (fun channel ->
          Out_channel.output_string channel bytes);
      Unix.rename temporary path
    with
    | () -> Ok ()
    | exception Sys_error message ->
        remove_link_file temporary;
        Error message
    | exception Unix.Unix_error (error, operation, _) ->
        remove_link_file temporary;
        Error
          (Printf.sprintf "%s %s: %s" operation path (Unix.error_message error))
  in
  List.fold_left
    (fun result file -> Result.bind result (fun () -> write file))
    (Ok ()) files

(* {1 Removing generated files} *)

let path_status path =
  match Unix.LargeFile.lstat path with
  | status -> Some status
  | exception Unix.Unix_error (Unix.ENOENT, _, _) -> None

let same_regular_file (before : Unix.LargeFile.stats)
    (after : Unix.LargeFile.stats) =
  after.st_kind = Unix.S_REG
  && before.st_dev = after.st_dev
  && before.st_ino = after.st_ino
  && before.st_size = after.st_size
  && before.st_mtime = after.st_mtime
  && before.st_ctime = after.st_ctime

module CliClean = Agx_cli.Cli_clean

let generated_file buffer path =
  if not (CliClean.candidate path) then None
  else
    match path_status path with
    | Some before when before.st_kind = Unix.S_REG -> (
        match
          Unix.openfile path
            [ Unix.O_RDONLY; Unix.O_NONBLOCK; Unix.O_CLOEXEC ]
            0
        with
        | exception Unix.Unix_error (Unix.ENOENT, _, _) -> None
        | fd ->
            Fun.protect
              ~finally:(fun () -> Unix.close fd)
              (fun () ->
                if not (same_regular_file before (Unix.LargeFile.fstat fd)) then
                  None
                else
                  let length = Unix.read fd buffer 0 (Bytes.length buffer) in
                  if CliClean.generated path (Bytes.sub_string buffer 0 length)
                  then Some (path, before)
                  else None))
    | Some _ | None -> None

let generated_files () =
  let handle = Unix.opendir "." in
  Fun.protect
    ~finally:(fun () -> Unix.closedir handle)
    (fun () ->
      let header = Bytes.create 4096 in
      let rec collect remaining files =
        match Unix.readdir handle with
        | exception End_of_file -> Ok (List.sort compare files)
        | _ when remaining = 0 -> Error Io.Clean_limit
        | name ->
            let files =
              match generated_file header name with
              | Some file -> file :: files
              | None -> files
            in
            collect (remaining - 1) files
      in
      collect 65_536 [])

type git_location = Outside_git | In_worktree | In_git_metadata

let rec git_location directory =
  if Filename.basename directory = ".git" then In_git_metadata
  else
    match path_status (Filename.concat directory ".git") with
    | Some _ -> In_worktree
    | None ->
        let parent = Filename.dirname directory in
        if parent = directory then Outside_git else git_location parent

let git_index () =
  (* Use the worktree's own index even when the caller exported Git overrides. *)
  let environment =
    Unix.environment () |> Array.to_list
    |> List.filter (fun value -> not (String.starts_with ~prefix:"GIT_" value))
    |> Array.of_list
  in
  let input, output = Unix.pipe ~cloexec:true () in
  let channel =
    match Unix.in_channel_of_descr input with
    | channel -> channel
    | exception error ->
        Unix.close input;
        Unix.close output;
        raise error
  in
  Fun.protect
    ~finally:(fun () -> close_in_noerr channel)
    (fun () ->
      let pid =
        Fun.protect
          ~finally:(fun () -> Unix.close output)
          (fun () ->
            Unix.create_process_env "git"
              [| "git"; "ls-files"; "--cached"; "-z"; "--"; "." |]
              environment Unix.stdin output Unix.stderr)
      in
      match read_channel channel (16 * 1024 * 1024) with
      | exception error ->
          close_in_noerr channel;
          ignore (wait_for_child pid);
          raise error
      | result -> (
          close_in_noerr channel;
          match (result, wait_for_child pid) with
          | Ok source, Unix.WEXITED 0 -> Ok (Source.bytes source)
          | Error Io.Input_limit, _ -> Error Io.Clean_limit
          | _ -> Error (Io.Clean_io "could not read the Git index")))

let removable_files files =
  if files = [] then Ok []
  else
    match git_location (Sys.getcwd ()) with
    | Outside_git -> Ok files
    | In_git_metadata -> Ok []
    | In_worktree ->
        Result.map
          (fun index ->
            let tracked = Hashtbl.create 32 in
            let tracked_files = Hashtbl.create 32 in
            let identity (status : Unix.LargeFile.stats) =
              (status.st_dev, status.st_ino)
            in
            List.iter
              (fun path ->
                if path <> "" && not (String.contains path '/') then (
                  Hashtbl.replace tracked path ();
                  match path_status path with
                  | Some status when status.st_kind = Unix.S_REG ->
                      Hashtbl.replace tracked_files (identity status) ()
                  | Some _ | None -> ()))
              (String.split_on_char '\000' index);
            (* Git can report a different spelling on a case-folding filesystem. *)
            List.filter
              (fun (name, status) ->
                not
                  (Hashtbl.mem tracked name
                  || Hashtbl.mem tracked_files (identity status)))
              files)
          (git_index ())

let remove_generated (path, before) =
  match path_status path with
  | Some after when same_regular_file before after -> (
      match Unix.unlink path with
      | () -> Some path
      | exception Unix.Unix_error (Unix.ENOENT, _, _) -> None)
  | Some _ | None -> None

let clean ~dry_run =
  try
    Result.bind (generated_files ()) removable_files
    |> Result.map
         (if dry_run then List.map fst else List.filter_map remove_generated)
  with
  | Sys_error message -> Error (Io.Clean_io message)
  | Unix.Unix_error (error, operation, path) ->
      Error
        (Io.Clean_io
           (Printf.sprintf "%s %s: %s" operation path (Unix.error_message error)))

(* {1 Editor setup} *)

let host_result operation =
  match operation () with
  | value -> Ok value
  | exception Sys_error message -> Error message
  | exception Unix.Unix_error (error, operation, path) ->
      Error
        (Printf.sprintf "%s %s: %s" operation path (Unix.error_message error))

let rec make_directories path =
  match Unix.mkdir path 0o755 with
  | () | (exception Unix.Unix_error (Unix.EEXIST, _, _)) -> ()
  | exception Unix.Unix_error (Unix.ENOENT, _, _)
    when Filename.dirname path <> path ->
      make_directories (Filename.dirname path);
      make_directories path

let remove_entry path =
  match Unix.lstat path with
  | exception Unix.Unix_error (Unix.ENOENT, _, _) -> ()
  | { st_kind = Unix.S_DIR; _ } -> (
      try Unix.rmdir path
      with Unix.Unix_error ((Unix.ENOTEMPTY | Unix.EEXIST), _, _) -> ())
  | _ -> Unix.unlink path

(* Input and output go through private files, so neither side can fill a
   pipe and wait for the other. *)
let spawn ~merge (process : Io.process) =
  let input = Filename.temp_file "ag2o-editor" ".in" in
  let output = Filename.temp_file "ag2o-editor" ".out" in
  Fun.protect
    ~finally:(fun () -> List.iter remove_link_file [ input; output ])
    (fun () ->
      Out_channel.with_open_bin input (fun channel ->
          Out_channel.output_string channel process.input);
      let stdin = Unix.openfile input [ Unix.O_RDONLY; Unix.O_CLOEXEC ] 0 in
      let stdout = Unix.openfile output [ Unix.O_WRONLY; Unix.O_CLOEXEC ] 0 in
      let pid =
        Fun.protect
          ~finally:(fun () -> List.iter Unix.close [ stdin; stdout ])
          (fun () ->
            Unix.create_process process.program
              (Array.of_list (process.program :: process.arguments))
              stdin stdout
              (if merge then stdout else Unix.stderr))
      in
      let deadline = Unix.gettimeofday () +. process.timeout in
      let rec wait () =
        match Unix.waitpid [ Unix.WNOHANG ] pid with
        | 0, _ when Unix.gettimeofday () > deadline ->
            Unix.kill pid Sys.sigkill;
            ignore (wait_for_child pid);
            Io.Timed_out
        | 0, _ ->
            Unix.sleepf 0.005;
            wait ()
        | _, Unix.WEXITED code -> Io.Exited code
        | _, (Unix.WSIGNALED signal | Unix.WSTOPPED signal) ->
            Io.Signaled signal
        | exception Unix.Unix_error (Unix.EINTR, _, _) -> wait ()
      in
      let status = wait () in
      In_channel.with_open_bin output (fun channel ->
          let length = Int64.to_int (In_channel.length channel) in
          let output =
            In_channel.really_input_string channel
              (min length process.output_limit)
          in
          { Io.status; output = Option.value output ~default:"" }))

let run_process process = host_result (fun () -> spawn ~merge:true process)

let exchange_lsp process messages =
  let frame message =
    let body = Json.render message in
    JsonRpc.frame_header (String.length body) ^ body
  in
  let input = String.concat "" (List.map frame messages) in
  Result.bind
    (host_result (fun () -> spawn ~merge:false { process with input }))
    (fun { Io.output; _ } ->
      let next = ref 0 in
      let byte () =
        if !next >= String.length output then raise End_of_file
        else (
          incr next;
          output.[!next - 1])
      in
      let rec replies found =
        match JsonRpc.read_length byte with
        | None -> Ok (List.rev found)
        | Some length when !next + length <= String.length output ->
            let body = String.sub output !next length in
            next := !next + length;
            replies (Json.parse body :: found)
        | Some _ -> Error "the server's output ends inside a message"
        | exception (JsonRpc.Framing_error message | Json.Error { message; _ })
          ->
            Error message
      in
      replies [])

(* {1 The console and the runtime} *)

module Cli = Agx_cli.Cli

let channel = function Io.Stdout -> stdout | Io.Stderr -> stderr

let console : Io.console =
  {
    write = (fun stream text -> output_string (channel stream) text);
    flush = (fun stream -> Stdlib.flush (channel stream));
    stderr_is_terminal = (fun () -> Unix.isatty Unix.stderr);
    use_binary_streams =
      (fun () ->
        set_binary_mode_in stdin true;
        set_binary_mode_out stdout true);
    serve_lsp;
    link;
    write_files;
    clean;
    make_directories =
      (fun path -> host_result (fun () -> make_directories path));
    remove_entry = (fun path -> host_result (fun () -> remove_entry path));
    run_process;
    exchange_lsp;
  }

(* One-shot checks run with more major-heap headroom than long-lived
   sessions, and with less once the major heap is large. A space overhead the
   user gives the runtime takes precedence. *)
let () =
  let runtime_parameters =
    match Sys.getenv_opt "OCAMLRUNPARAM" with
    | Some _ as parameters -> parameters
    | None -> Sys.getenv_opt "CAMLRUNPARAM"
  in
  match Cli.batch_space_overhead Sys.argv ~runtime_parameters with
  | Some space_overhead ->
      Gc.set { (Gc.get ()) with space_overhead };
      (* At the end of each major cycle: decision 0506. *)
      let watch = Cli.space_overhead_watch () in
      ignore
        (Gc.create_alarm (fun () ->
             Cli.lowered_space_overhead watch
               ~heap_words:(Gc.quick_stat ()).heap_words
             |> Option.iter (fun space_overhead ->
                    Gc.set { (Gc.get ()) with space_overhead }))
          : Gc.alarm)
  | None -> ()

let main () = exit (Cli.run ~reader:{ read } ~console Sys.argv)
