module Cli_io = Agx_cli.Cli_io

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
  else if length > remaining then Error Cli_io.Input_limit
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
    | Some _ when used = limit -> Error Cli_io.Input_limit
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
            Error (Cli_io.Io_error (path ^ ": expected a regular import file"))
          else Result.map Option.some (read_opened channel stat ~limit))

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
                 Agda_lib.path;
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
        if count >= Cli_io.subdirectory_limit then found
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

let read : type a. a Cli_io.input -> limit:int -> (a, Cli_io.read_error) result
    =
 fun input ~limit ->
  try
    match input with
    | Cli_io.Stdin -> read_channel stdin limit
    | Cli_io.File path -> read_file path limit
    | Cli_io.Import path -> read_import path ~limit
    | Cli_io.Canonical_directory path -> (
        match Unix.realpath path with
        | path -> Ok (Some path)
        | exception Unix.Unix_error ((Unix.ENOENT | Unix.ENOTDIR), _, _) ->
            Ok None)
    | Cli_io.Directory path -> list_directory path
    | Cli_io.Subdirectories path -> list_subdirectories path
  with
  | Sys_error message -> Error (Cli_io.Io_error message)
  | Unix.Unix_error (error, _, path) ->
      Error (Cli_io.Io_error (path ^ ": " ^ Unix.error_message error))

(* {1 The language server} *)

let read_lsp_frame () =
  match Json_rpc.read_length (fun () -> input_char stdin) with
  | None -> None
  | Some length -> (
      try Some (really_input_string stdin length)
      with End_of_file ->
        raise (Json_rpc.Framing_error "truncated message body"))

let write_lsp_frame body =
  output_string stdout (Json_rpc.frame_header (String.length body));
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
          read (Cli_io.Import path) ~limit
          |> Result.map_error (function
               | Cli_io.Input_limit -> Check.Import_limit path
               | Cli_io.Io_error message -> Check.Import_read message));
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

(* Keep the same decimal and batch bounds as [ag2o run --nat]. All inputs
   and their results must succeed before the first line is published. *)
let unary_driver ~entry ~call ~print =
  Printf.sprintf
    {|
#include <inttypes.h>
#include <stdio.h>

%s

static int usage(void) {
  fputs("expected 1 to 4096 comma-separated natural numbers\n", stderr);
  return 2;
}

int main(int argc, char **argv) {
  if (argc != 2) return usage();
  const char *p = argv[1];
  const int64_t limit = INT64_MAX / 2;
  int64_t values[4096];
  size_t count = 0;
  for (;;) {
    if (count == 4096 || *p < '0' || *p > '9') return usage();
    int64_t n = 0;
    do {
      int digit = *p++ - '0';
      if (p - argv[1] > 81920 || n > (limit - digit) / 10) return usage();
      n = 10 * n + digit;
    } while (*p >= '0' && *p <= '9');
    values[count++] = n;
    if (!*p) break;
    if (*p++ != ',') return usage();
  }
  for (size_t i = 0; i < count; ++i) {
    values[i] = %s;
    if (values[i] == -2) {
      fputs("natural recursion budget exhausted\n", stderr);
      return 3;
    }
    if (values[i] == -3) {
      fputs("natural arena exhausted\n", stderr);
      return 3;
    }
    if (values[i] < 0) {
      fputs("natural intermediate exceeds the supported range\n", stderr);
      return 1;
    }
  }
  for (size_t i = 0; i < count; ++i)
    if (%s < 0) return 1;
  return fflush(stdout) == EOF;
}
|}
    entry call print

(* A Nat → Bool entry returns 0 or 1. Print the Boolean literals. A program
   that allocates takes an arena of [arena] bytes, reset for each input by
   the entry itself. *)
let driver ~arena ~print =
  if arena = 0 then
    unary_driver ~entry:"extern int64_t agx_entry_nat(int64_t);"
      ~call:"agx_entry_nat(values[i])" ~print
  else
    unary_driver
      ~entry:
        (Printf.sprintf
           "extern int64_t agx_entry_data(int64_t, uint8_t *);\n\
            static uint64_t arena[%d];"
           (arena / 8))
      ~call:"agx_entry_data(values[i], (uint8_t *)arena)" ~print

let natural_print = {|printf("%" PRId64 "\n", values[i])|}
let boolean_print = {|puts(values[i] ? "true" : "false")|}

let write_entry_wrapper path (result : Lower.result_kind) ~arena =
  let closed print =
    Printf.sprintf
      "#include <inttypes.h>\n\
       #include <stdio.h>\n\
       extern int64_t agx_entry(void);\n\
       int main(void) { return %s < 0 || fflush(stdout) == EOF; }\n"
      print
  in
  let source =
    match result with
    | Bool_result -> closed {|puts(agx_entry() ? "true" : "false")|}
    | Nat_result -> closed {|printf("%" PRId64 "\n", agx_entry())|}
    | Nat_function -> driver ~arena ~print:natural_print
    | Bool_function -> driver ~arena ~print:boolean_print
  in
  Out_channel.with_open_bin path (fun channel ->
      Out_channel.output_string channel source)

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

let generated_javascript_line bytes start =
  match String.index_from_opt bytes start '\n' with
  | None -> false
  | Some stop ->
      let line = String.sub bytes start (stop - start) in
      String.starts_with ~prefix:"// Generated by ag2o from the Agda module "
        line
      && String.ends_with ~suffix:". Do not edit." line

let generated_text_header path bytes =
  generated_javascript_line bytes 0
  || (Filename.check_suffix path ".mjs"
     && String.starts_with ~prefix:"// Trusted bindings: " bytes
     &&
     match String.index_opt bytes '\n' with
     | Some stop -> generated_javascript_line bytes (stop + 1)
     | None -> false)
  || Filename.check_suffix path ".d.mts"
     && String.starts_with
          ~prefix:
            "// Generated by ag2o. Do not edit.\n\
             export declare function imports(exports: () => \
             WebAssembly.Exports)"
          bytes

let generated_header path bytes =
  if Filename.check_suffix path ".wasm" then
    Wasm_emit.has_cli_artifact_header bytes
  else generated_text_header path bytes

let generated_file buffer path =
  let has_suffix suffix = Filename.check_suffix path suffix in
  if not (List.exists has_suffix [ ".js"; ".mjs"; ".d.ts"; ".d.mts"; ".wasm" ])
  then None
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
                  if generated_header path (Bytes.sub_string buffer 0 length)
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
        | _ when remaining = 0 -> Error Cli_io.Clean_limit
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
          | Error Cli_io.Input_limit, _ -> Error Cli_io.Clean_limit
          | _ -> Error (Cli_io.Clean_io "could not read the Git index")))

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
  | Sys_error message -> Error (Cli_io.Clean_io message)
  | Unix.Unix_error (error, operation, path) ->
      Error
        (Cli_io.Clean_io
           (Printf.sprintf "%s %s: %s" operation path (Unix.error_message error)))

(* {1 The console and the runtime} *)

let channel = function Cli_io.Stdout -> stdout | Cli_io.Stderr -> stderr

let console : Cli_io.console =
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
  match Agx_cli.Cli.batch_space_overhead Sys.argv ~runtime_parameters with
  | Some space_overhead ->
      Gc.set { (Gc.get ()) with space_overhead };
      (* At the end of each major cycle: decision 0506. *)
      let watch = Agx_cli.Cli.space_overhead_watch () in
      ignore
        (Gc.create_alarm (fun () ->
             Agx_cli.Cli.lowered_space_overhead watch
               ~heap_words:(Gc.quick_stat ()).heap_words
             |> Option.iter (fun space_overhead ->
                    Gc.set { (Gc.get ()) with space_overhead }))
          : Gc.alarm)
  | None -> ()

let main () = exit (Agx_cli.Cli.run ~reader:{ read } ~console Sys.argv)
