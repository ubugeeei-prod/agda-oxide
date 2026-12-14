(* Developer orchestration only. None of these processes are part of agx's
   compiler pipeline or distributed runtime. Arguments never pass through a shell. *)

let contains text fragment =
  let length = String.length fragment in
  let rec search position =
    position + length <= String.length text
    && (String.sub text position length = fragment || search (position + 1))
  in
  search 0

exception Failed of string

let fail message = raise (Failed message)
let log_number = ref 0

type verification = Incremental | Full | Uncached

(* Concise output for logs and AI agents, which [x --output] sets. *)
let compact_output () = Sys.getenv_opt "AGX_DEV_OUTPUT" = Some "compact"
let excerpt_limit () = if compact_output () then 1600 else 8000

let make_progress () =
  let mode = if compact_output () then Progress.Compact else Rich in
  let interactive = Unix.isatty Unix.stdout in
  let preference =
    match Sys.getenv_opt "AGX_DEV_COLOR" with
    | Some "always" -> Progress.Always
    | Some "never" -> Never
    | _ -> Auto
  in
  let color =
    Progress.color_enabled preference ~interactive
      ~no_color:(Sys.getenv_opt "NO_COLOR" <> None)
      ~term:(Sys.getenv_opt "TERM")
  in
  Progress.create ~mode ~interactive ~color
    ~write:(fun text ->
      print_string text;
      flush stdout)
    ()

let phase ?(announce = false) progress label action =
  Progress.start ~announce progress label;
  match action () with
  | detail -> Progress.finish ~detail progress
  | exception error ->
      Progress.fail progress;
      raise error

(* A phase without a detail to report. *)
let audit ?announce progress label check =
  phase ?announce progress label (fun () ->
      check ();
      "")

let rec make_directory path =
  if path <> "." && not (Sys.file_exists path) then (
    make_directory (Filename.dirname path);
    Unix.mkdir path 0o755)

let read_file = Exec.read_file
let log_directory () = Printf.sprintf ".tools/check_logs/%d" (Unix.getpid ())

(* The path, without an extension, of the next command's logs. *)
let next_log_base () =
  incr log_number;
  let directory = log_directory () in
  make_directory directory;
  Printf.sprintf "%s/command_%04d" directory !log_number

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

let progress_environment ~mode =
  Exec.environment_with
    (("AGX_TEST_PROGRESS", Some "1")
    :: (if mode = Uncached then [ ("DUNE_CACHE", Some "disabled") ] else []))

let native_label = "Build and test native targets"
let native_timeout = 5400.
let native_output_limit = 64 * 1024 * 1024

let run_native ~mode progress arguments =
  Progress.start progress native_label;
  let environment = progress_environment ~mode in
  try
    let result =
      Exec.run ~environment ~timeout:native_timeout
        ~max_output:native_output_limit ~on_output:(Progress.feed progress)
        arguments
    in
    log_and_check arguments result;
    Progress.finish progress
  with error ->
    Progress.fail progress;
    raise error

let fixtures_from_manifest () =
  match Manifest.parse (Manifest.read ()) with
  | Ok fixtures -> fixtures
  | Error message -> fail message
  | exception Failure message -> fail message

let sorted_entries directory =
  Sys.readdir directory |> Array.to_list |> List.sort String.compare

let rec files path =
  if path = ".x/fixtures" then []
  else if Sys.is_directory path then
    sorted_entries path
    |> List.concat_map (fun name ->
           if List.mem name [ ".git"; "_build"; "__pycache__" ] then []
           else files (Filename.concat path name))
  else [ path ]

let with_extension extension path = Filename.remove_extension path ^ extension
let suffix extension path = Filename.check_suffix path extension

let implementation_roots =
  [ "lib"; "agda-oxide"; ".x" ] |> List.filter Sys.file_exists

(* The checkout of a fixture is the pinned revision, unchanged, with its
   reviewed notices, entrypoints, and compatibility roots. *)
let check_fixture (fixture : Manifest.fixture) =
  let git arguments =
    run ([ "git"; "-C"; fixture.path ] @ arguments) |> String.trim
  in
  if git [ "rev-parse"; "HEAD" ] <> fixture.revision then
    fail ("fixture revision: " ^ fixture.name);
  let gitlink = run [ "git"; "ls-files"; "--stage"; "--"; fixture.path ] in
  if
    not
      (String.starts_with ~prefix:("160000 " ^ fixture.revision ^ " ") gitlink)
  then fail ("fixture gitlink: " ^ fixture.name);
  if git [ "diff"; "HEAD"; "--" ] <> "" then
    fail ("modified fixture: " ^ fixture.name);
  if git [ "ls-files"; "--others"; "--exclude-standard" ] <> "" then
    fail ("untracked fixture input: " ^ fixture.name);
  List.iter
    (fun (notice, hash) ->
      let output = run [ "sha256sum"; Filename.concat fixture.path notice ] in
      if not (String.starts_with ~prefix:(hash ^ " ") output) then
        fail ("fixture notice changed: " ^ notice))
    fixture.notices;
  List.iter
    (fun entrypoint ->
      if not (Sys.file_exists (Filename.concat fixture.path entrypoint)) then
        fail ("missing entrypoint: " ^ entrypoint))
    fixture.entrypoints;
  List.iter
    (fun root ->
      let path = Filename.concat fixture.path root in
      if not (Sys.file_exists path && Sys.is_directory path) then
        fail ("missing compatibility root: " ^ path))
    fixture.coverage_roots;
  git [ "ls-files"; "-z"; "--"; "*.agda"; "*.lagda"; "*.lagda.*" ]
  |> String.split_on_char '\000'
  |> List.filter (fun path -> path <> "")
  |> List.iter (fun relative ->
         let source = Filename.concat fixture.path relative in
         (* A tracked editor lock can end in .agda. Never dereference it.
            Corpus enumeration independently requires regular source blobs. *)
         if
           (Unix.lstat source).st_kind = Unix.S_REG
           && contains (read_file source) "SPDX-License-Identifier:"
         then
           if not (List.mem_assoc relative fixture.notices) then
             fail ("unreviewed file-level license: " ^ source))

let check_fixtures () =
  let fixtures = fixtures_from_manifest () in
  List.iter check_fixture fixtures;
  List.length fixtures

let implementation path = suffix ".ml" path && not (suffix "_test.ml" path)

(* A module is tested by [name_test.ml] or by a [name_test.sh] script. *)
let tested implementation =
  Sys.file_exists (with_extension "_test.ml" implementation)
  || Sys.file_exists (with_extension "_test.sh" implementation)

let implementations () =
  let implementations =
    List.concat_map files implementation_roots |> List.filter implementation
  in
  if implementations = [] then fail "no implementations discovered";
  implementations

(* Lemmas that specifications share. Every specification check can import
   them through one extra include directory, and every proof stamp covers
   them. The library is optional so that a workspace without it still
   checks. *)
let proof_prelude = "lib/proof_prelude"
let proof_prelude_source = "lib/proof_prelude/proof_prelude.agda"
let has_proof_prelude () = Sys.file_exists proof_prelude_source

(* The include directories of one specification: its own directory, then
   the prelude. *)
let proof_includes path =
  let directory = Filename.dirname path in
  if has_proof_prelude () && directory <> proof_prelude then
    [ directory; proof_prelude ]
  else [ directory ]

let proof_targets () =
  let prelude =
    if has_proof_prelude () then (
      if not (contains (read_file proof_prelude_source) "--safe") then
        fail ("specification does not declare --safe: " ^ proof_prelude_source);
      [ proof_prelude_source ])
    else []
  in
  prelude
  @ List.map
      (fun implementation ->
        let specification = with_extension ".agda" implementation in
        if not (Sys.file_exists specification) then
          fail ("missing colocated proof: " ^ implementation);
        if not (tested implementation) then
          fail ("missing module tests: " ^ implementation);
        if not (contains (read_file specification) "--safe") then
          fail ("specification does not declare --safe: " ^ specification);
        specification)
      (implementations ())

(* A proof result is reused only when every input its invocation can read is
   unchanged: the resolved checker, the argument vector, and each Agda source
   under its include directories, the prelude included. A stamp is written only after Agda exits 0, so
   failed, interrupted, and unfinished checks always run again. *)
let proof_cache = ".tools/check_cache/agda"

let agda_source path =
  suffix ".agda" path || contains (Filename.basename path) ".lagda"

let resolve_program program =
  if String.contains program '/' then Some program
  else
    Option.value ~default:"" (Sys.getenv_opt "PATH")
    |> String.split_on_char ':'
    |> List.find_map (fun directory ->
           let candidate =
             Filename.concat (if directory = "" then "." else directory) program
           in
           if Sys.file_exists candidate && not (Sys.is_directory candidate) then
             Some candidate
           else None)

(* Read the sources visible through one include directory. Each call reads
   the files again, so a later call observes edits made in between. *)
let proof_inputs include_directory =
  files include_directory |> List.filter agda_source
  |> List.concat_map (fun path -> [ path; Digest.to_hex (Digest.file path) ])

(* [proof_inputs] of each directory, read once. *)
let read_proof_inputs () =
  let observed = Hashtbl.create 32 in
  fun directory ->
    match Hashtbl.find_opt observed directory with
    | Some inputs -> inputs
    | None ->
        let inputs = proof_inputs directory in
        Hashtbl.add observed directory inputs;
        inputs

(* The sources one specification check can read, through [proof_includes]. *)
let specification_inputs inputs path =
  List.concat_map inputs (proof_includes path)

let agda_invocation agda path =
  [
    agda;
    "--no-libraries";
    "--ignore-interfaces";
    "--safe";
    "--without-K";
    "--double-check";
  ]
  @ List.concat_map (fun directory -> [ "-i"; directory ]) (proof_includes path)
  @ [ path ]

(* The paths of each directory in order, largest group first. *)
let directory_groups paths =
  let module Directories = Map.Make (String) in
  List.fold_right
    (fun path groups ->
      Directories.update (Filename.dirname path)
        (function None -> Some [ path ] | Some paths -> Some (path :: paths))
        groups)
    paths Directories.empty
  |> Directories.bindings |> List.map snd
  |> List.sort (fun left right ->
         Int.compare (List.length right) (List.length left))

let proof_key ~checker arguments inputs =
  Digest.to_hex
    (Digest.string
       (String.concat "\000"
          (("agx-proof-cache-v1" :: checker :: arguments) @ inputs)))

let proof_checker agda =
  match resolve_program agda with
  | Some path -> path ^ "\000" ^ Digest.to_hex (Digest.file path)
  | None -> fail ("Agda executable not found: " ^ agda)

let proof_workers () =
  match Sys.getenv_opt "AGX_PROOF_JOBS" with
  | None -> min 8 (Domain.recommended_domain_count ())
  | Some text -> (
      match int_of_string_opt text with
      | Some jobs when jobs >= 1 && jobs <= 16 -> jobs
      | _ -> fail "AGX_PROOF_JOBS must be between 1 and 16")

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

(* Check each group of sources, one source per directory at a time: Agda
   resolves local imports there and can write their interface files as well.
   [on_pass] receives each source that checks. A failed concurrent
   [background] build stops the run; any other status of it is kept for the
   native phase. *)
let run_proof_groups ?background progress ~invocation ~completed ~total ~on_pass
    groups =
  let completed = ref completed in
  let pending = groups |> List.to_seq |> Queue.of_seq in
  let workers = proof_workers () in
  let active = Hashtbl.create workers in
  let stop () =
    Hashtbl.iter
      (fun pid _ ->
        try Unix.kill pid Sys.sigkill
        with Unix.Unix_error (Unix.ESRCH, _, _) -> ())
      active;
    Hashtbl.iter (fun pid _ -> ignore (Unix.waitpid [] pid)) active
  in
  Fun.protect ~finally:stop (fun () ->
      while !completed < total do
        while Hashtbl.length active < workers && not (Queue.is_empty pending) do
          match Queue.take pending with
          | [] -> assert false
          | path :: rest ->
              let arguments = invocation path in
              let pid, log = spawn_logged (Array.of_list arguments) in
              Hashtbl.add active pid (path, rest, arguments, log)
        done;
        let pid, status = Unix.waitpid [] (-1) in
        match background with
        | Some background when pid = background.pid ->
            background.status <- Some status;
            if status <> Unix.WEXITED 0 then background_failure background
        | _ -> (
            match Hashtbl.find_opt active pid with
            | None -> ()
            | Some (path, rest, arguments, log) ->
                Hashtbl.remove active pid;
                ignore (command_output ~expected:0 arguments status log);
                on_pass path;
                incr completed;
                Progress.update progress ~completed:!completed ~total
                  (Filename.basename path);
                if rest <> [] then Queue.add rest pending)
      done)

let check_proofs ?background ~mode progress agda =
  phase ~announce:true progress "Check specifications with Agda" (fun () ->
      let targets = proof_targets () in
      let total = List.length targets in
      let checker = lazy (proof_checker agda) in
      let invocation = agda_invocation agda in
      let inputs = read_proof_inputs () in
      let stamp inputs path =
        Filename.concat proof_cache
          (proof_key ~checker:(Lazy.force checker)
             (List.tl (invocation path))
             inputs)
      in
      let unchanged, changed =
        if mode = Uncached then ([], targets)
        else
          List.partition
            (fun path ->
              let key = stamp (specification_inputs inputs path) path in
              mode = Incremental && Sys.file_exists key)
            targets
      in
      (* Record a success only when the sources still match the inputs that
         were read before Agda started; an edit during the run is checked
         again next time. *)
      let passed = ref [] in
      let record () =
        let current = read_proof_inputs () in
        List.iter
          (fun path ->
            let now = specification_inputs current path in
            if now = specification_inputs inputs path then
              Out_channel.with_open_bin (stamp now path) ignore)
          !passed
      in
      let reused = List.length unchanged in
      if mode <> Uncached && changed <> [] then make_directory proof_cache;
      Fun.protect
        ~finally:(fun () ->
          (* A stamp that cannot be written only means the proof runs again. *)
          if mode <> Uncached then try record () with Sys_error _ -> ())
        (fun () ->
          run_proof_groups ?background progress ~invocation ~completed:reused
            ~total
            ~on_pass:(fun path -> passed := path :: !passed)
            (directory_groups changed));
      if reused = 0 then Printf.sprintf "%d safe specifications" total
      else Printf.sprintf "%d safe specifications · %d unchanged" total reused)

let check_licenses () =
  let metadata =
    run_stdout
      [
        "cargo";
        "metadata";
        "--manifest-path";
        "lib/cranelift/Cargo.toml";
        "--locked";
        "--format-version";
        "1";
      ]
  in
  let notices = read_file "lib/cranelift/notices.md" in
  match
    Cargo.check ~read:read_file
      ~files:(fun directory -> Sys.readdir directory |> Array.to_list)
      ~metadata ~notices
  with
  | Ok count -> count
  | Error message -> fail ("Cranelift license audit: " ^ message)

let check_toolchain progress =
  phase progress "Check toolchain and licenses" (fun () ->
      if not (contains (run [ "ocamlopt"; "-help" ]) "-extension-universe") then
        fail "native checks require OxCaml. Run nix run .#x -- setup.";
      let compiler = String.trim (run [ "ocamlopt"; "-version" ]) in
      let packages = check_licenses () in
      ignore
        (run
           [
             "cargo";
             "fmt";
             "--manifest-path";
             "lib/cranelift/Cargo.toml";
             "--check";
           ]);
      Printf.sprintf "OxCaml %s · %d locked packages" compiler packages)

let native_build ~mode ~format =
  let flags =
    match mode with
    | Incremental -> []
    | Full -> [ "--force" ]
    | Uncached -> [ "--force"; "--cache=disabled" ]
  in
  [ "dune"; "build"; "--no-buffer" ]
  @ flags @ [ "@all"; "@runtest" ]
  @ if format then [ "@fmt"; "@lint"; "@@self" ] else []

(* Replay what the concurrent build has written so far, then follow it until
   it exits. The phase reports the build's own elapsed time. *)
let follow_native progress background =
  Progress.start ~since:background.started progress native_label;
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
              ignore (Unix.select [] [] [] 0.02);
              wait ())
        | _, status ->
            background.status <- Some status;
            wait ())
  in
  match Fun.protect ~finally:close wait with
  | Unix.WEXITED 0 -> Progress.finish progress
  | _ -> background_failure background
  | exception error ->
      stop_background background;
      raise error

let check_native progress ~mode ~format =
  check_toolchain progress;
  run_native ~mode progress (native_build ~mode ~format)

let emit_check_rule ~alias ~action sources =
  Printf.printf "(rule (alias %s)\n" alias;
  print_endline " (deps (sandbox always) (:sources";
  List.iter (fun path -> Printf.printf "  %S\n" ("../" ^ path)) sources;
  print_endline " ))";
  Printf.printf " (action (chdir %%{workspace_root}\n  %s)))\n" action

let self_rule () =
  (* Each checker already parallelizes across sources. Run the modes in
     sequence so that they do not compete for the same domains. The prelude
     is both a source and the include directory of every other one. *)
  let prelude_include =
    if has_proof_prelude () then "--include " ^ proof_prelude ^ " " else ""
  in
  let checks =
    [ "reference"; "cached"; "native"; "projection" ]
    |> List.map (fun mode ->
           Printf.sprintf
             "(run %%{exe:../agda-oxide/bin/ag2o.exe} check --safe \
              %s--eval-mode %s %%{sources})"
             prelude_include mode)
    |> String.concat "\n   "
  in
  emit_check_rule ~alias:"self"
    ~action:("(ignore-stdout (progn\n   " ^ checks ^ "))")
    ((if has_proof_prelude () then [ proof_prelude_source ] else [])
    @ List.map (with_extension ".agda") (implementations ()))

(* Upstream Agda accepts each entrypoint of a fixture. *)
let check_oracle_fixture agda ~version (fixture : Manifest.fixture) =
  if version <> fixture.oracle_version then
    fail ("oracle version mismatch for " ^ fixture.name);
  let includes =
    List.concat_map (fun path -> [ "-i"; path ]) fixture.includes
  in
  List.iter
    (fun entrypoint ->
      let target = Filename.concat fixture.path entrypoint in
      ignore
        (run
           ([ agda; "--no-libraries" ] @ fixture.flags @ includes @ [ target ]));
      Printf.printf "oracle: %s accepted (not an Ag2O compatibility result)\n%!"
        target)
    fixture.entrypoints

(* Every fixture names the same pinned Agda, and [agda] must be that release. *)
let pinned_agda agda =
  let version = String.trim (run [ agda; "--numeric-version" ]) in
  match
    List.sort_uniq String.compare
      (List.map
         (fun (fixture : Manifest.fixture) -> fixture.oracle_version)
         (fixtures_from_manifest ()))
  with
  | [ pinned ] when pinned = version -> version
  | [ pinned ] ->
      fail
        (Printf.sprintf "%s is Agda %s; the oracle needs pinned Agda %s" agda
           version pinned)
  | _ -> fail "the manifest must name exactly one oracle version"

(* Owned feature cases, in path order. A file that is not a valid case fails
   discovery; chapter READMEs and Agda's ignored interface outputs are
   skipped. *)
let feature_cases () =
  let root = Feature_case.root in
  let errors = ref [] in
  let cases =
    if not (Sys.file_exists root) then []
    else
      sorted_entries root
      |> List.concat_map (fun entry ->
             let directory = Filename.concat root entry in
             if entry = "README.md" then []
             else if not (Sys.is_directory directory) then
               fail ("not a feature chapter directory: " ^ directory)
             else
               sorted_entries directory
               |> List.filter_map (fun name ->
                      if
                        suffix ".agdai" name || name = "_build"
                        || name = "README.md"
                      then None
                      else
                        let path = entry ^ "/" ^ name in
                        match
                          Feature_case.parse ~path
                            (read_file (Filename.concat root path))
                        with
                        | Ok case -> Some case
                        | Error message ->
                            errors := message :: !errors;
                            None))
  in
  List.iter
    (fun case ->
      match Feature_case.dependencies cases case with
      | Ok _ -> ()
      | Error message -> errors := message :: !errors)
    cases;
  match List.rev !errors with
  | [] -> cases
  | errors ->
      fail
        (Printf.sprintf "%d invalid feature cases:\n%s" (List.length errors)
           (String.concat "\n" errors))

let replace_all text ~pattern ~by =
  let length = String.length pattern in
  let buffer = Buffer.create (String.length text) in
  let rec copy position =
    if position < String.length text then
      if
        length > 0
        && position + length <= String.length text
        && String.sub text position length = pattern
      then (
        Buffer.add_string buffer by;
        copy (position + length))
      else (
        Buffer.add_char buffer text.[position];
        copy (position + 1))
  in
  copy 0;
  Buffer.contents buffer

type oracle_selection =
  | All_cases
  | Features of string option
  | Upstream_accepted
  | Upstream_rejected
  | Proof_controls

type oracle_scope = { selection : oracle_selection; jobs : int }

let feature_timeout = 300.

type feature_run = {
  case : Feature_case.case;
  directory : string;
  pid : int;
  started : float;
}

(* Keep the declared imports at their relative paths. Each case gets a
   private include tree so Agda never shares or publishes its interfaces. *)
let copy_oracle_inputs ~root ~directory paths =
  List.iter
    (fun path ->
      let target = Filename.concat directory path in
      make_directory (Filename.dirname target);
      Out_channel.with_open_bin target (fun channel ->
          output_string channel (read_file (Filename.concat root path))))
    paths

let start_feature agda scratch cases index (case : Feature_case.case) =
  let directory = Printf.sprintf "%s/%04d" scratch index in
  let paths =
    match Feature_case.dependencies cases case with
    | Ok paths -> paths
    | Error message -> fail message
  in
  copy_oracle_inputs ~root:Feature_case.root ~directory paths;
  let descriptor =
    Unix.openfile
      (Filename.concat directory "agda.log")
      [ Unix.O_WRONLY; Unix.O_CREAT; Unix.O_TRUNC ]
      0o600
  in
  let arguments =
    [|
      agda;
      "--no-libraries";
      "-i";
      directory;
      Filename.concat directory case.path;
    |]
  in
  let pid =
    Fun.protect
      ~finally:(fun () -> Unix.close descriptor)
      (fun () ->
        Unix.create_process agda arguments Unix.stdin descriptor descriptor)
  in
  { case; directory; pid; started = Unix.gettimeofday () }

(* Agda's output with the private copy's paths shown at the include root. *)
let feature_output run =
  let output = read_file (Filename.concat run.directory "agda.log") in
  let root = Feature_case.root ^ "/" in
  (* The canonical path first: it contains the temporary one on macOS. *)
  replace_all
    (replace_all output ~pattern:(Unix.realpath run.directory ^ "/") ~by:root)
    ~pattern:(run.directory ^ "/") ~by:root

let judge_feature run status =
  let output = feature_output run in
  let path = Filename.concat Feature_case.root run.case.path in
  let problem =
    match (status, run.case.expectation) with
    | Some (Unix.WEXITED 0), Feature_case.Accept -> None
    | Some (Unix.WEXITED 42), Reject error when contains output error -> None
    | Some (Unix.WEXITED 42), Reject error ->
        Some ("Agda rejected it without the expected error: " ^ error)
    | Some (Unix.WEXITED 0), Reject _ ->
        Some "Agda accepted it, but the header expects reject"
    | Some (Unix.WEXITED 42), Accept ->
        Some "Agda rejected it, but the header expects accept"
    | Some (Unix.WEXITED code), _ ->
        Some (Printf.sprintf "infrastructure failure: Agda exited with %d" code)
    | Some (Unix.WSIGNALED signal | Unix.WSTOPPED signal), _ ->
        Some
          (Printf.sprintf "infrastructure failure: Agda stopped by signal %d"
             signal)
    | None, _ ->
        Some
          (Printf.sprintf "infrastructure failure: timed out after %.0f s"
             feature_timeout)
  in
  Option.map
    (fun problem ->
      let log =
        Printf.sprintf "%s/feature_%s.log" (log_directory ())
          (String.map (function '/' -> '_' | byte -> byte) run.case.path)
      in
      make_directory (log_directory ());
      Out_channel.with_open_bin log (fun channel ->
          output_string channel output);
      Printf.sprintf "%s: %s; full log: %s\n%s" path problem log
        (Progress.failure_excerpt ~limit:(excerpt_limit ()) ~stdout:output
           ~stderr:""))
    problem

let stop_feature run =
  (try Unix.kill run.pid Sys.sigkill with Unix.Unix_error _ -> ());
  ignore (Unix.waitpid [] run.pid)

(* Run the selected cases with at most [jobs] Agda processes and return the
   problems in path order. *)
let run_features agda ~jobs cases selected =
  Exec.with_directory @@ fun scratch ->
  let pending = ref (List.mapi (fun index case -> (index, case)) selected) in
  let running = ref [] in
  let problems = ref [] in
  let settle run status =
    Option.iter
      (fun problem -> problems := (run.case.path, problem) :: !problems)
      (judge_feature run status);
    Exec.remove_tree run.directory
  in
  let rec loop () =
    while List.length !running < jobs && !pending <> [] do
      match !pending with
      | (index, case) :: rest ->
          pending := rest;
          running := start_feature agda scratch cases index case :: !running
      | [] -> ()
    done;
    if !running <> [] then (
      let before = List.length !running in
      running :=
        List.filter
          (fun run ->
            match Unix.waitpid [ Unix.WNOHANG ] run.pid with
            | 0, _ ->
                if Unix.gettimeofday () -. run.started < feature_timeout then
                  true
                else (
                  stop_feature run;
                  settle run None;
                  false)
            | _, status ->
                settle run (Some status);
                false)
          !running;
      if List.length !running = before then ignore (Unix.select [] [] [] 0.05);
      loop ())
  in
  Fun.protect
    ~finally:(fun () -> List.iter stop_feature !running)
    (fun () -> loop ());
  List.sort (fun (left, _) (right, _) -> String.compare left right) !problems
  |> List.map snd

let check_features agda ~version ~jobs ~filter =
  let cases = feature_cases () in
  let chapters =
    match filter with
    | None -> Feature_case.chapters
    | Some filter -> (
        match
          List.filter (Feature_case.selects filter) Feature_case.chapters
        with
        | [] -> fail ("no feature chapter matches " ^ filter)
        | chapters -> chapters)
  in
  let selected =
    List.filter
      (fun (case : Feature_case.case) -> List.memq case.chapter chapters)
      cases
  in
  let count predicate = List.length (List.filter predicate selected) in
  let rejects =
    count (fun case ->
        match case.expectation with Reject _ -> true | Accept -> false)
  in
  let chapters_with_cases =
    List.length
      (List.filter
         (fun chapter ->
           List.exists
             (fun (case : Feature_case.case) -> case.chapter == chapter)
             selected)
         chapters)
  in
  match run_features agda ~jobs cases selected with
  | [] ->
      Printf.printf
        "oracle: %d feature cases in %d chapters matched pinned Agda %s (%d \
         accept, %d reject)\n\
         %!"
        (List.length selected) chapters_with_cases version
        (List.length selected - rejects)
        rejects
  | problems ->
      List.iter print_endline problems;
      fail
        (Printf.sprintf "%d of %d feature cases did not match pinned Agda %s"
           (List.length problems) (List.length selected) version)

let check_owned_oracle agda ~version =
  List.iter (check_oracle_fixture agda ~version) (fixtures_from_manifest ());
  let owned = ".x/fixtures/owned" in
  let check_owned ?expected name =
    run ?expected
      [ agda; "--no-libraries"; "-i"; owned; owned ^ "/" ^ name ^ ".agda" ]
  in
  List.iter
    (fun name -> ignore (check_owned name))
    [
      "identity";
      "nat";
      "natural_limit";
      "recursive_nat";
      "sort_shadow";
      "split_order_fields";
      "trailing_hidden_bound";
      "irrelevant_definitions";
      "builtin_modules";
      "own_natural";
      "sibling_builtins";
      "index_cycles";
      "abstracted_fields";
      "scoped_helpers";
      "solvable_metas";
      "positivity_accepted";
      "positivity_occurrences";
      "inductivity_declared";
      "candidate_constructors";
      "opened_fields";
      "sized_recursion";
    ];
  let rejected = check_owned ~expected:42 "wrong_type" in
  if not (contains rejected "Bool !=< Nat") then
    fail "unexpected negative fixture failure";
  let stuck = check_owned ~expected:42 "split_order_stuck" in
  if not (contains stuck "h x (checked false) != false") then
    fail "unexpected split order fixture failure";
  print_endline
    "oracle: owned identity, naturals, split order, builtin bindings, index \
     cycles, with-abstraction, where blocks on with clauses, solvable \
     metavariables, and sized recursion accepted; wrong_type and \
     split_order_stuck rejected for the expected reasons";
  let rejected = owned ^ "/rejected" in
  let count = ref 0 in
  List.iter
    (fun category ->
      let directory = Filename.concat rejected category in
      List.iter
        (fun name ->
          if suffix ".agda" name then (
            let path = Filename.concat directory name in
            (* The first line names the error that pinned Agda reports. *)
            let header = In_channel.with_open_bin path input_line in
            let prefix = "-- Pinned Agda 2.8.0 rejects this module with " in
            let error =
              if String.starts_with ~prefix header then
                let start = String.length prefix in
                String.sub header start (String.length header - start - 1)
              else fail ("missing the expected Agda error in " ^ path)
            in
            let output =
              run ~expected:42 [ agda; "--no-libraries"; "-i"; directory; path ]
            in
            if not (contains output ("error: " ^ error)) then
              fail (path ^ " was not rejected with " ^ error);
            incr count))
        (sorted_entries directory))
    (sorted_entries rejected);
  Printf.printf "oracle: %d owned modules rejected with the expected errors\n"
    !count

let upstream_test_directory = "git/agda/test"
let upstream_test_root = Filename.concat ".x/fixtures" upstream_test_directory

let read_upstream file parse =
  let inventory = Filename.concat ".x/fixtures" file in
  let has_flags path =
    Sys.file_exists (Filename.concat upstream_test_root path)
  in
  match parse ~inventory ~has_flags (read_file inventory) with
  | Ok cases -> cases
  | Error message -> fail message

let upstream_acceptances () =
  read_upstream "upstream_accepted.tsv" Upstream_case.acceptances

let upstream_rejections () =
  read_upstream "upstream_rejected.tsv" Upstream_case.rejections

let upstream_rules ~arguments cases =
  let root = "../" ^ upstream_test_directory in
  let path relative = root ^ "/" ^ relative in
  let dep relative = "%{dep:" ^ path relative ^ "}" in
  List.iter
    (fun (case : _ Upstream_case.t) ->
      let dependencies = String.concat " " (List.map path case.dependencies) in
      let flags = Option.fold ~none:"-" ~some:dep case.flags in
      Printf.printf
        "(rule\n\
        \ (alias runtest)\n\
        \ (deps (sandbox always) %s)\n\
        \ (action\n\
        \  (run %%{exe:../check_outcome_test.exe} \
         %%{exe:../../../agda-oxide/bin/ag2o.exe}\n\
        \   %s\n\
        \   %s\n\
        \   %s%s)))\n\n"
        dependencies root (dep case.source) flags (arguments case.expected))
    cases

let run_upstream agda (case : _ Upstream_case.t) =
  let original = Filename.concat upstream_test_root case.source in
  let flags =
    match case.flags with
    | None -> Upstream_flags.default
    | Some path -> (
        match Upstream_flags.read (Filename.concat upstream_test_root path) with
        | Ok flags -> flags
        | Error message -> fail message)
  in
  Exec.with_directory (fun scratch ->
      copy_oracle_inputs ~root:upstream_test_root ~directory:scratch
        (case.source :: case.dependencies);
      let path = Filename.concat scratch case.source in
      let source = Unix.realpath path in
      let result =
        Exec.run ~timeout:60. ~max_output:1_048_576
          ([
             agda;
             "--no-libraries";
             "-i";
             Filename.dirname path;
             "-i";
             scratch;
             source;
           ]
          @ Upstream_flags.agda flags)
      in
      (original, source, result))

let check_upstream_acceptances agda ~version =
  let cases = upstream_acceptances () in
  List.iter
    (fun case ->
      let path, source, result = run_upstream agda case in
      let output = result.stdout ^ "\n" ^ result.stderr in
      if result.status <> Exec.Exited 0 then
        fail (Printf.sprintf "%s: expected Agda acceptance\n%s" path output);
      match Upstream_case.missing_warning ~source ~output case.expected with
      | None -> ()
      | Some warning ->
          fail
            (Printf.sprintf
               "%s: expected Agda warning %s in the selected source\n%s" path
               (Upstream_case.show_warning warning)
               output))
    cases;
  Printf.printf "oracle: %d upstream modules accepted by Agda %s\n%!"
    (List.length cases) version

let check_upstream_rejections agda ~version =
  let cases = upstream_rejections () in
  List.iter
    (fun case ->
      let path, source, result = run_upstream agda case in
      let output = result.stdout ^ result.stderr in
      if
        result.status <> Exec.Exited 42
        || not (Upstream_case.matches_rejection ~source ~output case.expected)
      then
        fail
          (Printf.sprintf "%s: expected Agda exit 42 with %s\n%s" path
             (Upstream_case.show_rejection case.expected)
             output))
    cases;
  Printf.printf
    "oracle: %d upstream modules rejected with the expected errors by Agda %s\n\
     %!"
    (List.length cases) version

let known_wrong_acceptances = ".x/fixtures/feature_known_wrong_acceptances.txt"

let known_wrong cases =
  let known =
    match Feature_case.parse_known (read_file known_wrong_acceptances) with
    | Ok known -> known
    | Error message -> fail (known_wrong_acceptances ^ ": " ^ message)
  in
  (match Feature_case.check_known known cases with
  | Ok () -> ()
  | Error message -> fail (known_wrong_acceptances ^ ": " ^ message));
  known

(* Rules for .x/fixtures/features: one ag2o run per case, depending on the case
   and the siblings it imports, and one parity and snapshot check per chapter. *)
let feature_rules () =
  let cases = feature_cases () in
  ignore (known_wrong cases);
  let root = "../owned/features" in
  let outcome (case : Feature_case.case) =
    Filename.remove_extension
      (String.map (function '/' -> '.' | c -> c) case.path)
    ^ ".outcome"
  in
  List.iter
    (fun (case : Feature_case.case) ->
      let paths =
        match Feature_case.dependencies cases case with
        | Ok paths -> paths
        | Error message -> fail message
      in
      Printf.printf "(rule\n (targets %s)\n (deps\n  (sandbox always)"
        (outcome case);
      List.iter (fun path -> Printf.printf "\n  %s/%s" root path) paths;
      Printf.printf
        ")\n\
        \ (action\n\
        \  (run\n\
        \   %%{exe:../feature_test.exe}\n\
        \   case\n\
        \   %%{dep:../../../agda-oxide/bin/ag2o.exe}\n\
        \   %s\n\
        \   %s\n\
        \   %%{targets})))\n\n"
        root case.path)
    cases;
  List.iter
    (fun chapter ->
      match
        List.filter
          (fun (case : Feature_case.case) -> case.chapter == chapter)
          cases
      with
      | [] -> ()
      | chapter_cases ->
          let directory = Feature_case.directory chapter in
          Printf.printf
            "(rule\n\
            \ (alias %s)\n\
            \ (deps\n\
            \  (sandbox always)\n\
            \  (glob_files ../.snap/feature_%s.snap))\n\
            \ (action\n\
            \  (run\n\
            \   %%{exe:../feature_test.exe}\n\
            \   chapter\n\
            \   %s\n\
            \   %%{dep:../feature_known_wrong_acceptances.txt}"
            directory directory directory;
          List.iter
            (fun case -> Printf.printf "\n   %%{dep:%s}" (outcome case))
            chapter_cases;
          Printf.printf
            ")))\n\n\
             (rule\n\
            \ (alias runtest)\n\
            \ (deps (alias %s))\n\
            \ (action (progn)))\n\n"
            directory)
    Feature_case.chapters

(* Rules for .x/fixtures/dumps: the lossless, semantic and AOT dumps of every
   owned fixture, one ag2o run and one snapshot per fixture and kind, below
   ../.snap/<kind>/<group>/, where a group is a feature chapter or an owned
   directory. A feature case depends on the siblings it imports; any other
   fixture on the sources of its directory, which it may import. *)
let dump_kinds =
  [ ("lossless", "lossless"); ("semantic", "hir"); ("aot", "clif") ]

let dump_rules () =
  let cases = feature_cases () in
  let owned = ".x/fixtures/owned" and from_dumps = "../owned" in
  let features =
    List.map
      (fun (case : Feature_case.case) ->
        let paths =
          match Feature_case.dependencies cases case with
          | Ok paths -> paths
          | Error message -> fail message
        in
        ( Feature_case.directory case.chapter,
          "features/" ^ case.path,
          [ "features" ],
          `Files (List.map (fun path -> "features/" ^ path) paths) ))
      cases
  in
  let others =
    files owned
    |> List.filter (fun path ->
           suffix ".agda" path
           && not (String.starts_with ~prefix:(owned ^ "/features/") path))
    |> List.map (fun path ->
           let relative =
             String.sub path
               (String.length owned + 1)
               (String.length path - String.length owned - 1)
           in
           let directory = Filename.dirname relative in
           let group =
             if directory = "." then "owned"
             else String.map (function '/' -> '_' | c -> c) directory
           in
           ( group,
             relative,
             [ directory; "." ],
             if directory = "." then `Flat else `Below directory ))
  in
  List.iter
    (fun (group, relative, includes, dependencies) ->
      let name = Filename.remove_extension (Filename.basename relative) in
      List.iter
        (fun (kind, dump) ->
          let snapshot = Printf.sprintf "%s/%s/%s.snap" kind group name in
          Printf.printf "(rule\n (alias runtest)\n (deps\n  (sandbox always)";
          (match dependencies with
          | `Flat -> Printf.printf "\n  (glob_files %s/*.agda)" from_dumps
          | `Below directory ->
              Printf.printf "\n  (glob_files_rec %s/%s/*.agda)" from_dumps
                directory
          | `Files paths ->
              List.iter
                (fun path -> Printf.printf "\n  %s/%s" from_dumps path)
                paths);
          Printf.printf
            "\n\
            \  (glob_files ../.snap/%s))\n\
            \ (action\n\
            \  (run\n\
            \   %%{exe:../dump_test.exe}\n\
            \   %s\n\
            \   %%{dep:../../../agda-oxide/bin/ag2o.exe}\n\
            \   %s\n\
            \   %s\n\
            \   %s\n\
            \   %s)))\n\n"
            snapshot dump from_dumps relative
            (String.concat ":" includes)
            snapshot)
        dump_kinds)
    (features @ others)

(* The feature matrix and the chapter READMEs in the case directory, derived
   from the case headers and comments, the chapters' outcome snapshots, and
   the known wrong acceptances. *)
let feature_inputs () =
  let cases = feature_cases () in
  let known = known_wrong cases in
  let chapters =
    List.map
      (fun chapter ->
        let snapshot =
          Printf.sprintf ".x/fixtures/.snap/feature_%s.snap"
            (Feature_case.directory chapter)
        in
        let records =
          if not (Sys.file_exists snapshot) then []
          else
            match Feature_case.parse_records (read_file snapshot) with
            | Ok records -> records
            | Error message -> fail (snapshot ^ ": " ^ message)
        in
        ( chapter,
          List.filter
            (fun (case : Feature_case.case) -> case.chapter == chapter)
            cases,
          records ))
      Feature_case.chapters
  in
  let readme = read_file "README.md" in
  let updated =
    match Feature_case.update_readme ~known chapters readme with
    | Ok updated -> updated
    | Error reason -> fail ("README.md: " ^ reason)
  in
  (cases, known, chapters, readme, updated)

let check_feature_summary () =
  let _, _, _, readme, updated = feature_inputs () in
  if updated <> readme then
    fail "README.md language coverage is stale. Run ./x feature-matrix."

let feature_matrix () =
  let cases, known, chapters, readme, updated = feature_inputs () in
  List.iter
    (fun (chapter, cases, records) ->
      if cases <> [] then
        Out_channel.with_open_bin
          (Filename.concat
             (Filename.concat Feature_case.root
                (Feature_case.directory chapter))
             "README.md")
          (fun channel ->
            output_string channel
              (Feature_case.chapter_readme ~known chapter cases records)))
    chapters;
  let path = Filename.concat Feature_case.root "README.md" in
  Out_channel.with_open_bin path (fun channel ->
      output_string channel
        "# Owned feature cases\n\n\
         Each chapter directory transcribes one page of the Agda user manual's\n\
         language reference as owned conformance cases. The case format, the \
         oracle,\n\
         and the parity gate are described in [the fixtures \
         README](../../README.md).\n\n\
         This file is generated by `./x feature-matrix` from the case headers, \
         the\n\
         outcome snapshots in `.x/fixtures/.snap/feature_*.snap`, and\n\
         `.x/fixtures/feature_known_wrong_acceptances.txt`. Do not edit it by \
         hand.\n\n\
         Agda's columns are pinned Agda 2.8.0's expected results, which `./x \
         oracle`\n\
         confirms. Ag2O's columns are the recorded outcomes of `ag2o check`. \
         Rejected\n\
         correctly means that Ag2O rejected a case that Agda rejects; wrong \
         means that\n\
         Ag2O rejected with an ordinary diagnostic a case that Agda accepts. An\n\
         unlisted wrong acceptance fails the parity gate, so it never appears \
         here.\n\n";
      output_string channel (Feature_case.matrix ~known chapters));
  if updated <> readme then
    Out_channel.with_open_bin "README.md" (fun channel ->
        output_string channel updated);
  Printf.printf
    "feature matrix: %d cases written to %s, chapter READMEs and README.md\n"
    (List.length cases) path

let check_proof_controls agda ~version =
  let original file =
    read_file (Filename.concat "agda-oxide/semantics/elab" file)
  in
  let check file text expected =
    Exec.with_directory (fun scratch ->
        let path = Filename.concat scratch file in
        Out_channel.with_open_bin path (fun channel ->
            output_string channel text);
        let source = Unix.realpath path in
        let result =
          Exec.run ~timeout:60. ~max_output:1_048_576
            (agda_invocation agda source)
        in
        let output = result.stdout ^ result.stderr in
        match expected with
        | None ->
            if result.status <> Exec.Exited 0 then
              fail
                (Printf.sprintf "%s: expected Agda acceptance\n%s" file output)
        | Some (case : Proof_control.t) ->
            if
              result.status <> Exec.Exited 42
              || not (Upstream_case.first_error ~source ~output case.code)
            then
              fail
                (Printf.sprintf "%s: %s: expected Agda exit 42 with [%s]\n%s"
                   file case.title case.code output))
  in
  List.iter (fun file -> check file (original file) None) Proof_control.files;
  List.iter
    (fun (case : Proof_control.t) ->
      match Proof_control.apply case (original case.file) with
      | Error message -> fail (case.file ^ ": " ^ message)
      | Ok (text, _) -> check case.file text (Some case))
    Proof_control.cases;
  Printf.printf
    "oracle: %d original specifications accepted and %d proof controls \
     rejected by Agda %s\n\
     %!"
    (List.length Proof_control.files)
    (List.length Proof_control.cases)
    version

let check_oracle scope agda =
  let version = pinned_agda agda in
  match scope.selection with
  | All_cases ->
      check_proof_controls agda ~version;
      check_owned_oracle agda ~version;
      check_upstream_acceptances agda ~version;
      check_upstream_rejections agda ~version;
      check_features agda ~version ~jobs:scope.jobs ~filter:None
  | Features filter -> check_features agda ~version ~jobs:scope.jobs ~filter
  | Upstream_accepted -> check_upstream_acceptances agda ~version
  | Upstream_rejected -> check_upstream_rejections agda ~version
  | Proof_controls -> check_proof_controls agda ~version

let check_naming () =
  let valid name =
    name <> ""
    && String.for_all
         (function 'a' .. 'z' | '0' .. '9' | '_' | '.' -> true | _ -> false)
         name
  in
  List.concat_map files (implementation_roots @ [ ".x/fixtures/owned" ])
  |> List.iter (fun path ->
         if not (String.starts_with ~prefix:".x/fixtures/git/" path) then (
           let name = Filename.basename path in
           let directory = Filename.dirname path in
           if suffix ".snap" name && Filename.basename directory <> ".snap" then
             fail ("snapshot must be in .snap/: " ^ path);
           if
             (not (List.mem name [ "README.md"; "dune"; "dune-project" ]))
             && (not (suffix ".agdai" name))
             && (not
                   (directory = "lib/cranelift"
                   && List.mem name [ "Cargo.toml"; "Cargo.lock" ]))
             && not (valid name)
           then fail ("unaligned filename: " ^ path)))

let io_sources () =
  List.concat_map files [ "agda-oxide"; "lib" ]
  |> List.filter (fun path ->
         path <> "agda-oxide/bin/agx.ml"
         && (not (Dependency_policy.development_path path))
         && (suffix ".ml" path || suffix ".mli" path)
         && not (suffix "_test.ml" path || suffix "_test.mli" path))

(* The production I/O boundary: only the executable root and its effect
   handler may refer to these. *)
let io_handler = "agda-oxide/bin/cli_io.ml"

let host_modules =
  [
    "Unix";
    "UnixLabels";
    "In_channel";
    "Out_channel";
    "Random";
    "Runtime_events";
    "Dynlink";
    "Scanf";
    "Gc";
  ]

let channel_values =
  [ "in_channel"; "out_channel"; "stdin"; "stdout"; "stderr" ]

let channel_operations =
  [
    "open_in";
    "open_in_bin";
    "open_in_gen";
    "open_out";
    "open_out_bin";
    "open_out_gen";
    "close_in";
    "close_in_noerr";
    "close_out";
    "close_out_noerr";
    "input_char";
    "input_byte";
    "input_line";
    "input_binary_int";
    "input_value";
    "really_input";
    "really_input_string";
    "output_char";
    "output_byte";
    "output_string";
    "output_bytes";
    "output_substring";
    "output_binary_int";
    "output_value";
    "seek_in";
    "seek_out";
    "pos_in";
    "pos_out";
    "in_channel_length";
    "out_channel_length";
    "set_binary_mode_in";
    "set_binary_mode_out";
    "print_char";
    "print_string";
    "print_bytes";
    "print_int";
    "print_float";
    "print_endline";
    "print_newline";
    "prerr_char";
    "prerr_string";
    "prerr_bytes";
    "prerr_int";
    "prerr_float";
    "prerr_endline";
    "prerr_newline";
    "read_line";
    "read_int";
    "read_int_opt";
    "read_float";
    "read_float_opt";
    "at_exit";
    "exit";
    "flush";
    "flush_all";
  ]

let call_names = [ "input"; "output" ]

let compiler_primitives =
  [
    "%array_length";
    "%array_safe_get";
    "%array_safe_set";
    "%array_to_iarray";
    "%array_unsafe_get";
    "%box_int32";
    "%box_int64";
    "%caml_bytes_get32u";
    "%caml_bytes_get64u";
    "%caml_bytes_set32u";
    "%caml_bytes_set64u";
    "%caml_string_get32u";
    "%caml_string_get64u";
    "%makearray_dynamic";
    "%unbox_int32";
    "%unbox_int64";
  ]

let fail_at path location message =
  let position = location.Location.loc_start in
  fail
    (Printf.sprintf "%s:%d:%d: %s" path position.pos_lnum
       (position.pos_cnum - position.pos_bol + 1)
       message)

let rec longident_parts tail : Longident.t -> string list = function
  | Lident name -> name :: tail
  | Ldot (prefix, name) -> longident_parts (name.txt :: tail) prefix.txt
  | Lapply _ -> []

(* Whether a source at [path] may not name [names]. [qualified] names were
   written below [Stdlib]; a [module_reference] names the module itself. *)
let forbidden_reference ~path ~module_reference ~qualified names =
  match names with
  | "Effect" :: _ -> path <> io_handler
  | [ "Random"; "State"; operation ] when not module_reference ->
      operation = "make_self_init"
  | [ "Scanf"; ("sscanf" | "sscanf_format" | "format_from_string") ]
    when not module_reference ->
      false
  | name :: _ when List.mem name host_modules -> true
  | [
   ( "Sys" | "Printf" | "Format" | "Filename" | "Arg" | "Stdlib"
   | "Stdlib_upstream_compatible" );
  ] ->
      module_reference
  | "Sys" :: operation :: _ ->
      not
        (List.mem operation
           [
             "int_size";
             "word_size";
             "max_array_length";
             "max_string_length";
             "max_floatarray_length";
             "big_endian";
             "os_type";
             "unix";
             "win32";
             "cygwin";
             "backend_type";
             "ocaml_version";
             "opaque_identity";
             "Break";
             "sigkill";
           ])
  | "Printf" :: operation :: _ ->
      List.mem operation
        [ "printf"; "eprintf"; "fprintf"; "kfprintf"; "ifprintf"; "ikfprintf" ]
  | "Format" :: operation :: _ ->
      List.mem operation
        [
          "printf";
          "eprintf";
          "std_formatter";
          "err_formatter";
          "get_std_formatter";
          "get_err_formatter";
        ]
      || String.starts_with ~prefix:"print_" operation
      || String.starts_with ~prefix:"set_formatter_" operation
      || String.starts_with ~prefix:"get_formatter_" operation
  | "Filename" :: operation :: _ ->
      List.mem operation
        [
          "temp_file";
          "open_temp_file";
          "get_temp_dir_name";
          "set_temp_dir_name";
          "temp_dir_name";
        ]
  | "Arg" :: operation :: _ ->
      List.mem operation
        [
          "parse";
          "parse_dynamic";
          "parse_and_expand";
          "read_arg";
          "read_arg0";
          "write_arg";
          "write_arg0";
          "usage";
          "current";
        ]
  | [ "Json_rpc" ] -> module_reference
  | [ "Json_rpc"; ("read_length" | "frame_header") ] -> true
  | [ name ] ->
      List.mem name channel_values
      || List.mem name channel_operations
      || (qualified && List.mem name call_names)
  | _ -> false

(* The types of the state that the processor retains, by file. *)
let retained_roots = function
  | "agda-oxide/semantics/elab/session.ml" -> [ "session" ]
  | "agda-oxide/lsp/lsp.ml" -> [ "t" ]
  | "agda-oxide/workspace/workspace.ml" -> [ "t"; "document" ]
  | _ -> []

let type_declarations structure =
  let declarations = Hashtbl.create 32 in
  List.iter
    (fun (item : Parsetree.structure_item) ->
      match item.pstr_desc with
      | Pstr_type (_, types) ->
          List.iter
            (fun (decl : Parsetree.type_declaration) ->
              Hashtbl.replace declarations decl.ptype_name.txt decl)
            types
      | _ -> ())
    structure;
  declarations

(* Reject a callback anywhere in the retained type [root] or in the types of
   the same file that it refers to. *)
let check_retained_root path declarations root =
  if not (Hashtbl.mem declarations root) then
    fail
      (Printf.sprintf "%s: retained state %s is missing from the I/O audit" path
         root);
  let visited = Hashtbl.create 16 in
  let visit iterator name =
    if not (Hashtbl.mem visited name) then (
      Hashtbl.add visited name ();
      Option.iter
        (iterator.Ast_iterator.type_declaration iterator)
        (Hashtbl.find_opt declarations name))
  in
  let callback location =
    fail_at path location ("retained state " ^ root ^ " cannot store a callback")
  in
  let retained =
    {
      Ast_iterator.default_iterator with
      typ =
        (fun iterator typ ->
          (match typ.Parsetree.ptyp_desc with
          | Parsetree.Ptyp_arrow _ -> callback typ.ptyp_loc
          | Parsetree.Ptyp_constr ({ txt = Lident name; _ }, _) ->
              visit iterator name
          | Parsetree.Ptyp_constr
              ( {
                  txt = Ldot (_, { txt = "loader" | "reader" | "console"; _ });
                  _;
                },
                _ ) ->
              callback typ.ptyp_loc
          | _ -> ());
          Ast_iterator.default_iterator.typ iterator typ);
    }
  in
  visit retained root

let check_retained_state path structure =
  match retained_roots path with
  | [] -> ()
  | roots ->
      List.iter (check_retained_root path (type_declarations structure)) roots

(* Reject each reference of a source to the host outside the I/O boundary, and
   callbacks in the state that the processor retains. *)
let check_io_boundary path =
  let reject location name =
    fail_at path location (name ^ " belongs at the production I/O boundary")
  in
  let reference ?(module_reference = false) (id : Longident.t Location.loc) =
    let original = longident_parts [] id.txt in
    let names, qualified =
      match original with
      | ("Stdlib" | "Stdlib_upstream_compatible") :: (_ :: _ as names) ->
          (names, true)
      | names -> (names, false)
    in
    if forbidden_reference ~path ~module_reference ~qualified names then
      reject id.loc (String.concat "." original)
  in
  let default = Ast_iterator.default_iterator in
  let visitor =
    {
      default with
      expr =
        (fun iterator expr ->
          (match expr.Parsetree.pexp_desc with
          | Parsetree.Pexp_ident id -> reference id
          | Parsetree.Pexp_apply
              ( {
                  Parsetree.pexp_desc =
                    Parsetree.Pexp_ident { txt = Lident name; loc };
                  _;
                },
                _ )
            when List.mem name call_names ->
              reject loc name
          | _ -> ());
          default.expr iterator expr);
      module_expr =
        (fun iterator expr ->
          (match expr.Parsetree.pmod_desc with
          | Parsetree.Pmod_ident id -> reference ~module_reference:true id
          | _ -> ());
          default.module_expr iterator expr);
      open_description =
        (fun iterator description ->
          reference ~module_reference:true description.Parsetree.popen_expr;
          default.open_description iterator description);
      typ =
        (fun iterator typ ->
          (match typ.Parsetree.ptyp_desc with
          | Parsetree.Ptyp_constr (id, _) -> reference id
          | _ -> ());
          default.typ iterator typ);
      type_extension =
        (fun iterator extension ->
          reference extension.Parsetree.ptyext_path;
          default.type_extension iterator extension);
      value_description =
        (fun iterator description ->
          List.iter
            (fun name ->
              if
                not
                  (List.mem name compiler_primitives
                  || path = "lib/cranelift/cranelift.ml"
                     && List.mem name
                          [
                            "agx_cranelift_compile";
                            "agx_cranelift_unary";
                            "agx_cranelift_unary_call";
                            "agx_cranelift_unary_size";
                          ]
                  || path = "lib/word_select/word_select.ml"
                     && List.mem name
                          [ "agx_word_select_compile"; "agx_word_select_call" ]
                  )
              then reject description.Parsetree.pval_loc ("external " ^ name))
            description.pval_prim;
          default.value_description iterator description);
    }
  in
  let lexbuf = Lexing.from_string (read_file path) in
  Location.init lexbuf path;
  if suffix ".mli" path then visitor.signature visitor (Parse.interface lexbuf)
  else
    let structure = Parse.implementation lexbuf in
    visitor.structure visitor structure;
    check_retained_state path structure

let check_io_boundaries paths = List.iter check_io_boundary paths

(* The compiler represents both [let open M in e] and [M.(e)] as
   [Pexp_open]. Only the qualified form starts at the module path.
   Parentheses around the entire expression can change [pexp_loc]. *)
let check_ocaml_imports path =
  let reject location =
    fail_at path location "qualify names instead of opening a module"
  in
  let default = Ast_iterator.default_iterator in
  let visitor =
    {
      default with
      open_declaration =
        (fun iterator opening ->
          if
            opening.popen_loc.loc_start <> opening.popen_expr.pmod_loc.loc_start
          then reject opening.popen_loc;
          default.open_declaration iterator opening);
      open_description = (fun _ opening -> reject opening.popen_loc);
    }
  in
  let lexbuf = Lexing.from_string (read_file path) in
  Location.init lexbuf path;
  if suffix ".mli" path then visitor.signature visitor (Parse.interface lexbuf)
  else visitor.structure visitor (Parse.implementation lexbuf)

(* Inspect each [open] at its own nesting depth. A directive inside
   a module argument cannot limit the names opened by the outer module.
   The ordinary directive parser distinguishes [using ()] from omission. *)
let check_agda_imports path =
  let tokens = Lex.scan (Source.of_string (read_file path)) in
  let cursor = Cursor.cursor_of tokens in
  let reject token =
    fail
      (Printf.sprintf "%s:%d:%d: Agda open requires an explicit using list" path
         (Lex.line tokens token) (Lex.column tokens token))
  in
  let rec scan pending =
    match Cursor.kind cursor with
    | Lex.End | Lex.Right_paren | Lex.Right_brace | Lex.Right_instance ->
        Option.iter reject pending
    | Lex.Left_paren | Lex.Left_brace | Lex.Left_instance ->
        ignore (Cursor.take cursor);
        Cursor.enter cursor;
        scan None;
        Cursor.leave cursor;
        if Cursor.kind cursor <> Lex.End then ignore (Cursor.take cursor);
        scan pending
    | Lex.Keyword when Cursor.word cursor "open" ->
        Option.iter reject pending;
        let token = Cursor.take cursor in
        ignore
          (Cursor.accept_keyword cursor "import"
          || Cursor.accept_keyword cursor "module");
        scan (Some token)
    | Lex.Keyword when Option.is_some pending ->
        let directive = Directives.directive cursor in
        if Option.is_none directive.using then Option.iter reject pending;
        scan None
    | kind ->
        if kind = Lex.Semicolon then Option.iter reject pending;
        ignore (Cursor.take cursor);
        scan pending
  in
  if Lex.has_errors tokens then fail (path ^ ": lexical error in Agda source");
  try scan None with
  | Concrete.Error diagnostic -> reject diagnostic.token
  | Concrete.Resource_exhausted -> fail (path ^ ": Agda import audit exhausted")

let check_imports path =
  if suffix ".agda" path then check_agda_imports path
  else check_ocaml_imports path

let lint_rules action sources =
  let module Directories = Map.Make (String) in
  let groups =
    List.fold_right
      (fun path groups ->
        Directories.update (Filename.dirname path)
          (fun group -> Some (path :: Option.value ~default:[] group))
          groups)
      sources Directories.empty
  in
  Directories.iter
    (fun _ paths -> emit_check_rule ~alias:"lint" ~action paths)
    groups

let import_sources () =
  let roots =
    if Sys.file_exists "apps" then "apps" :: implementation_roots
    else implementation_roots
  in
  let tests =
    if Sys.file_exists ".x/fixtures" then
      List.map (Filename.concat ".x/fixtures") (sorted_entries ".x/fixtures")
    else []
  in
  let ocaml =
    List.filter
      (fun path -> suffix ".ml" path || suffix ".mli" path)
      (List.concat_map files roots @ tests)
  in
  (* Use the same colocated proof inventory as [self_rule]. The rule
     generator never needs to glob Agda inputs under .x/fixtures. *)
  ocaml
  @ (if has_proof_prelude () then [ proof_prelude_source ] else [])
  @ List.map (with_extension ".agda") (implementations ())

let check_dependencies () =
  let require = function Ok value -> value | Error message -> fail message in
  let declarations =
    List.concat_map files implementation_roots
    |> List.filter (fun path -> Filename.basename path = "dune")
    |> Dependency_policy.check_libraries ~read:read_file
    |> require
  in
  run [ "dune"; "describe"; "external-lib-deps" ]
  |> Dependency_policy.check_report declarations
  |> require

(* Run the full native build while the remaining audits and the Agda proofs
   use the time that the build spends compiling and testing. The dependency
   audit runs first because it asks Dune for a report and Dune serializes
   access to the build directory. *)
let check_all ~mode progress agda =
  let native = ref None in
  Fun.protect
    ~finally:(fun () -> Option.iter stop_background !native)
    (fun () ->
      phase ~announce:true progress "Audit workspace inputs" (fun () ->
          check_dependencies ();
          native :=
            Some (start_background ~mode (native_build ~mode ~format:true));
          check_naming ();
          check_feature_summary ();
          Printf.sprintf "%d pinned fixtures" (check_fixtures ()));
      let background = Option.get !native in
      check_toolchain progress;
      check_proofs ~background ~mode progress agda;
      follow_native progress background;
      background.base)

let usage =
  "Usage: verify \
   <all|native|proofs|self|fixtures|oracle|naming|dependencies|io-boundaries|licenses> \
   [--agda PATH]\n\
   all, native, and proofs also accept [--full] [--no-cache].\n\
   oracle also accepts [--features [FILTER]] [--jobs N]: check only the owned\n\
   feature cases, optionally of one chapter (ch08, ch08_data_types, or\n\
   data_types), with at most N concurrent Agda processes (default 4).\n\
   oracle --upstream-accepted and oracle --upstream-rejected select one \
   upstream suite. oracle --proof-controls checks only the proof controls."

let record_verification ~native_log =
  let native_cases =
    Progress.count_cases
      (read_file (native_log ^ ".stdout.log")
      ^ read_file (native_log ^ ".stderr.log"))
  in
  let sources = List.concat_map files implementation_roots in
  let implementations = List.filter implementation sources in
  let count = List.length implementations in
  let tests = List.length (List.filter tested implementations) in
  let hashed =
    List.filter
      (fun path ->
        List.exists
          (fun ext -> suffix ext path)
          [ ".ml"; ".mli"; ".agda"; ".rs"; ".c"; ".snap" ])
      sources
  in
  let source_hashes = run ("sha256sum" :: hashed) in
  let time = Unix.gmtime (Unix.gettimeofday ()) in
  let date =
    Printf.sprintf "%04d-%02d-%02dT%02d:%02d:%02dZ" (time.tm_year + 1900)
      (time.tm_mon + 1) time.tm_mday time.tm_hour time.tm_min time.tm_sec
  in
  let report =
    Json.object_
      [
        ("schema", Json.int 1);
        ("date", Json.string date);
        ( "revision",
          Json.string (String.trim (run [ "git"; "rev-parse"; "HEAD" ])) );
        ( "dirty",
          Json.bool (String.trim (run [ "git"; "status"; "--porcelain" ]) <> "")
        );
        ("modules", Json.int count);
        ("specifications", Json.int count);
        ("tested_modules", Json.int tests);
        ("native_cases", Json.int native_cases);
        ("line_coverage", Json.null);
        ("branch_coverage", Json.null);
        ("native_refinement", Json.string "open");
        ("source_hashes", Json.string source_hashes);
      ]
  in
  make_directory ".tools/check_logs";
  Out_channel.with_open_bin ".tools/check_logs/verification.json"
    (fun channel -> output_string channel (Json.render report))

let print_logs () = Printf.printf "Logs  %s/\n%!" (log_directory ())
let default_scope = { selection = All_cases; jobs = 4 }

let parse_invocation () =
  match Array.to_list Sys.argv with
  | _ :: action :: arguments ->
      let supports_mode = List.mem action [ "all"; "native"; "proofs" ] in
      let oracle = action = "oracle" in
      let rec options agda mode scope = function
        | [] -> Some (action, agda, mode, scope)
        | "--agda" :: path :: rest -> options path mode scope rest
        | "--full" :: rest when supports_mode ->
            options agda (if mode = Uncached then Uncached else Full) scope rest
        | "--no-cache" :: rest when supports_mode ->
            options agda Uncached scope rest
        | "--features" :: filter :: rest
          when oracle && not (String.starts_with ~prefix:"--" filter) ->
            options agda mode
              { scope with selection = Features (Some filter) }
              rest
        | "--features" :: rest when oracle ->
            options agda mode { scope with selection = Features None } rest
        | "--upstream-accepted" :: rest when oracle ->
            options agda mode { scope with selection = Upstream_accepted } rest
        | "--upstream-rejected" :: rest when oracle ->
            options agda mode { scope with selection = Upstream_rejected } rest
        | "--proof-controls" :: rest when oracle ->
            options agda mode { scope with selection = Proof_controls } rest
        | "--jobs" :: jobs :: rest when oracle -> (
            match int_of_string_opt jobs with
            | Some jobs when jobs > 0 && jobs <= 64 ->
                options agda mode { scope with jobs } rest
            | _ -> None)
        | _ -> None
      in
      options "agda" Incremental default_scope arguments
  | _ -> None

let verification () =
  let action, agda, mode, scope =
    Option.value
      ~default:("invalid", "agda", Incremental, default_scope)
      (parse_invocation ())
  in
  let progress = make_progress () in
  match action with
  | "--help" | "help" ->
      print_endline usage;
      0
  | "all" ->
      let native_log = check_all ~mode progress agda in
      if mode <> Incremental then record_verification ~native_log;
      print_logs ();
      0
  | "native" ->
      check_native progress ~mode ~format:false;
      print_logs ();
      0
  | "proofs" ->
      check_proofs ~mode progress agda;
      print_logs ();
      0
  | "self" ->
      audit ~announce:true progress "Check specifications with ag2o" (fun () ->
          ignore (run [ "dune"; "build"; "@@self" ]));
      print_logs ();
      0
  | "check-rules" ->
      self_rule ();
      lint_rules "(run %{exe:../.x/verify/verify.exe} io-audit %{sources})"
        (io_sources ());
      lint_rules "(run %{exe:../.x/verify/verify.exe} import-audit %{sources})"
        (import_sources ());
      0
  | "feature-rules" ->
      feature_rules ();
      0
  | "dump-rules" ->
      dump_rules ();
      0
  | "upstream-accepted-rules" ->
      upstream_rules
        ~arguments:(fun warnings ->
          "\n   accept"
          ^ String.concat ""
              (List.map
                 (fun warning ->
                   Printf.sprintf " %S" (Upstream_case.show_warning warning))
                 warnings))
        (upstream_acceptances ());
      0
  | "upstream-rejected-rules" ->
      upstream_rules
        ~arguments:(fun case ->
          Printf.sprintf "\n   reject %S" (Upstream_case.agx_reason case))
        (upstream_rejections ());
      0
  | "feature-matrix" ->
      feature_matrix ();
      0
  | "fixtures" ->
      phase progress "Check fixture revisions and notices" (fun () ->
          Printf.sprintf "%d pinned fixtures" (check_fixtures ()));
      0
  | "oracle" ->
      check_oracle scope agda;
      0
  | "naming" ->
      audit progress "Check authored filenames" check_naming;
      0
  | "dependencies" ->
      audit progress "Check dependency boundaries" check_dependencies;
      0
  | "io-boundaries" ->
      audit progress "Check production I/O boundaries" (fun () ->
          check_io_boundaries (io_sources ()));
      0
  | "licenses" ->
      phase progress "Check crate licenses" (fun () ->
          Printf.sprintf "%d locked packages" (check_licenses ()));
      0
  | _ ->
      prerr_endline usage;
      2

let main () =
  match Array.to_list Sys.argv with
  | _ :: "import-audit" :: (_ :: _ as paths) ->
      List.iter check_imports paths;
      0
  | _ :: "io-audit" :: (_ :: _ as paths) ->
      check_io_boundaries paths;
      0
  | _ -> verification ()

let () =
  let code =
    try main () with
    | Failed message | Sys_error message ->
        prerr_endline ("check failed: " ^ message);
        1
    | Unix.Unix_error (error, operation, path) ->
        Printf.eprintf "check failed: %s %s: %s\n" operation path
          (Unix.error_message error);
        1
  in
  exit code
