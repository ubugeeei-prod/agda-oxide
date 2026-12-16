(* Development tasks use only the bundled standard library. Argument vectors
   cross process boundaries directly; no command is interpreted by a shell. *)

exception Child_failed of int

let dry_run = ref false
let system_environment = ref false
let use_snapshot_store = ref false

let interactive () =
  Unix.isatty Unix.stdout && Sys.getenv_opt "TERM" <> Some "dumb"

type output = Auto | Rich | Compact

let output_mode =
  ref
    (match Sys.getenv_opt "AGX_DEV_OUTPUT" with
    | Some "rich" -> Rich
    | Some "compact" -> Compact
    | _ -> Auto)

let output_name () =
  match !output_mode with Compact -> "compact" | _ -> "rich"

let color_mode =
  ref
    (match Sys.getenv_opt "AGX_DEV_COLOR" with
    | Some (("always" | "never") as color) -> color
    | _ -> "auto")

let status symbol code text =
  let color =
    !color_mode = "always"
    || !color_mode = "auto" && interactive ()
       && Sys.getenv_opt "NO_COLOR" = None
  in
  let mark =
    if color then "\027[" ^ code ^ "m" ^ symbol ^ "\027[0m" else symbol
  in
  Printf.printf "%s %s\n%!" mark text

let phase label work =
  if !dry_run then work ()
  else
    let started = Unix.gettimeofday () in
    if !output_mode = Rich then status "›" "36" label;
    match work () with
    | () ->
        status "✓" "32"
          (Printf.sprintf "%s · %.2fs" label
             (max 0. (Unix.gettimeofday () -. started)))
    | exception error ->
        status "✗" "31" label;
        raise error

let split_assignment entry =
  match String.index_opt entry '=' with
  | Some index ->
      Some
        ( String.sub entry 0 index,
          String.sub entry (index + 1) (String.length entry - index - 1) )
  | None -> None

(* The current environment with each named variable replaced: [Some value]
   sets it and [None] removes it. Replacements come first. *)
let environment_with replacements =
  let retained =
    Unix.environment () |> Array.to_list
    |> List.filter (fun entry ->
           match split_assignment entry with
           | Some (name, _) -> not (List.mem_assoc name replacements)
           | None -> true)
  in
  let assignments =
    List.filter_map
      (fun (name, value) -> Option.map (fun value -> name ^ "=" ^ value) value)
      replacements
  in
  Array.of_list (assignments @ retained)

(* The snapshot proposal store: the caller's AGX_SNAP_DIR when it is set and
   nonempty, else .tools/snap in the workspace. A relative store names a
   directory below the workspace, since tests run in other directories.
   lib/snap's Snap.store applies the same rule. *)
let snapshot_store () =
  let root = Sys.getcwd () in
  match Sys.getenv_opt "AGX_SNAP_DIR" with
  | Some directory when directory <> "" ->
      if Filename.is_relative directory then Filename.concat root directory
      else directory
  | _ -> Filename.concat root ".tools/snap"

let child_environment ?(extra = []) () =
  (* Keep Cargo's cache outside Dune's cleaned action directories without
     mutating the environment of this process. Only snapshot collection and
     review see the proposal store; other tests fail on a mismatch. [extra]
     adds replacements for one command. *)
  let cache = Filename.concat (Sys.getcwd ()) ".tools/cranelift" in
  let snapshots =
    if !use_snapshot_store then Some (snapshot_store ()) else None
  in
  environment_with
    (extra
    @ [
        ("AGX_SNAP_DIR", snapshots);
        ("AGX_CARGO_TARGET_DIR", Some cache);
        ("AGX_DEV_OUTPUT", Some (output_name ()));
        ("AGX_DEV_COLOR", Some !color_mode);
      ])

(* Runs a child with [extra] environment replacements on top of the usual
   child environment, or prints it when planning. *)
let execute_with extra arguments =
  match arguments with
  | [] -> invalid_arg "x: empty command"
  | program :: _ ->
      if !dry_run then (
        print_endline
          (String.concat " " (List.map (Printf.sprintf "%S") arguments));
        Unix.WEXITED 0)
      else
        let process =
          Unix.create_process_env program (Array.of_list arguments)
            (child_environment ~extra ())
            Unix.stdin Unix.stdout Unix.stderr
        in
        snd (Unix.waitpid [] process)

let execute arguments = execute_with [] arguments

let run_with extra arguments =
  match execute_with extra arguments with
  | Unix.WEXITED 0 -> ()
  | Unix.WEXITED code -> raise (Child_failed code)
  | Unix.WSIGNALED signal | Unix.WSTOPPED signal ->
      Printf.eprintf "x: child terminated by signal %d\n" signal;
      raise (Child_failed 1)

let run = run_with []

let rec ensure_directory path =
  if not (Sys.file_exists path) then (
    ensure_directory (Filename.dirname path);
    try Unix.mkdir path 0o755 with Unix.Unix_error (Unix.EEXIST, _, _) -> ())

(* Dune forwards concurrent builds through RPC, which can outlive a one-shot
   lock holder. Keep an entire x task on one side of that build boundary. *)
let with_worktree_lock task =
  if !dry_run then task ()
  else (
    ensure_directory ".tools";
    let lock =
      Unix.openfile ".tools/x.lock"
        [ Unix.O_CREAT; Unix.O_RDWR; Unix.O_CLOEXEC ]
        0o600
    in
    Fun.protect
      ~finally:(fun () -> Unix.close lock)
      (fun () ->
        let rec acquire command =
          try Unix.lockf lock command 0
          with Unix.Unix_error (Unix.EINTR, _, _) -> acquire command
        in
        (try acquire Unix.F_TLOCK
         with Unix.Unix_error ((Unix.EACCES | Unix.EAGAIN), _, _) ->
           prerr_endline "x: Waiting for another x task in this worktree.";
           acquire Unix.F_LOCK);
        task ()))

let darwin () =
  Sys.unix
  && Sys.file_exists "/usr/bin/uname"
  &&
  let channel =
    Unix.open_process_args_in "/usr/bin/uname" [| "uname"; "-s" |]
  in
  let name = In_channel.input_all channel in
  Unix.close_process_in channel = Unix.WEXITED 0 && String.trim name = "Darwin"

(* Dune gives generated alias modules its default flags. The compiler path
   is part of those actions, so key it on the assembler's deployment target. *)
let darwin_compilers =
  lazy
    (match Sys.getenv_opt "MACOSX_DEPLOYMENT_TARGET" with
    | Some target
      when target <> "" && (not !dry_run)
           && Sys.file_exists "_opam/bin/ocamlc"
           && darwin () ->
        let key = Digest.to_hex (Digest.string target) in
        let directory =
          Filename.concat (Sys.getcwd ()) (".tools/darwin_compilers/" ^ key)
        in
        ensure_directory directory;
        let link tool =
          if Sys.file_exists (Filename.concat "_opam/bin" tool) then
            let source = Filename.concat "../../../_opam/bin" tool in
            let destination = Filename.concat directory tool in
            try Unix.symlink source destination
            with Unix.Unix_error (Unix.EEXIST, _, _) ->
              if Unix.readlink destination <> source then
                failwith ("unexpected compiler link: " ^ destination)
        in
        List.iter
          (fun tool ->
            link tool;
            link (tool ^ ".opt"))
          [ "ocamlc"; "ocamlopt"; "ocamldep"; "ocamlmklib"; "ocamlobjinfo" ];
        Some directory
    | _ -> None)

let opam arguments =
  let command = [ "opam"; "exec"; "--switch=."; "--" ] in
  match Lazy.force darwin_compilers with
  | None -> run (command @ arguments)
  | Some directory ->
      (* BSD env expands the path after opam has modified the environment. *)
      let path = "PATH=\"${AGX_DARWIN_COMPILERS}:${PATH}\"" in
      run_with
        [ ("AGX_DARWIN_COMPILERS", Some directory) ]
        (command @ [ "/usr/bin/env"; "-S"; path ] @ arguments)

let build targets = opam ([ "dune"; "build" ] @ targets)
let cli_target = "agda-oxide/bin/ag2o.exe"
let agx = "_build/default/" ^ cli_target
let verifier = "_build/default/.x/verify/verify.exe"
let benchmark = "_build/default/.x/bench/bench.exe"
let mutator = "_build/default/.x/mutate/mutate_run.exe"
let coverage = "_build/default/.x/cover/cover_run.exe"
let snapshots = "_build/default/.x/snap/snap_run.exe"
let replayer = "_build/default/.x/replay/replay_run.exe"
let documentation = "_build/default/.x/docs/docs_run.exe"

let verify action arguments =
  let cache =
    if List.mem "--no-cache" arguments then [ "--cache=disabled" ] else []
  in
  phase "Prepare verifier" (fun () ->
      build (cache @ [ ".x/verify/verify.exe" ]));
  opam (verifier :: action :: arguments)

(* Measurements of the server build the release CLI with the benchmark runner. *)
let build_release_server () =
  build [ "--profile"; "release"; cli_target; ".x/bench/bench.exe" ]

let dashboard output =
  build [ ".x/bench/bench.exe" ];
  opam
    [
      benchmark;
      "dashboard";
      ".tools/check_logs/verification.json";
      ".x/bench/history/2026_12_13_package_coverage_014ef8eb/results.json";
      ".x/bench/history/2026_12_11_shared_import_state/trunk_samples.csv";
      output;
    ]

let toolchain () =
  run
    [
      "opam";
      "list";
      "--switch=.";
      "--installed";
      "--columns=name,version";
      "oxcaml-compiler";
      "dune";
      "ocamlformat";
    ];
  run [ "agda"; "--version" ]

(* Setup fetches only public repositories, and always over anonymous HTTPS.
   A user's global git configuration may rewrite https://github.com/ to SSH,
   which fails wherever no key is loaded, so setup's git and opam commands
   read no global or system git configuration and never prompt. *)
let over_https =
  [
    ("GIT_CONFIG_GLOBAL", Some "/dev/null");
    ("GIT_CONFIG_NOSYSTEM", Some "1");
    ("GIT_TERMINAL_PROMPT", Some "0");
  ]

let run_over_https arguments =
  match execute_with over_https arguments with
  | Unix.WEXITED 0 -> ()
  | Unix.WEXITED code -> raise (Child_failed code)
  | Unix.WSIGNALED _ | Unix.WSTOPPED _ -> raise (Child_failed 1)

(* The fixtures are pinned commits. Fetch only those commits, all at once,
   instead of each upstream's full history. *)
let fetch_fixtures () =
  run_over_https
    [ "git"; "submodule"; "update"; "--init"; "--depth"; "1"; "--jobs"; "8" ]

(* The toolchain comes first, so that a fixture that cannot be fetched does
   not leave the workspace without a compiler; setup still fails if the
   fixtures are missing at the end. *)
let setup () =
  (match execute [ "opam"; "switch"; "list"; "--short" ] with
  | Unix.WEXITED 0 -> ()
  | _ -> run_over_https [ "opam"; "init"; "--bare"; "--no-setup"; "--yes" ]);
  if !dry_run || not (Sys.file_exists "_opam/.opam-switch/switch-config") then
    run_over_https
      [
        "opam";
        "switch";
        "create";
        ".";
        "--yes";
        "--no-switch";
        "--assume-depexts";
        "--packages=oxcaml-compiler.5.4.0-ox9";
        "--repos=ox=git+https://github.com/oxcaml/opam-repository.git,default";
      ];
  run_over_https
    [
      "opam";
      "install";
      "--switch=.";
      "--yes";
      "--assume-depexts";
      "oxcaml-compiler.5.4.0-ox9";
      "dune.3.22.2+ox";
      "ocamlformat.0.29.0+ox";
      "qcheck-core.0.91";
    ];
  build [ ".x/x.exe" ];
  toolchain ();
  fetch_fixtures ()

let usage =
  "Usage: x [--system] [--plan] [--output rich|compact] [--color \
   auto|always|never] \
   <setup|build|clean|test|check|fmt|fmt-check|oracle|feature-matrix|corpus|toolchain|bench|bench-agda|bench-lsp|bench-lsp-session|profile|benchmark|dashboard|mutate|cover|snap|replay|docs>\n\
   Benchmark, profile, corpus, mutate, cover, snapshot, and replay arguments \
   are forwarded unchanged.\n\
   replay checks freshly seeded differential cases with pinned Agda.\n\
   docs builds the documentation from Markdown with ag2o-docs_site into\n\
   _build/docs_agda and compares each page with the source the site build\n\
   last wrote to web/docs.\n\
   oracle accepts --features [FILTER] and --jobs N for the owned feature\n\
   cases. oracle --upstream-accepted and oracle --upstream-rejected select one \
   upstream suite. oracle --proof-controls checks only the proof controls.\n\
   feature-matrix regenerates the feature READMEs from the snapshots.\n\
   test waits for the native test result. On Unix, test --background starts\n\
   a detached run. Follow it with test --status or test --wait [ID].\n\
   check and test accept --full to rerun verification and --no-cache to also \
   bypass cached proofs and Dune's shared build cache.\n\
   dashboard accepts --output PATH for the generated SVG.\n\
   --plan prints argument vectors without executing commands.\n\
   --system uses the current environment without invoking Nix."

let valid = function
  | [
      ( "setup" | "build" | "clean" | "fmt" | "fmt-check" | "toolchain"
      | "dashboard" | "docs" );
    ] ->
      true
  | "oracle" :: _ -> true
  | [ "test"; "--background" ] -> Sys.unix
  | [ "test"; "--foreground" ]
  | [ "test"; ("--status" | "--wait") ]
  | [ "test"; ("--status" | "--wait"); _ ] ->
      true
  | ("check" | "test") :: flags ->
      List.for_all
        (function "--full" | "--no-cache" -> true | _ -> false)
        flags
  | ( "bench" | "bench-agda" | "bench-lsp" | "bench-lsp-session" | "profile"
    | "corpus" )
    :: _ ->
      true
  | ("snap" | "cover" | "replay") :: _ -> true
  | "mutate" :: _ :: _ -> true
  | [ "benchmark" ] | [ "benchmark"; _ ] -> true
  | [ "feature-matrix" ] -> true
  | [ "dashboard"; "--output"; _ ] -> true
  | _ -> false

let on_path program =
  let directories =
    match Sys.getenv_opt "PATH" with
    | None -> []
    | Some paths -> String.split_on_char ':' paths
  in
  List.exists
    (fun directory ->
      let file =
        Filename.concat (if directory = "" then "." else directory) program
      in
      try
        Unix.access file [ Unix.X_OK ];
        not (Sys.is_directory file)
      with Unix.Unix_error _ | Sys_error _ -> false)
    directories

(* Entering the development shell evaluates the flake and runs its setup hooks
   for every task. That costs seconds in a worktree with uncommitted changes,
   where Nix cannot use its evaluation cache. Capture the shell's environment
   once for the current flake.nix and flake.lock, keep its store paths alive
   through a profile, and re-enter by executing this program with it. *)
let shell_directory = ".tools/nix"
let shell_profile = Filename.concat shell_directory "develop"

let shell_cache () =
  let digest path = Digest.to_hex (Digest.file path) in
  Filename.concat shell_directory
    (Printf.sprintf "develop_%s.env"
       (Digest.to_hex
          (Digest.string
             (String.concat "\000"
                [ "agx-develop-v1"; digest "flake.nix"; digest "flake.lock" ]))))

(* These describe one shell session or terminal rather than the toolchain.
   In particular, the shell's temporary directory is removed when it exits. *)
let session_variable name =
  List.mem name
    [
      "_";
      "OLDPWD";
      "PWD";
      "SHLVL";
      "SHELL";
      "TERM";
      "TMPDIR";
      "TMP";
      "TEMP";
      "TEMPDIR";
      "NIX_BUILD_TOP";
      "NIX_LOG_FD";
      "out";
    ]

(* Record each toolchain variable as a value to set, or as a prefix to the
   caller's value when the shell only prepended entries, as it does for PATH. *)
let shell_record (name, value) =
  if session_variable name then None
  else
    match Sys.getenv_opt name with
    | Some outer when outer = value -> None
    | Some outer
      when outer <> "" && String.ends_with ~suffix:(":" ^ outer) value ->
        Some
          ( "prefix",
            name,
            String.sub value 0 (String.length value - String.length outer) )
    | _ -> Some ("set", name, value)

let capture_shell cache =
  ensure_directory shell_directory;
  let channel =
    Unix.open_process_args_in "nix"
      [|
        "nix"; "develop"; "--profile"; shell_profile; "--command"; "env"; "-0";
      |]
  in
  let output = In_channel.input_all channel in
  (match Unix.close_process_in channel with
  | Unix.WEXITED 0 -> ()
  | Unix.WEXITED code -> raise (Child_failed code)
  | Unix.WSIGNALED _ | Unix.WSTOPPED _ -> raise (Child_failed 1));
  let records =
    String.split_on_char '\000' output
    |> List.filter_map split_assignment
    |> List.filter_map shell_record
  in
  if not (List.exists (fun (_, name, _) -> name = "AGX_DEV_SHELL") records) then
    failwith "nix develop did not provide the development shell";
  let temporary = cache ^ ".tmp" in
  Out_channel.with_open_bin temporary (fun channel ->
      List.iter
        (fun (mode, name, value) ->
          List.iter
            (fun field ->
              output_string channel field;
              output_char channel '\000')
            [ mode; name; value ])
        records);
  Sys.rename temporary cache

let shell_environment cache =
  let rec records = function
    | mode :: name :: value :: rest -> (mode, name, value) :: records rest
    | [ "" ] | [] -> []
    | _ -> failwith ("malformed development environment: " ^ cache)
  in
  (* A prefix applies to the caller's value, or stands alone without it. *)
  let resolve mode name recorded =
    match (mode, Sys.getenv_opt name) with
    | "set", _ -> recorded
    | "prefix", Some outer when outer <> "" -> recorded ^ outer
    | "prefix", _ ->
        let length = String.length recorded in
        if length > 0 && recorded.[length - 1] = ':' then
          String.sub recorded 0 (length - 1)
        else recorded
    | _ -> failwith ("malformed development environment: " ^ cache)
  in
  In_channel.with_open_bin cache In_channel.input_all
  |> String.split_on_char '\000'
  |> records
  |> List.map (fun (mode, name, recorded) ->
         (name, Some (resolve mode name recorded)))
  |> environment_with

let enter_environment ~testing =
  if
    (not !dry_run) && (not !system_environment)
    && Sys.getenv_opt "AGX_DEV_SHELL" <> Some "1"
    && on_path "nix"
  then (
    if testing && !output_mode = Rich then
      status "›" "36" "Prepare test environment";
    let executable =
      if Filename.is_relative Sys.executable_name then
        Filename.concat (Sys.getcwd ()) Sys.executable_name
      else Sys.executable_name
    in
    let cache = shell_cache () in
    (* The profile is a garbage-collection root for the captured store paths;
       without it, capture the shell again. *)
    if not (Sys.file_exists cache && Sys.file_exists shell_profile) then
      capture_shell cache;
    Unix.execve executable Sys.argv (shell_environment cache))

let dispatch = function
  | [ "setup" ] -> setup ()
  | [ "toolchain" ] -> toolchain ()
  | [ "build" ] ->
      let display =
        if !output_mode = Rich && interactive () then "progress" else "quiet"
      in
      phase "Build workspace" (fun () ->
          build [ "--display=" ^ display; "--profile"; "dev"; "@all" ])
  | [ "clean" ] ->
      phase "Clean build outputs" (fun () -> opam [ "dune"; "clean" ])
  | [ "test"; "--foreground" ] -> verify "native" []
  | "test" :: arguments -> verify "native" arguments
  | "check" :: arguments -> verify "all" arguments
  | [ "fmt" ] -> opam [ "dune"; "fmt" ]
  | [ "fmt-check" ] -> build [ "@fmt" ]
  | "oracle" :: arguments -> verify "oracle" arguments
  | [ "feature-matrix" ] -> verify "feature-matrix" []
  | "corpus" :: arguments ->
      build [ "--profile"; "dev"; cli_target; ".x/bench/bench.exe" ];
      opam (benchmark :: "corpus" :: agx :: arguments)
  | [ "dashboard" ] -> dashboard ".x/bench/dashboard.svg"
  | [ "dashboard"; "--output"; output ] -> dashboard output
  | (("bench" | "bench-agda" | "profile") as action) :: arguments ->
      build [ "--profile"; "release"; ".x/bench/bench.exe" ];
      opam (benchmark :: action :: arguments)
  | (("bench-lsp" | "bench-lsp-session") as action) :: arguments ->
      build_release_server ();
      opam (benchmark :: action :: agx :: arguments)
  | "mutate" :: arguments ->
      build [ ".x/mutate/mutate_run.exe" ];
      opam (mutator :: arguments)
  | "cover" :: arguments ->
      build [ ".x/cover/cover_run.exe" ];
      opam (coverage :: arguments)
  | "replay" :: arguments ->
      (* The generators are the elaboration tests. *)
      build [ ".x/replay/replay_run.exe"; "@agda-oxide/semantics/elab/all" ];
      opam (replayer :: arguments)
  | [ "docs" ] ->
      build [ "--profile"; "release"; cli_target; ".x/docs/docs_run.exe" ];
      opam
        [
          documentation;
          agx;
          "lib/agda";
          "web/docs/content";
          "web/docs";
          "_build/docs_agda";
        ]
  | "snap" :: "test" :: targets ->
      if not (List.for_all (String.starts_with ~prefix:"@") targets) then
        invalid_arg "x snap test: expected Dune aliases beginning with @";
      use_snapshot_store := true;
      if targets = [] then verify "native" [ "--full" ]
      else build ("--force" :: targets)
  | "snap" :: arguments ->
      build [ ".x/snap/snap_run.exe" ];
      use_snapshot_store := true;
      opam (snapshots :: arguments)
  | ([ "benchmark" ] | [ "benchmark"; _ ]) as arguments ->
      let output =
        match arguments with
        | [ _; output ] -> output
        | _ -> ".tools/benchmarks"
      in
      build_release_server ();
      run [ "node"; ".x/bench/collect.mjs"; agx; benchmark; output ]
  | _ -> invalid_arg "x: invalid task"

let main () =
  let module TestRun = Test_run in
  let arguments = List.tl (Array.to_list Sys.argv) in
  let rec options = function
    | "--plan" :: rest ->
        dry_run := true;
        options rest
    | "--system" :: rest ->
        system_environment := true;
        options rest
    | "--output" :: "rich" :: rest ->
        output_mode := Rich;
        options rest
    | "--output" :: "compact" :: rest ->
        output_mode := Compact;
        options rest
    | "--color" :: (("auto" | "always" | "never") as color) :: rest ->
        color_mode := color;
        options rest
    | rest -> rest
  in
  let arguments = options arguments in
  match arguments with
  | [] | [ "--help" ] | [ "help" ] ->
      print_endline usage;
      0
  | arguments when valid arguments ->
      if not (Sys.file_exists "dune-workspace") then
        failwith "run x from the repository root";
      (if !output_mode = Auto then
         output_mode :=
           match arguments with
           | "test" :: _ -> Rich
           | _ -> if interactive () then Rich else Compact);
      (match arguments with
      | "test" :: (("--status" | "--wait") as action) :: selected ->
          if !dry_run then print_endline ("test " ^ action)
          else
            let code =
              TestRun.observe ~status ~wait:(action = "--wait") selected
            in
            if code <> 0 then raise (Child_failed code)
      | [ "test"; "--background" ] ->
          if !dry_run then print_endline "test --background"
          else TestRun.start ~status ~ensure_directory
      | _ ->
          enter_environment ~testing:(List.hd arguments = "test");
          with_worktree_lock (fun () -> dispatch arguments));
      0
  | _ ->
      prerr_endline usage;
      2

let () =
  let code =
    try main () with
    | Child_failed code -> code
    | Failure message | Sys_error message ->
        prerr_endline ("x: " ^ message);
        1
    | Unix.Unix_error (error, operation, path) ->
        Printf.eprintf "x: %s %s: %s\n" operation path
          (Unix.error_message error);
        1
  in
  exit code
