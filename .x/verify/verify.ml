(* Developer orchestration only. None of these processes are part of agx's
   compiler pipeline or distributed runtime. Arguments never pass through a shell. *)

exception Failed = Logged_command.Failed

let fail, make_directory, read_file =
  Logged_command.(fail, make_directory, read_file)

let log_directory = Logged_command.log_directory
let spawn_logged, command_output = Logged_command.(spawn_logged, command_output)
let run = Logged_command.run

let files, implementation_roots, tested, suffix =
  Inventory.(files, implementation_roots, tested, suffix)

let resolved_agda_libraries, library_modules, check_fixtures =
  Verification_inputs.(resolved_agda_libraries, library_modules, check_fixtures)

type verification = Native_build.verification = Incremental | Full | Uncached

let start_background, stop_background, background_failure =
  Native_build.(start_background, stop_background, background_failure)

let native_build, follow_native, run_native =
  Native_build.(native_build, follow_native, run_native)

let make_progress () =
  let mode =
    if Logged_command.compact_output () then Progress.Compact else Rich
  in
  let term = Sys.getenv_opt "TERM" in
  let interactive = Unix.isatty Unix.stdout && term <> Some "dumb" in
  let preference =
    match Sys.getenv_opt "AGX_DEV_COLOR" with
    | Some "always" -> Progress.Always
    | Some "never" -> Never
    | _ -> Auto
  in
  let color =
    Progress.color_enabled preference ~interactive
      ~no_color:(Sys.getenv_opt "NO_COLOR" <> None)
      ~term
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

let proof_workers () =
  match Sys.getenv_opt "AGX_PROOF_JOBS" with
  | None -> min 8 (Domain.recommended_domain_count ())
  | Some text -> (
      match int_of_string_opt text with
      | Some jobs when jobs >= 1 && jobs <= 16 -> jobs
      | _ -> fail "AGX_PROOF_JOBS must be between 1 and 16")

(* Check each group of sources, one source per directory at a time: Agda
   resolves local imports there and can write their interface files as well.
   Keep a directory's slot until it drains so longer groups can finish
   without waiting behind the other directories. [on_pass] receives each
   source that checks. A failed concurrent
   [background] build stops the run; any other status of it is kept for the
   native phase. *)
let run_proof_groups ?background progress ~invocation ~completed ~total ~on_pass
    groups =
  let completed = ref completed in
  let pending = groups |> List.to_seq |> Queue.of_seq in
  let workers = proof_workers () in
  let active = Hashtbl.create workers in
  let start path rest =
    let arguments = invocation path in
    let pid, log = spawn_logged (Array.of_list arguments) in
    Hashtbl.add active pid (path, rest, arguments, log)
  in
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
          | path :: rest -> start path rest
        done;
        let pid, status = Unix.waitpid [] (-1) in
        match background with
        | Some background when pid = background.Native_build.pid ->
            background.status <- Some status;
            if status <> Unix.WEXITED 0 then background_failure background
        | _ -> (
            match Hashtbl.find_opt active pid with
            | None -> ()
            | Some (path, rest, arguments, log) -> (
                Hashtbl.remove active pid;
                ignore (command_output ~expected:0 arguments status log);
                on_pass path;
                incr completed;
                Progress.update progress ~completed:!completed ~total
                  (Filename.basename path);
                match rest with [] -> () | path :: rest -> start path rest))
      done)

let check_proofs ?background ~mode progress agda =
  phase ~announce:true progress "Check specifications with Agda" (fun () ->
      let specifications = Verification_inputs.proof_targets () in
      let libraries = resolved_agda_libraries () in
      let modules =
        List.concat_map (fun (library, _) -> library_modules library) libraries
      in
      if libraries <> [] then (
        Exec.make_directories (Filename.dirname Proof_stamp.libraries_file);
        Exec.write_file Proof_stamp.libraries_file
          (Agda_library.libraries_file (List.map fst libraries)));
      let targets = specifications @ modules in
      let total = List.length targets in
      let checker =
        lazy
          (match Proof_stamp.checker agda with
          | Ok checker -> checker
          | Error message -> fail message)
      in
      let invocation = Proof_stamp.invocation ~libraries ~agda in
      let specification_inputs = Proof_stamp.inputs ~libraries in
      let inputs = Proof_stamp.observe ~list:files in
      let stamp inputs path =
        Filename.concat Proof_stamp.cache
          (Proof_stamp.key ~checker:(Lazy.force checker)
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
        let current = Proof_stamp.observe ~list:files in
        List.iter
          (fun path ->
            let now = specification_inputs current path in
            if now = specification_inputs inputs path then
              Out_channel.with_open_bin (stamp now path) ignore)
          !passed
      in
      let reused = List.length unchanged in
      if mode <> Uncached && changed <> [] then make_directory Proof_stamp.cache;
      Fun.protect
        ~finally:(fun () ->
          (* A stamp that cannot be written only means the proof runs again. *)
          if mode <> Uncached then try record () with Sys_error _ -> ())
        (fun () ->
          run_proof_groups ?background progress ~invocation ~completed:reused
            ~total
            ~on_pass:(fun path -> passed := path :: !passed)
            (Proof_stamp.groups changed));
      (* Foreign libraries hold trusted bindings, so they are counted apart
         from the safe library modules. *)
      let foreign =
        List.concat_map
          (fun ((library : Agda_library.t), _) ->
            if library.foreign then library_modules library else [])
          libraries
      in
      let checked =
        if modules = [] then
          Printf.sprintf "%d safe specifications" (List.length specifications)
        else
          Printf.sprintf "%d safe specifications · %d library modules%s"
            (List.length specifications)
            (List.length modules - List.length foreign)
            (if foreign = [] then ""
             else Printf.sprintf " · %d foreign modules" (List.length foreign))
      in
      if reused = 0 then checked
      else Printf.sprintf "%s · %d unchanged" checked reused)

let check_toolchain progress =
  phase progress "Check toolchain and licenses" (fun () ->
      if
        not
          (Verification_inputs.contains
             (run [ "ocamlopt"; "-help" ])
             "-extension-universe")
      then fail "native checks require OxCaml. Run nix run .#x -- setup.";
      let compiler = String.trim (run [ "ocamlopt"; "-version" ]) in
      let packages = Workspace_audit.check_licenses () in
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

let check_native progress ~mode ~format =
  check_toolchain progress;
  run_native ~mode progress (native_build ~mode ~format)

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
          Workspace_audit.check_dependencies ();
          Workspace_audit.check_lines ~strict:false;
          native :=
            Some (start_background ~mode (native_build ~mode ~format:true));
          Workspace_audit.check_naming ();
          Verification_inputs.check_feature_summary ();
          Printf.sprintf "%d pinned fixtures" (check_fixtures ()));
      let background = Option.get !native in
      check_toolchain progress;
      check_proofs ~background ~mode progress agda;
      follow_native progress background;
      background.Native_build.base)

let record_verification ~native_log =
  let native_cases =
    Progress.count_cases
      (read_file (native_log ^ ".stdout.log")
      ^ read_file (native_log ^ ".stderr.log"))
  in
  let sources = List.concat_map files implementation_roots in
  let implementations = List.filter Inventory.implementation sources in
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

let verification ({ action; agda; mode; scope } : Invocation.t) =
  let progress = make_progress () in
  match action with
  | Help ->
      print_endline Invocation.usage;
      0
  | All ->
      let native_log = check_all ~mode progress agda in
      if mode <> Incremental then record_verification ~native_log;
      print_logs ();
      0
  | Native ->
      check_native progress ~mode ~format:false;
      0
  | Proofs ->
      check_proofs ~mode progress agda;
      print_logs ();
      0
  | Self ->
      audit ~announce:true progress "Check specifications with ag2o" (fun () ->
          ignore (run [ "dune"; "build"; "@@self" ]));
      print_logs ();
      0
  | Check_rules ->
      let prelude =
        if Proof_stamp.has_prelude () then Some Proof_stamp.prelude else None
      in
      print_string
        (Check_rules.self ~prelude (Verification_inputs.specifications ()));
      print_string
        (Check_rules.libraries ~modules:library_modules
           (resolved_agda_libraries ()));
      print_string
        (Check_rules.lint
           ~action:"(run %{exe:../.x/verify/verify.exe} io-audit %{sources})"
           (Verification_inputs.io_sources ()));
      print_string
        (Check_rules.lint
           ~action:
             "(run %{exe:../.x/verify/verify.exe} import-audit %{sources})"
           (Verification_inputs.import_sources ()));
      0
  | Feature_rules ->
      Verification_inputs.feature_rules ();
      0
  | Dump_rules ->
      Verification_inputs.dump_rules ();
      0
  | Javascript_rules ->
      print_string
        (Fixture_rules.javascript (Verification_inputs.javascript_cases ()));
      0
  | Upstream_accepted_rules ->
      Fixture_rules.upstream
        ~arguments:(fun warnings ->
          "\n   accept"
          ^ String.concat ""
              (List.map
                 (fun warning ->
                   Printf.sprintf " %S" (Upstream_case.show_warning warning))
                 warnings))
        (Verification_inputs.upstream_acceptances ())
      |> print_string;
      0
  | Upstream_rejected_rules ->
      Fixture_rules.upstream
        ~arguments:(fun case ->
          Printf.sprintf "\n   reject %S" (Upstream_case.agx_reason case))
        (Verification_inputs.upstream_rejections ())
      |> print_string;
      0
  | Feature_matrix ->
      Verification_inputs.feature_matrix ();
      0
  | Fixtures ->
      phase progress "Check fixture revisions and notices" (fun () ->
          Printf.sprintf "%d pinned fixtures" (check_fixtures ()));
      0
  | Oracle ->
      Oracle.check scope agda;
      0
  | Naming ->
      audit progress "Check authored filenames" Workspace_audit.check_naming;
      0
  | Lines ->
      audit progress "Check the 666-line source limit" (fun () ->
          Workspace_audit.check_lines ~strict:true);
      0
  | Dependencies ->
      audit progress "Check dependency boundaries"
        Workspace_audit.check_dependencies;
      0
  | Io_boundaries ->
      audit progress "Check production I/O boundaries" (fun () ->
          Source_audit.check_io_boundaries (Verification_inputs.io_sources ()));
      0
  | Licenses ->
      phase progress "Check crate licenses" (fun () ->
          Printf.sprintf "%d locked packages"
            (Workspace_audit.check_licenses ()));
      0

let main () =
  match Invocation.parse (List.tl (Array.to_list Sys.argv)) with
  | Some (Verify invocation) -> verification invocation
  | Some (Import_audit paths) ->
      List.iter Source_audit.check_imports paths;
      0
  | Some (Io_audit paths) ->
      Source_audit.check_io_boundaries paths;
      0
  | None ->
      prerr_endline Invocation.usage;
      2

let () =
  let code =
    try main () with
    | Failed message | Source_audit.Rejected message | Sys_error message ->
        prerr_endline ("check failed: " ^ message);
        1
    | Unix.Unix_error (error, operation, path) ->
        Printf.eprintf "check failed: %s %s: %s\n" operation path
          (Unix.error_message error);
        1
  in
  exit code
