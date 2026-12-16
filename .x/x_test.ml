let describe, assert_eq = Test.(describe, assert_eq)
let require, equal_string, contains = Test.(require, equal_string, contains)
let executable = Filename.concat (Sys.getcwd ()) "x.exe"

let mock_child () =
  match (Sys.getenv_opt "AGX_X_MOCK", Filename.basename Sys.argv.(0)) with
  | Some "1", ("opam" | "agda") ->
      Array.iter print_endline Sys.argv;
      Printf.printf "cargo-cache=%s\n"
        (Option.value ~default:"missing"
           (Sys.getenv_opt "AGX_CARGO_TARGET_DIR"));
      Printf.printf "output=%s\n"
        (Option.value ~default:"missing" (Sys.getenv_opt "AGX_DEV_OUTPUT"));
      Printf.printf "color=%s\n"
        (Option.value ~default:"missing" (Sys.getenv_opt "AGX_DEV_COLOR"));
      Printf.printf "snapshot=%s\n"
        (Option.value ~default:"missing" (Sys.getenv_opt "AGX_SNAP_DIR"));
      Printf.printf "shell=%s\n"
        (Option.value ~default:"missing" (Sys.getenv_opt "AGX_X_SHELL"));
      exit
        (match Sys.getenv_opt "AGX_MOCK_EXIT" with
        | Some code when Array.mem "native" Sys.argv -> int_of_string code
        | _ -> 0)
  | Some "1", "nix" -> (
      (* A development shell that counts its entries and prepends to PATH. *)
      match Array.to_list Sys.argv with
      | [ _; "develop"; "--profile"; profile; "--command"; "env"; "-0" ] ->
          Out_channel.with_open_bin profile ignore;
          Out_channel.with_open_gen [ Open_append; Open_creat; Open_binary ]
            0o600 "nix_entries.log" (fun channel ->
              output_string channel "develop\n");
          List.iter
            (fun entry -> print_string (entry ^ "\000"))
            [
              "AGX_DEV_SHELL=1";
              "AGX_X_SHELL=entered";
              "TMPDIR=/removed/with/the/shell";
              "PATH=/nix/store/missing/bin:"
              ^ Option.value ~default:"" (Sys.getenv_opt "PATH");
            ];
          exit 0
      | _ ->
          prerr_endline "unexpected nix invocation";
          exit 97)
  | _ -> ()

(* This test executable, which stands in for the tools that x runs. *)
let mock_tool directory name =
  let self = Exec.absolute Sys.executable_name in
  Unix.symlink self (Filename.concat directory name)

let invoke ?environment arguments =
  Exec.in_directory ".." (fun () ->
      Exec.run ?environment (executable :: arguments))

let () =
  mock_child ();
  describe "x" @@ fun it ->
  it "should ensure that planning does not execute" (fun () ->
      let result = invoke [ "--plan"; "check" ] in
      assert_eq ~expected:(Exec.Exited 0) result.status;
      require
        (contains result.stdout
           "\"_build/default/.x/verify/verify.exe\" \"all\"")
        "the full verification action disappeared";
      require
        (contains result.stdout ".x/verify/verify.exe")
        "native verifier disappeared");
  it "should forward forced verification and bypass the shared build cache"
    (fun () ->
      let result = invoke [ "--plan"; "check"; "--full"; "--no-cache" ] in
      require (result.status = Exec.Exited 0) result.stderr;
      require
        (contains result.stdout
           "\"dune\" \"build\" \"--cache=disabled\" \".x/verify/verify.exe\"")
        "the verifier build can still use the shared cache";
      require
        (contains result.stdout
           "\"_build/default/.x/verify/verify.exe\" \"all\" \"--full\" \
            \"--no-cache\"")
        "the verification options were not forwarded");
  it "should show compact build status with color confined to its marker"
    (fun () ->
      Exec.with_directory (fun directory ->
          mock_tool directory "opam";
          let environment = [| "PATH=" ^ directory; "AGX_X_MOCK=1" |] in
          let result = invoke ~environment [ "--color"; "always"; "build" ] in
          assert_eq ~expected:(Exec.Exited 0) result.status;
          require
            (contains result.stdout "--display=quiet")
            "redirected builds should use the quiet Dune display";
          require
            (contains result.stdout "\027[32m✓\027[0m Build workspace · ")
            "the build status did not keep the label in the default color";
          assert_eq ~expected:false (contains result.stdout "› Build workspace")));
  it "should wait for another x task before launching a build" (fun () ->
      Exec.with_directory (fun root ->
          Exec.in_directory root (fun () ->
              Out_channel.with_open_bin "dune-workspace" ignore;
              Unix.mkdir ".tools" 0o700;
              mock_tool root "opam";
              let lock =
                Unix.openfile ".tools/x.lock"
                  [ Unix.O_CREAT; Unix.O_RDWR; Unix.O_CLOEXEC ]
                  0o600
              in
              Fun.protect
                ~finally:(fun () -> Unix.close lock)
                (fun () ->
                  Unix.lockf lock Unix.F_LOCK 0;
                  let output =
                    Unix.openfile "build.log"
                      [ Unix.O_CREAT; Unix.O_WRONLY; Unix.O_CLOEXEC ]
                      0o600
                  in
                  let child =
                    Fun.protect
                      ~finally:(fun () -> Unix.close output)
                      (fun () ->
                        Unix.create_process_env executable
                          [| executable; "--system"; "build" |]
                          [| "PATH=" ^ root; "AGX_X_MOCK=1" |]
                          Unix.stdin output output)
                  in
                  let reaped = ref false in
                  Fun.protect
                    ~finally:(fun () ->
                      if not !reaped then (
                        (try Unix.kill child Sys.sigkill
                         with Unix.Unix_error (Unix.ESRCH, _, _) -> ());
                        ignore (Unix.waitpid [] child)))
                    (fun () ->
                      let deadline = Unix.gettimeofday () +. 5. in
                      let rec wait_for_notice () =
                        let text = Exec.read_file "build.log" in
                        if contains text "Waiting for another x task" then text
                        else if Unix.gettimeofday () >= deadline then
                          Test.fail
                            ("the build did not report its wait: " ^ text)
                        else (
                          Unix.sleepf 0.01;
                          wait_for_notice ())
                      in
                      let waiting = wait_for_notice () in
                      assert_eq ~expected:false
                        (contains waiting "--display=quiet");
                      Unix.lockf lock Unix.F_ULOCK 0;
                      let rec wait_for_build () =
                        match Unix.waitpid [ Unix.WNOHANG ] child with
                        | 0, _ ->
                            if Unix.gettimeofday () >= deadline then
                              Test.fail "the waiting build did not resume";
                            Unix.sleepf 0.01;
                            wait_for_build ()
                        | _, status ->
                            reaped := true;
                            status
                      in
                      let status = wait_for_build () in
                      assert_eq ~expected:(Unix.WEXITED 0) status;
                      require
                        (contains
                           (Exec.read_file "build.log")
                           "Build workspace")
                        "the waiting build did not run")))));
  it "should return the native test verdict by default without creating a run"
    (fun () ->
      Exec.with_directory (fun root ->
          mock_tool root "opam";
          Exec.in_directory root (fun () ->
              Exec.write_file "dune-workspace" "";
              let test code flags =
                let environment =
                  [|
                    "PATH=" ^ root;
                    "AGX_X_MOCK=1";
                    "AGX_MOCK_EXIT=" ^ string_of_int code;
                  |]
                in
                Exec.run ~timeout:5. ~environment
                  (executable :: "--system" :: "test" :: flags)
              in
              List.iter
                (fun flags ->
                  let failed = test 37 flags in
                  assert_eq ~expected:(Exec.Exited 37) failed.status;
                  require
                    (contains failed.stdout "native")
                    "missing native test run";
                  assert_eq ~expected:(Exec.Exited 0) (test 0 flags).status)
                [ []; [ "--foreground" ]; [ "--full" ]; [ "--no-cache" ] ];
              assert_eq ~expected:(Exec.Exited 2)
                (test 0 [ "--background"; "--foreground" ]).status;
              assert_eq ~expected:false (Sys.file_exists ".tools/test_runs"))));
  it "should keep progress for redirected tests unless compact mode is selected"
    (fun () ->
      Exec.with_directory (fun directory ->
          mock_tool directory "opam";
          let environment = [| "PATH=" ^ directory; "AGX_X_MOCK=1" |] in
          List.iter
            (fun (arguments, mode) ->
              let result = invoke ~environment (arguments @ [ "test" ]) in
              assert_eq ~expected:(Exec.Exited 0) result.status;
              require
                (contains result.stdout ("output=" ^ mode))
                "the verifier got the wrong output mode")
            [ ([], "rich"); ([ "--output"; "compact" ], "compact") ]));
  it
    "should return a run ID before the worktree is available and keep its \
     final result" (fun () ->
      if Sys.unix then
        Exec.with_directory (fun root ->
            let tools = Filename.concat root "tools" in
            Unix.mkdir tools 0o700;
            mock_tool tools "opam";
            let test ?(code = 0) arguments =
              let environment =
                [|
                  "PATH=" ^ tools;
                  "AGX_X_MOCK=1";
                  "AGX_MOCK_EXIT=" ^ string_of_int code;
                |]
              in
              Exec.run ~timeout:5. ~environment
                (executable :: "--system" :: "test" :: arguments)
            in
            Exec.in_directory root (fun () ->
                Exec.write_file "dune-workspace" "";
                Unix.mkdir ".tools" 0o700;
                assert_eq ~expected:(Exec.Exited 1) (test [ "--status" ]).status;
                let lock =
                  Unix.openfile ".tools/x.lock"
                    [ Unix.O_CREAT; Unix.O_RDWR; Unix.O_CLOEXEC ]
                    0o600
                in
                let id =
                  Fun.protect
                    ~finally:(fun () -> Unix.close lock)
                    (fun () ->
                      Unix.lockf lock Unix.F_LOCK 0;
                      let start = test [ "--background" ] in
                      require (start.status = Exec.Exited 0) start.stderr;
                      let id = Exec.read_file ".tools/test_runs/latest" in
                      require
                        (contains start.stdout ("./x test --wait " ^ id))
                        "missing run-specific wait command";
                      require
                        (contains start.stdout
                           (".tools/test_runs/" ^ id ^ "/progress.log"))
                        "missing progress log";
                      assert_eq ~expected:false (contains start.stdout "passed");
                      let active = test [ "--status"; id ] in
                      require
                        (active.status = Exec.Exited 3)
                        (active.stdout ^ active.stderr);
                      let duplicate = test [ "--background" ] in
                      require
                        (contains duplicate.stdout "already running")
                        duplicate.stderr;
                      equal_string ~expected:id
                        (Exec.read_file ".tools/test_runs/latest");
                      id)
                in
                let complete = test [ "--wait" ] in
                require
                  (complete.status = Exec.Exited 0)
                  (complete.stdout ^ complete.stderr);
                require
                  (contains complete.stdout "output=rich")
                  "the worker lost progress";
                require
                  (contains complete.stdout "native")
                  "the native suite did not run";
                assert_eq ~expected:(Exec.Exited 0)
                  (test ~code:37 [ "--background" ]).status;
                let failure = test [ "--wait" ] in
                require
                  (failure.status = Exec.Exited 37)
                  (failure.stdout ^ failure.stderr);
                assert_eq ~expected:(Exec.Exited 37)
                  (test [ "--status" ]).status;
                assert_eq ~expected:(Exec.Exited 0)
                  (test [ "--wait"; id ]).status;
                assert_eq ~expected:(Exec.Exited 1)
                  (test [ "--status"; "../" ^ id ]).status;
                let result = ".tools/test_runs/" ^ id ^ "/exit" in
                List.iter
                  (fun invalid ->
                    Exec.write_file result invalid;
                    assert_eq ~expected:(Exec.Exited 1)
                      (test [ "--status"; id ]).status)
                  [ ""; "0x0"; "0\n1"; "-1"; "256" ];
                Sys.remove result;
                let interrupted = test [ "--wait"; id ] in
                require
                  (interrupted.status = Exec.Exited 1
                  && contains interrupted.stderr "interrupted")
                  "an abandoned run was not reported")));
  it "should plan clean as a single Dune clean invocation" (fun () ->
      let result = invoke [ "--plan"; "clean" ] in
      assert_eq ~expected:(Exec.Exited 0) result.status;
      equal_string ~expected:{|"opam" "exec" "--switch=." "--" "dune" "clean"
|}
        result.stdout);
  it "should ensure that forwarded arguments are literal" (fun () ->
      let marker = "not shell: $(exit 97)" in
      let result = invoke [ "--plan"; "bench"; marker ] in
      assert_eq ~expected:(Exec.Exited 0) result.status;
      require
        (contains result.stdout (Printf.sprintf "%S" marker))
        "argument spelling was lost");
  it "should build the release server for the LSP I/O benchmark" (fun () ->
      let result =
        invoke [ "--plan"; "bench-lsp"; "stdio_4k"; "--runs"; "3" ]
      in
      require (result.status = Exec.Exited 0) result.stderr;
      require
        (contains result.stdout
           {|"--profile" "release" "agda-oxide/bin/ag2o.exe" ".x/bench/bench.exe"|})
        "the release server and benchmark are not built together";
      require
        (contains result.stdout
           {|"bench-lsp" "_build/default/agda-oxide/bin/ag2o.exe" "stdio_4k" "--runs" "3"|})
        "the benchmark did not receive the server and arguments");
  it "should build the release server for the LSP session benchmark" (fun () ->
      let result =
        invoke [ "--plan"; "bench-lsp-session"; "Main.agda"; "--summary" ]
      in
      require (result.status = Exec.Exited 0) result.stderr;
      require
        (contains result.stdout
           {|"bench-lsp-session" "_build/default/agda-oxide/bin/ag2o.exe" "Main.agda" "--summary"|})
        "the session benchmark did not receive the server and arguments");
  it "should measure the primary CLI when collecting benchmark results"
    (fun () ->
      let result = invoke [ "--plan"; "benchmark"; "output" ] in
      assert_eq ~expected:(Exec.Exited 0) result.status;
      require
        (contains result.stdout
           {|".x/bench/collect.mjs" "_build/default/agda-oxide/bin/ag2o.exe"|})
        "the collector did not receive the primary CLI");
  it "should ensure that mutation plans build and forward" (fun () ->
      let result = invoke [ "--plan"; "mutate"; "lib/size_change" ] in
      assert_eq ~expected:(Exec.Exited 0) result.status;
      require
        (contains result.stdout ".x/mutate/mutate_run.exe")
        "the mutator is not built";
      require
        (contains result.stdout "\"lib/size_change\"")
        "the directory was not forwarded");
  it "should ensure that oracle plans forward the feature filter" (fun () ->
      let result =
        invoke [ "--plan"; "oracle"; "--features"; "ch08"; "--jobs"; "2" ]
      in
      assert_eq ~expected:(Exec.Exited 0) result.status;
      require
        (contains result.stdout
           "\"oracle\" \"--features\" \"ch08\" \"--jobs\" \"2\"")
        "the oracle lost its feature flags";
      let matrix = invoke [ "--plan"; "feature-matrix" ] in
      require
        (contains matrix.stdout "\"feature-matrix\"")
        "the feature matrix is not regenerated by the verifier");
  it "should ensure that coverage plans build and forward" (fun () ->
      let result = invoke [ "--plan"; "cover"; "--missed"; "lib/json" ] in
      assert_eq ~expected:(Exec.Exited 0) result.status;
      require
        (contains result.stdout ".x/cover/cover_run.exe")
        "the coverage runner is not built";
      require
        (contains result.stdout "\"--missed\" \"lib/json\"")
        "the arguments were not forwarded";
      assert_eq ~expected:(Exec.Exited 0) (invoke [ "--plan"; "cover" ]).status);
  it "should ensure that replay plans build the generators and forward"
    (fun () ->
      let result =
        invoke [ "--plan"; "replay"; "--seed"; "7"; "--count"; "10" ]
      in
      assert_eq ~expected:(Exec.Exited 0) result.status;
      require
        (contains result.stdout
           "\".x/replay/replay_run.exe\" \"@agda-oxide/semantics/elab/all\"")
        "the replay runner and the generators are not built";
      require
        (contains result.stdout
           "\"_build/default/.x/replay/replay_run.exe\" \"--seed\" \"7\" \
            \"--count\" \"10\"")
        "the arguments were not forwarded");
  it "should ensure that docs plans build the site task and the checker"
    (fun () ->
      let result = invoke [ "--plan"; "docs" ] in
      assert_eq ~expected:(Exec.Exited 0) result.status;
      require
        (contains result.stdout
           "\"agda-oxide/bin/ag2o.exe\" \".x/docs/docs_run.exe\"")
        "the site task and the checker are not built";
      require
        (contains result.stdout
           "\"_build/default/.x/docs/docs_run.exe\" \
            \"_build/default/agda-oxide/bin/ag2o.exe\" \"lib/agda\"")
        "the site task does not run with the checker");
  it "should collect snapshots through native tests and forward review paths"
    (fun () ->
      let all = invoke [ "--plan"; "snap"; "test" ] in
      assert_eq ~expected:(Exec.Exited 0) all.status;
      require
        (contains all.stdout
           "\"_build/default/.x/verify/verify.exe\" \"native\" \"--full\"")
        "snapshot collection bypassed the native test workflow";
      let targeted = invoke [ "--plan"; "snap"; "test"; "@lib/diag/runtest" ] in
      assert_eq ~expected:(Exec.Exited 0) targeted.status;
      require
        (contains targeted.stdout "\"build\" \"--force\" \"@lib/diag/runtest\"")
        "the test alias did not rerun";
      let marker = "lib/diag/literal $(exit 97).snap" in
      let review = invoke [ "--plan"; "snap"; "review"; marker ] in
      assert_eq ~expected:(Exec.Exited 0) review.status;
      require
        (contains review.stdout
           (Printf.sprintf
              "\"_build/default/.x/snap/snap_run.exe\" \"review\" %S" marker))
        "the review path changed before reaching the driver";
      assert_eq ~expected:(Exec.Exited 2)
        (invoke [ "--plan"; "snap"; "test"; "--root" ]).status);
  it "should give the proposal store only to snapshot collection and review"
    (fun () ->
      Exec.with_directory (fun directory ->
          mock_tool directory "opam";
          let root = Filename.dirname (Sys.getcwd ()) in
          let environment store =
            Array.append
              [| "PATH=" ^ directory; "AGX_X_MOCK=1" |]
              (match store with
              | Some store -> [| "AGX_SNAP_DIR=" ^ store |]
              | None -> [||])
          in
          let receives ?store arguments expected =
            let result =
              invoke ~environment:(environment store) ("--system" :: arguments)
            in
            require (result.status = Exec.Exited 0) result.stderr;
            require
              (contains result.stdout ("snapshot=" ^ expected ^ "\n"))
              (String.concat " " arguments ^ " did not receive " ^ expected)
          in
          receives ~store:"stale" [ "test"; "--foreground" ] "missing";
          receives [ "snap"; "test" ] (Filename.concat root ".tools/snap");
          receives ~store:"custom" [ "snap"; "test" ]
            (Filename.concat root "custom");
          receives ~store:"/elsewhere/snap" [ "snap"; "list" ] "/elsewhere/snap";
          receives [ "snap"; "review" ] (Filename.concat root ".tools/snap")));
  it "should build the exact executable passed to the corpus runner" (fun () ->
      let result =
        invoke [ "--plan"; "corpus"; "--fixture"; "agda"; "--jobs"; "3" ]
      in
      assert_eq ~expected:(Exec.Exited 0) result.status;
      require
        (contains result.stdout
           "\"--profile\" \"dev\" \"agda-oxide/bin/ag2o.exe\" \
            \".x/bench/bench.exe\"")
        "the corpus plan did not build ag2o and the runner together";
      require
        (contains result.stdout
           "\"corpus\" \"_build/default/agda-oxide/bin/ag2o.exe\" \
            \"--fixture\" \"agda\" \"--jobs\" \"3\"")
        "the corpus runner lost its executable or flags");
  it "should ensure that invalid tasks fail" (fun () ->
      List.iter
        (fun arguments ->
          assert_eq ~expected:(Exec.Exited 2) (invoke arguments).status)
        [
          [ "missing" ];
          [ "check"; "unexpected" ];
          [ "benchmark"; "a"; "b" ];
          [ "mutate" ];
          [ "--color"; "rainbow"; "test" ];
          [ "--output"; "verbose"; "test" ];
        ]);
  it "should enter the development shell once and keep global options"
    (fun () ->
      Exec.with_directory (fun root ->
          let tools = Filename.concat root "path" in
          Unix.mkdir tools 0o700;
          List.iter (mock_tool tools) [ "nix"; "opam"; "agda" ];
          List.iter
            (fun name ->
              Out_channel.with_open_bin (Filename.concat root name) (fun _ ->
                  ()))
            [ "dune-workspace"; "flake.nix"; "flake.lock" ];
          let environment =
            [| "PATH=" ^ tools; "AGX_X_MOCK=1"; "TMPDIR=/outer" |]
          in
          Exec.in_directory root (fun () ->
              List.iter
                (fun _ ->
                  let result =
                    Exec.run ~environment
                      [ executable; "--output"; "compact"; "toolchain" ]
                  in
                  require
                    (result.status = Exec.Exited 0)
                    (result.stdout ^ result.stderr);
                  require
                    (contains result.stdout "shell=entered")
                    "the task did not run in the development shell";
                  require
                    (contains result.stdout "output=compact")
                    "entering the shell dropped a global option")
                [ (); () ];
              (* The development shell is evaluated once. *)
              equal_string ~expected:"develop\n"
                (In_channel.with_open_bin "nix_entries.log" In_channel.input_all))));
  it "should ensure that system mode runs without Nix" (fun () ->
      Exec.with_directory (fun directory ->
          List.iter (mock_tool directory) [ "opam"; "agda" ];
          let environment = [| "PATH=" ^ directory; "AGX_X_MOCK=1" |] in
          List.iter
            (fun arguments ->
              let result = invoke ~environment arguments in
              require
                (result.status = Exec.Exited 0)
                (result.stdout ^ result.stderr);
              require
                (contains result.stdout "--columns=name,version")
                "system toolchain invocation disappeared";
              require
                (contains result.stdout "output=compact")
                "the child did not receive the selected output mode";
              require
                (contains result.stdout "color=never")
                "the child did not receive the selected color mode";
              require
                (contains result.stdout
                   ("cargo-cache="
                   ^ Filename.concat
                       (Filename.dirname (Sys.getcwd ()))
                       ".tools/cranelift"))
                "the child did not receive the persistent Cargo cache")
            [
              [ "--output"; "compact"; "--color"; "never"; "toolchain" ];
              [
                "--system";
                "--output";
                "compact";
                "--color";
                "never";
                "toolchain";
              ];
            ];
          List.iter
            (fun arguments ->
              assert_eq ~expected:(Exec.Exited 0) (invoke arguments).status)
            [
              [ "--system"; "--plan"; "build" ];
              [ "--plan"; "--system"; "build" ];
            ]))
