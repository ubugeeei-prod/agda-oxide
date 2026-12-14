let describe, assert_eq, require = Test.(describe, assert_eq, require)

let () =
  describe "native build" @@ fun it ->
  let workspace action =
    Exec.with_directory (fun root -> Exec.in_directory root action)
  in
  (* A compact, non-interactive report collected in a buffer. *)
  let progress () =
    let output = Buffer.create 256 in
    ( Progress.create ~mode:Progress.Compact ~interactive:false ~color:false
        ~write:(fun text -> Buffer.add_string output text)
        (),
      output )
  in
  let failure run =
    match run () with
    | () -> Test.fail "expected a failed build"
    | exception Logged_command.Failed message -> message
  in
  it "should force a rerun unless the verification is incremental" (fun () ->
      let build mode = Native_build.native_build ~mode ~format:false in
      assert_eq
        ~expected:[ "dune"; "build"; "--no-buffer"; "@all"; "@runtest" ]
        (build Incremental);
      assert_eq
        ~expected:
          [ "dune"; "build"; "--no-buffer"; "--force"; "@all"; "@runtest" ]
        (build Full);
      assert_eq
        ~expected:
          [
            "dune";
            "build";
            "--no-buffer";
            "--force";
            "--cache=disabled";
            "@all";
            "@runtest";
            "@fmt";
            "@lint";
            "@@self";
          ]
        (Native_build.native_build ~mode:Uncached ~format:true));
  it "should replay a finished background build and keep its logs" (fun () ->
      workspace (fun () ->
          let progress, output = progress () in
          let background =
            Native_build.start_background ~mode:Incremental
              [ "/bin/sh"; "-c"; "echo built; echo warned >&2" ]
          in
          Native_build.follow_native progress background;
          assert_eq ~expected:(Some (Unix.WEXITED 0)) background.status;
          assert_eq ~expected:"built\n"
            (Exec.read_file (background.base ^ ".stdout.log"));
          assert_eq ~expected:"warned\n"
            (Exec.read_file (background.base ^ ".stderr.log"));
          require
            (Test.contains (Buffer.contents output)
               "Build and test native targets")
            (Buffer.contents output)));
  it "should report a failed background build with its logs" (fun () ->
      workspace (fun () ->
          let progress, _ = progress () in
          let background =
            Native_build.start_background ~mode:Incremental
              [ "/bin/sh"; "-c"; "echo broken >&2; exit 1" ]
          in
          let message =
            failure (fun () -> Native_build.follow_native progress background)
          in
          require (Test.contains message "full logs: ") message;
          require (Test.contains message "broken") message));
  it "should interrupt and reap a running build once" (fun () ->
      workspace (fun () ->
          let background =
            Native_build.start_background ~mode:Incremental
              [ "/bin/sh"; "-c"; "exec sleep 30" ]
          in
          Native_build.stop_background background;
          assert_eq ~expected:(Some (Unix.WEXITED 130)) background.status;
          Native_build.stop_background background;
          assert_eq ~expected:(Some (Unix.WEXITED 130)) background.status));
  it "should run a foreground build and fail with its logs" (fun () ->
      workspace (fun () ->
          let progress, _ = progress () in
          Native_build.run_native ~mode:Incremental progress
            [ "/bin/echo"; "ok" ];
          require
            (Test.contains
               (failure (fun () ->
                    Native_build.run_native ~mode:Incremental progress
                      [ "/bin/sh"; "-c"; "exit 2" ]))
               "failed; full logs: ")
            "a failed foreground build names its logs"))
