let describe, assert_eq, require = Test.(describe, assert_eq, require)

let () =
  describe "logged command" @@ fun it ->
  let workspace action =
    Exec.with_directory (fun root -> Exec.in_directory root action)
  in
  let failure run =
    match run () with
    | _ -> Test.fail "expected a failed command"
    | exception Logged_command.Failed message -> message
  in
  let pid_directory () =
    Printf.sprintf ".tools/check_logs/%d" (Unix.getpid ())
  in
  it "should keep a reused PID's earlier logs separate from the current run"
    (fun () ->
      workspace (fun () ->
          let previous = pid_directory () in
          Logged_command.make_directory previous;
          let prior name = Filename.concat previous name in
          Exec.write_file (prior "command_0001.log") "old";
          Exec.write_file (prior "command_0002.stderr.log") "previous error";
          Exec.write_file (prior "command_0087.log") "stale";
          let directory = Logged_command.log_directory () in
          ignore (Logged_command.run [ "/bin/echo"; "new" ]);
          let message =
            failure (fun () ->
                Logged_command.run_stdout
                  [ "/bin/sh"; "-c"; "echo err >&2; exit 1" ])
          in
          assert_eq ~expected:"old" (Exec.read_file (prior "command_0001.log"));
          assert_eq ~expected:"previous error"
            (Exec.read_file (prior "command_0002.stderr.log"));
          assert_eq ~expected:"stale"
            (Exec.read_file (prior "command_0087.log"));
          assert_eq ~expected:directory (Logged_command.log_directory ());
          assert_eq ~expected:".tools/check_logs" (Filename.dirname directory);
          assert_eq ~expected:"err\n"
            (Exec.read_file
               (Filename.concat directory "command_0002.stderr.log"));
          assert_eq
            ~expected:
              [
                "command_0001.log";
                "command_0002.stderr.log";
                "command_0002.stdout.log";
              ]
            (Sys.readdir directory |> Array.to_list |> List.sort String.compare);
          require
            (Test.contains message (directory ^ "/command_0002.*.log"))
            message));
  it "should return the output and keep each command in its own log" (fun () ->
      workspace (fun () ->
          assert_eq ~expected:"one\n"
            (Logged_command.run [ "/bin/echo"; "one" ]);
          assert_eq ~expected:"two\n"
            (Logged_command.run [ "/bin/echo"; "two" ]);
          let directory = Logged_command.log_directory () in
          assert_eq ~expected:(pid_directory ()) directory;
          assert_eq ~expected:[ "one\n"; "two\n" ]
            (Sys.readdir directory |> Array.to_list |> List.sort String.compare
            |> List.map (fun name ->
                   Exec.read_file (Filename.concat directory name)))));
  it "should fail with the command, the expected status, and the log" (fun () ->
      workspace (fun () ->
          let message =
            failure (fun () -> Logged_command.run [ "/bin/sh"; "-c"; "exit 3" ])
          in
          require
            (String.starts_with
               ~prefix:"/bin/sh -c exit 3 failed; expected exit 0; full log: "
               message)
            message;
          assert_eq ~expected:""
            (Logged_command.run ~expected:3 [ "/bin/sh"; "-c"; "exit 3" ])));
  it "should return only standard output and keep both streams" (fun () ->
      workspace (fun () ->
          let command = [ "/bin/sh"; "-c"; "echo out; echo progress >&2" ] in
          assert_eq ~expected:"out\n" (Logged_command.run_stdout command);
          let directory = Logged_command.log_directory () in
          let logs =
            Sys.readdir directory |> Array.to_list |> List.sort String.compare
          in
          (match logs with
          | [ stderr; stdout ] ->
              require
                (String.ends_with ~suffix:".stderr.log" stderr
                && String.ends_with ~suffix:".stdout.log" stdout)
                (String.concat " " logs);
              assert_eq ~expected:"progress\n"
                (Exec.read_file (Filename.concat directory stderr))
          | _ -> Test.fail (String.concat " " logs));
          require
            (Test.contains
               (failure (fun () ->
                    Logged_command.run_stdout [ "/bin/sh"; "-c"; "exit 1" ]))
               "failed; full logs: ")
            "a failed capture names its logs"))
