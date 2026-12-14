let describe, assert_eq = Test.(describe, assert_eq)

let () =
  describe "fixture run" @@ fun it ->
  it "should remove every occurrence of the fixture root" (fun () ->
      let without = Fixture_run.without_prefix ~prefix:"/sandbox/" in
      assert_eq ~expected:"a.agda:1:1: error\nb/c.agda:2:3: note\n"
        (without "/sandbox/a.agda:1:1: error\n/sandbox/b/c.agda:2:3: note\n");
      assert_eq ~expected:"/sandbox" (without "/sandbox");
      assert_eq ~expected:"text" (Fixture_run.without_prefix ~prefix:"" "text"));
  it "should name why a run did not finish" (fun () ->
      let result status = { Exec.status; stdout = ""; stderr = "" } in
      assert_eq ~expected:(Ok 3)
        (Fixture_run.exit_code (result (Exec.Exited 3)));
      assert_eq ~expected:(Error "timed out after 60 s")
        (Fixture_run.exit_code (result Exec.Timed_out));
      assert_eq ~expected:(Error "stopped by signal 9")
        (Fixture_run.exit_code (result (Exec.Signaled 9))));
  it "should pass the arguments after the resolved executable" (fun () ->
      let result =
        Fixture_run.run ~ag2o:"/bin/echo" Fixture_run.plain_diagnostics
      in
      assert_eq ~expected:(Ok 0) (Fixture_run.exit_code result);
      assert_eq ~expected:"--diagnostics compact --color never\n" result.stdout)
