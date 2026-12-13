let describe, assert_eq, equal_string = Test.(describe, assert_eq, equal_string)

let () =
  describe "ag2o compatibility command" @@ fun it ->
  let primary, legacy =
    match Array.to_list Sys.argv with
    | [ _; primary; legacy ] -> (primary, legacy)
    | _ -> Test.fail "ag2o_test expects ag2o and agx executables"
  in
  let compare_commands ?input code arguments =
    let run command = Exec.run ?input (command :: arguments) in
    let expected = run primary and actual = run legacy in
    assert_eq ~expected:(Exec.Exited code) expected.status;
    assert_eq ~expected:expected.status actual.status;
    equal_string ~expected:expected.stdout actual.stdout;
    equal_string ~expected:expected.stderr actual.stderr
  in
  it "should report the same version and usage through both names" (fun () ->
      compare_commands 0 [ "--version" ];
      compare_commands 0 [ "--help" ];
      compare_commands 2 [ "unknown-command" ]);
  it "should forward standard input and return the checker status" (fun () ->
      compare_commands ~input:"module A where\n" 0 [ "check"; "-" ];
      compare_commands ~input:"module A where\nbad : Set\nbad = Set\n" 1
        [ "check"; "-" ])
