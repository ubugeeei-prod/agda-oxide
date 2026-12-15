module Entry = Lower_entry
module ObjectRunner = Object_runner_test

let describe, assert_eq = Test.(describe, assert_eq)

let () =
  describe "lower_entry" @@ fun it ->
  it "should emit and dump the entry built in its first block" (fun () ->
      let native, block = Entry.create () in
      Cranelift.return block (Cranelift.iconst block 42);
      assert_eq ~expected:42L
        (ObjectRunner.run (Result.get_ok (Entry.object_code native)));
      assert_eq ~expected:true (Result.is_ok (Entry.dump native)));
  it "should report a Cranelift failure as its message" (fun () ->
      let native, _ = Entry.create () in
      assert_eq ~expected:true (Result.is_error (Entry.object_code native)))
