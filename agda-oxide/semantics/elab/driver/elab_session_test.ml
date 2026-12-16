let register it =
  it "should restore a checkpoint with a whole budget when its work fits"
    (fun () ->
      let max_steps = 10_000 in
      let original = Elab.session ~max_steps () in
      Term.tick (Elab.core original);
      let checkpoint =
        match Elab.Import_snapshot.capture_forked original with
        | Some checkpoint -> checkpoint
        | None -> Test.fail "fresh session did not produce a checkpoint"
      in
      let used = max_steps - Term.remaining_steps (Elab.core original) in
      Test.require (used > 0) "expected a charged step";
      Test.equal_int ~expected:used
        (Elab.Import_snapshot.serial_steps checkpoint);
      let restore max_steps =
        Elab.Import_snapshot.restore_serial checkpoint ~max_steps
      in
      Test.require
        (Option.is_none (restore (used - 1)))
        "restored a checkpoint whose recorded work exceeds the budget";
      let remaining budget =
        match restore budget with
        | Some session ->
            let core = Elab.core session in
            Test.equal_int ~expected:budget core.Term.max_steps;
            Term.remaining_steps core
        | None -> Test.fail "checkpoint fits the requested budget"
      in
      Test.equal_int ~expected:used (remaining used);
      Test.equal_int ~expected:(used + 1) (remaining (used + 1));
      Test.equal_int ~expected:used (remaining used))
