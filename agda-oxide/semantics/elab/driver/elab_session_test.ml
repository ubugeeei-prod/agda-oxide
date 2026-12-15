let register it =
  it "should charge a forked session's exact cost on every restoration"
    (fun () ->
      let max_steps = 10_000 in
      let original = Elab.session ~max_steps () in
      Term.tick (Elab.core original);
      let checkpoint =
        match Elab.Import_snapshot.capture_forked original ~max_steps with
        | Some checkpoint -> checkpoint
        | None -> Test.fail "fresh session did not produce a checkpoint"
      in
      let used = max_steps - Term.remaining_steps (Elab.core original) in
      Test.require (used > 0) "expected a charged step";
      let restore max_steps =
        Elab.Import_snapshot.restore_serial checkpoint ~max_steps
      in
      Test.require
        (Option.is_none (restore (used - 1)))
        "restored an over-budget checkpoint";
      let remaining budget =
        match restore budget with
        | Some session -> Term.remaining_steps (Elab.core session)
        | None -> Test.fail "checkpoint fits the requested budget"
      in
      Test.equal_int ~expected:0 (remaining used);
      Test.equal_int ~expected:1 (remaining (used + 1));
      Test.equal_int ~expected:0 (remaining used))
