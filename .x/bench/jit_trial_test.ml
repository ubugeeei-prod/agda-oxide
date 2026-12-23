module JitTrial = Jit_trial

let describe, equal_int, raises = Test.(describe, equal_int, raises)

let () =
  describe "jit_trial" @@ fun it ->
  let operation = JitTrial.operation (JitTrial.no_evidence ()) in
  it "should reproduce every reference for both Boolean arguments" (fun () ->
      List.iter
        (fun workload ->
          let run = operation workload in
          for iteration = 0 to 3 do
            run iteration
          done)
        [
          "multiply";
          "selector";
          "chain";
          "prepare";
          "reuse";
          "interpret";
          "lookup";
          "known";
          "nat-literal";
          "nat-split";
          "nat-offsets";
          "nat-distinct";
          "nat-branches";
          "nat-frame";
          "scalar-batch";
          "vector-prepare";
          "vector-reuse";
          "vector-tail";
          "vector-head";
          "head-reference";
          "head-cached";
        ]);
  it "should publish the core that counts projection hits" (fun () ->
      let evidence = JitTrial.no_evidence () in
      let run = JitTrial.operation evidence "field-projection" in
      let core = Option.get !(evidence.projections) in
      let before = Term.projection_hits core in
      run 0;
      run 1;
      equal_int ~expected:2 (Term.projection_hits core - before));
  it "should refuse an unknown trial before preparing it" (fun () ->
      raises ~expected:"unknown JIT trial"
        ~matches:(function
          | Arg.Bad message -> message = "unknown JIT trial" | _ -> false)
        (fun () -> ignore (operation "missing" : int -> unit)))
