let describe, assert_eq = Test.(describe, assert_eq)

let () =
  describe "warnings" @@ fun it ->
  let mode flags =
    List.fold_left
      (fun mode flag ->
        match Warnings.update flag mode with
        | Ok mode -> mode
        | Error message -> failwith message)
      Warnings.default flags
  in
  let enabled flags warning = Warnings.enabled (mode flags) warning in

  Warnings_names_test.register it;

  it "should enable Agda's usual warnings by default" (fun () ->
      assert_eq ~expected:true (enabled [] UselessPragma);
      assert_eq ~expected:true (enabled [] UnreachableClauses);
      assert_eq ~expected:false (enabled [] CoverageNoExactSplit);
      assert_eq ~expected:false (enabled [] InlineNoExactSplit);
      assert_eq ~expected:false (enabled [] ShadowingInTelescope);
      assert_eq ~expected:false (enabled [] UnknownFixityInMixfixDecl);
      assert_eq ~expected:false (Warnings.as_errors Warnings.default));

  it "should make only enabled warnings fatal under error" (fun () ->
      let errors = mode [ "error" ] in
      assert_eq ~expected:true (Warnings.fatal errors UselessPragma);
      assert_eq ~expected:false (Warnings.fatal errors CoverageNoExactSplit);
      assert_eq ~expected:false
        (Warnings.fatal (mode [ "error"; "noUselessPragma" ]) UselessPragma);
      assert_eq ~expected:false
        (Warnings.fatal (mode [ "error"; "noerror" ]) UselessPragma));

  it "should select the named warning sets" (fun () ->
      assert_eq ~expected:true (enabled [ "all" ] ShadowingInTelescope);
      assert_eq ~expected:false (enabled [ "all"; "warn" ] ShadowingInTelescope);
      assert_eq ~expected:false (enabled [ "ignore" ] UselessPragma);
      assert_eq ~expected:true (enabled [ "ignore" ] TerminationIssue);
      assert_eq ~expected:true
        (enabled [ "ignore"; "CoverageNoExactSplit" ] CoverageNoExactSplit));

  it "should refuse unknown flags and turning off errors as Agda does"
    (fun () ->
      assert_eq
        ~expected:(Error "Unknown warning flag: Foo. See --help=warning.")
        (Result.map ignore (Warnings.update "noFoo" Warnings.default));
      assert_eq
        ~expected:(Error "Unknown warning flag: foo. See --help=warning.")
        (Result.map ignore (Warnings.update "foo" Warnings.default));
      assert_eq
        ~expected:
          (Error
             "You may only turn off benign warnings. The warning \
              TerminationIssue is a non-fatal error and thus cannot be \
              ignored. See --help=warning.")
        (Result.map ignore
           (Warnings.update "noTerminationIssue" Warnings.default)));

  it "should follow the options that govern warnings" (fun () ->
      let split = Warnings.conform Warnings.exact_split true Warnings.default in
      assert_eq ~expected:true (Warnings.enabled split CoverageNoExactSplit);
      let unsplit = Warnings.conform Warnings.exact_split false split in
      assert_eq ~expected:false (Warnings.enabled unsplit CoverageNoExactSplit);
      assert_eq ~expected:true (Warnings.error CoverageIssue);
      assert_eq ~expected:false (Warnings.error UselessPragma))
