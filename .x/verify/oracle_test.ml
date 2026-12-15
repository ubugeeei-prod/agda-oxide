let require, contains = Test.(require, contains)
let self, environment = Verification_inputs_test.(self, environment)

let with_upstream_oracle checker ~suite ~inventory row action =
  Exec.with_directory (fun directory ->
      let agda = Filename.concat directory "agda" in
      Unix.symlink self agda;
      Exec.in_directory directory (fun () ->
          let root = ".x/fixtures" in
          let source = "test/" ^ suite ^ "/Subject.agda" in
          let checkout = root ^ "/git/agda" in
          List.iter
            (fun path -> Unix.mkdir path 0o700)
            [
              ".x";
              root;
              root ^ "/git";
              checkout;
              checkout ^ "/test";
              Filename.dirname (checkout ^ "/" ^ source);
            ];
          let write path body =
            Out_channel.with_open_bin path (fun channel ->
                output_string channel body)
          in
          write (checkout ^ "/" ^ source) "module Subject where\n";
          write (root ^ "/manifest.json")
            (Printf.sprintf
               {|{"schema":1,"fixtures":[{"name":"agda","path":".x/fixtures/git/agda","release":"v2.8.0","revision":"aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa","oracle_version":"2.8.0","notices":{"LICENSE":"digest"},"entrypoints":[%S],"include":[],"flags":[],"coverage_roots":["test"]}]}|}
               source);
          write (root ^ "/upstream_" ^ inventory ^ ".tsv") row;
          action (fun mode code ->
              Verification_inputs_test.run_with_exit checker
                ~environment:(environment directory mode)
                code
                [ "oracle"; "--upstream-" ^ inventory; "--agda"; agda ])))

let register checker it =
  let run_with_exit = Verification_inputs_test.run_with_exit checker in
  let with_upstream_oracle = with_upstream_oracle checker in
  it "should declare each upstream case dependency as a Dune input" (fun () ->
      Exec.with_directory (fun directory ->
          Exec.in_directory directory (fun () ->
              Unix.mkdir ".x" 0o700;
              Unix.mkdir ".x/fixtures" 0o700;
              let write dependencies =
                Out_channel.with_open_bin ".x/fixtures/upstream_rejected.tsv"
                  (fun channel ->
                    Printf.fprintf channel
                      "Subject.agda\tUnequalTerms\ttyping: mismatch\t%s\n"
                      dependencies)
              in
              let generate code =
                run_with_exit code [ "upstream-rejected-rules" ]
              in
              write "Common/Base.agda,Fail/Imports/Helper.agda";
              let result = generate 0 in
              require
                (contains result.stdout
                   "(deps (sandbox always) ../git/agda/test/Common/Base.agda \
                    ../git/agda/test/Fail/Imports/Helper.agda)"
                && contains result.stdout
                     "%{dep:../git/agda/test/Fail/Subject.agda}"
                && contains result.stdout {|reject "typing: mismatch"|})
                result.stdout;
              Out_channel.with_open_bin ".x/fixtures/upstream_accepted.tsv"
                (fun channel ->
                  output_string channel
                    "Subject.agda\tCommon/Base.agda,Succeed/Helper.agda\tEmptyField,EmptyGeneralize@2:1\n");
              List.iter
                (fun path -> Unix.mkdir (".x/fixtures/" ^ path) 0o700)
                [ "git"; "git/agda"; "git/agda/test"; "git/agda/test/Succeed" ];
              Out_channel.with_open_bin
                ".x/fixtures/git/agda/test/Succeed/Subject.flags"
                (fun channel -> output_string channel "--safe\n");
              let result = run_with_exit 0 [ "upstream-accepted-rules" ] in
              require
                (contains result.stdout
                   "(deps (sandbox always) ../git/agda/test/Common/Base.agda \
                    ../git/agda/test/Succeed/Helper.agda)"
                && contains result.stdout
                     "%{dep:../git/agda/test/Succeed/Subject.agda}"
                && contains result.stdout
                     "%{dep:../git/agda/test/Succeed/Subject.flags}"
                && contains result.stdout
                     {|accept "EmptyField" "EmptyGeneralize@2:1"|})
                result.stdout;
              List.iter
                (fun (dependencies, expected) ->
                  write dependencies;
                  let result = generate 1 in
                  require (contains result.stderr expected) result.stderr)
                [
                  ("../Other.agda", "expected relative Agda paths");
                  ( "Common/Base.agda\tExtra.agda",
                    "expected at most one dependency column" );
                  ("Fail/Subject.agda", "duplicate source or dependency");
                  ( "Common/Base.agda,Common/Base.agda",
                    "duplicate source or dependency" );
                ])));
  it "should identify the inventory line of a repeated source" (fun () ->
      with_upstream_oracle ~suite:"Succeed" ~inventory:"accepted"
        "# An inventory\nSubject.agda\n\nSubject.agda\tCommon/Base.agda\n"
        (fun verify ->
          let result = verify "imports" 1 in
          require
            (contains result.stderr
               "upstream_accepted.tsv:4: duplicate case Subject.agda")
            result.stderr));
  it "should copy only declared oracle inputs at their relative paths"
    (fun () ->
      with_upstream_oracle ~suite:"Succeed" ~inventory:"accepted"
        "Subject.agda\tCommon/Base.agda\n" (fun verify ->
          let common = ".x/fixtures/git/agda/test/Common" in
          Unix.mkdir common 0o700;
          Out_channel.with_open_bin (common ^ "/Base.agda") (fun channel ->
              output_string channel "module Base where\r\n");
          Out_channel.with_open_bin (common ^ "/Other.agda") (fun _ -> ());
          ignore (verify "imports" 0)));
  it "should require a grouped error to end in the selected source" (fun () ->
      with_upstream_oracle ~suite:"Fail" ~inventory:"rejected"
        "Subject.agda\tUnsolvedConstraints,UnsolvedMetaVariables\t@14:7: \
         typing: unsolved metavariable\n" (fun verify ->
          ignore (verify "grouped" 0);
          List.iter
            (fun mode ->
              let result = verify mode 1 in
              require
                (contains result.stderr
                   "error: [UnsolvedConstraints] followed by error: \
                    [UnsolvedMetaVariables] in the selected source")
                result.stderr)
            [ "wrong_summary"; "wrong_subject"; "missing_subject" ]));
  it "should match a rejection consisting only of unlocated errors" (fun () ->
      with_upstream_oracle ~suite:"Fail" ~inventory:"rejected"
        "Subject.agda\tUnsolvedConstraints@unlocated\ttyping: Cannot solve \
         size constraints\n" (fun verify ->
          ignore (verify "missing_subject" 0);
          let result = verify "grouped" 1 in
          require
            (contains result.stderr
               "expected Agda exit 42 with error: [UnsolvedConstraints]")
            result.stderr));
  it "should reject a malformed warning among valid expectations" (fun () ->
      List.iter
        (fun invalid ->
          let row =
            Printf.sprintf "Subject.agda\t\tEmptyField,%s,EmptyGeneralize@2:1\n"
              invalid
          in
          with_upstream_oracle ~suite:"Succeed" ~inventory:"accepted" row
            (fun verify ->
              let result = verify "warnings" 1 in
              require
                (contains result.stderr
                   "upstream_accepted.tsv:1: expected optional dependencies")
                result.stderr))
        [ ""; "A.B"; "EmptyField@0:1"; "EmptyField@1:0"; "EmptyField@2" ]);
  it "should require each selected warning in the accepted source" (fun () ->
      with_upstream_oracle ~suite:"Succeed" ~inventory:"accepted"
        "Subject.agda\t\tEmptyField,EmptyGeneralize@2:1\n" (fun verify ->
          ignore (verify "warnings" 0);
          List.iter
            (fun mode ->
              let result = verify mode 1 in
              require
                (contains result.stderr
                   "expected Agda warning EmptyGeneralize@2:1 in the selected \
                    source")
                result.stderr)
            [
              "missing_warning";
              "import_warning";
              "wrong_warning";
              "wrong_position";
            ]))
