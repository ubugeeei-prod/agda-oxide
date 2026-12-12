let describe, equal_string, assert_eq, raises =
  Test.(describe, equal_string, assert_eq, raises)

let () =
  describe "corpus rows" @@ fun it ->
  it "should distinguish rejection from incomplete execution" (fun () ->
      let file = "A.agda" in
      let check status stdout stderr expected =
        let result = { Exec.status; stdout; stderr } in
        equal_string ~expected (Corpus.label (Corpus.classify file result))
      in
      check (Exited 0) "checked A.agda (0 definitions)\n" "" "accepted";
      check (Exited 0) "checked B.agda (0 definitions)\n" "" "process_failure";
      (* Warnings on standard error do not make an acceptance a failure. *)
      let warning = "A.agda:3:1: warning: [EmptyWhere] Empty `where' block\n" in
      check (Exited 0) "checked A.agda (0 definitions)\n" warning "accepted";
      check (Exited 0) "checked A.agda (0 definitions)\n" (warning ^ warning)
        "accepted";
      check (Exited 0) "checked A.agda (0 definitions)\n" "agx: crashed\n"
        "process_failure";
      check (Exited 0) "checked A.agda (0 definitions)\n"
        "B.agda:3:1: warning: [EmptyWhere] Empty `where' block\n"
        "process_failure";
      check (Exited 0) "checked A.agda (0 definitions)\n"
        "A.agda:3:1: typing: rejected\n" "process_failure";
      check (Exited 0) "checked A.agda (0 definitions)\n"
        "A.agda:x:1: warning: [EmptyWhere] Empty `where' block\n"
        "process_failure";
      check (Exited 0) "checked A.agda (0 definitions)\n"
        "A.agda:3:y: warning: [EmptyWhere] Empty `where' block\n"
        "process_failure";
      check (Exited 0) "checked A.agda (0 definitions)\n"
        "A.agda: warning: [EmptyWhere] Empty `where' block\n" "process_failure";
      check (Exited 0) "checked A.agda (0 definitions)\n" "A.agda:"
        "process_failure";
      check (Exited 1) "" "typing error" "rejected";
      check (Exited 2) "" "usage" "process_failure";
      check (Exited 3) "" "budget" "resource";
      check (Exited 4) "" "I/O error" "io";
      check (Exited 70) "" "internal error" "internal";
      check (Signaled Sys.sigkill) "" "" "process_failure";
      check Timed_out "" "" "timeout");
  it "should require a complete check summary even on a zero exit" (fun () ->
      let classify stdout =
        Corpus.classify "A.agda" { Exec.status = Exited 0; stdout; stderr = "" }
      in
      let summary = "checked A.agda (12 definitions)\n" in
      assert_eq ~expected:Corpus.Accepted (classify summary);
      List.iter
        (fun text -> assert_eq ~expected:Corpus.Process_failure (classify text))
        [
          "checked A.agda (";
          "checked A.agda ( definitions)\n";
          "checked A.agda (-1 definitions)\n";
          "checked A.agda (x definitions)\n";
          "checked A.agda (0x10 definitions)\n";
          "checked A.agda (12 definitions)";
          summary ^ summary;
          summary ^ "failed\n";
        ]);
  it
    "should preserve binary process output and distinguish a signal from an \
     exit" (fun () ->
      let row =
        Corpus.row "A.agda" Process_failure (Some (Signaled Sys.sigterm))
          "\000\255\128\171" "λ"
      in
      let field key = Json.member row key in
      assert_eq ~expected:(Some Json.null) (field "code");
      assert_eq ~expected:(Some (Json.int Sys.sigterm)) (field "signal");
      assert_eq ~expected:(Some Json.null) (field "stdout");
      assert_eq ~expected:(Some (Json.string "00ff80ab")) (field "stdout_hex");
      assert_eq ~expected:(Some (Json.string "λ")) (field "stderr");
      assert_eq ~expected:None (field "stderr_hex"));
  it
    "should count warned files once and separate incomplete checks from \
     rejections" (fun () ->
      let counts = Corpus.Counts.create () in
      let add file outcome status stderr =
        let row = Corpus.row file outcome status "" stderr in
        Corpus.Counts.add counts (outcome, row);
        row
      in
      let warning = "A.agda:1:2: warning: [EmptyWhere] Empty where block" in
      let warnings = warning ^ "\n" ^ warning ^ "\n" in
      let accepted = add "A.agda" Accepted (Some (Exited 0)) warnings in
      assert_eq
        ~expected:
          (Some (Json.array [ Json.string warning; Json.string warning ]))
        (Json.member accepted "warnings");
      ignore (add "B.agda" Accepted (Some (Exited 0)) "");
      ignore (add "C.agda" Rejected (Some (Exited 1)) "");
      ignore (add "D.agda" Resource (Some (Exited 3)) "");
      ignore (add "E.agda" Output_limit None "");
      ignore (add "F.agda" Timeout (Some Timed_out) "");
      assert_eq ~expected:1 counts.with_warnings;
      assert_eq ~expected:2 (Corpus.Counts.get counts Accepted);
      assert_eq ~expected:0 (Corpus.Counts.get counts Io);
      assert_eq ~expected:3 (Corpus.Counts.incomplete counts 6));
  it "should sum per-package outcomes independently" (fun () ->
      let fixture total accepted incomplete =
        { Corpus.summary = Json.null; total; accepted; incomplete }
      in
      assert_eq ~expected:(0, 0, 0) (Corpus.totals []);
      assert_eq ~expected:(11, 5, 3)
        (Corpus.totals [ fixture 6 2 3; fixture 5 3 0 ]));
  it "should restrict tracked sources to the declared roots and path budget"
    (fun () ->
      let manifest =
        Printf.sprintf
          {|{"schema":1,"fixtures":[{"name":"example","path":".x/fixtures/git/example","release":"test","revision":"%s","oracle_version":"2.8.0","notices":{"LICENSE":"none"},"entrypoints":[],"flags":[],"coverage_roots":["src"],"include":["src"]}]}|}
          (String.make 40 'a')
      in
      let fixture = List.hd (Result.get_ok (Manifest.parse manifest)) in
      let entry path = "100644 " ^ fixture.revision ^ " 0\t" ^ path ^ "\000" in
      let tracked path = Corpus.tracked_sources fixture (entry path) in
      let path extra =
        let length = 4096 - String.length (fixture.path ^ "/src/.agda") in
        "src/" ^ String.make (length + extra) 'a' ^ ".agda"
      in
      assert_eq
        ~expected:[ Filename.concat fixture.path (path 0) ]
        (tracked (path 0));
      assert_eq ~expected:[] (tracked "src/README.md");
      let refuse prefix file =
        raises ~expected:prefix
          ~matches:(function
            | Failure message -> String.starts_with ~prefix message | _ -> false)
          (fun () -> ignore (tracked file))
      in
      refuse "source path too long" (path 1);
      List.iter
        (refuse "invalid tracked source entry")
        [ "src2/A.agda"; "src/../A.agda"; "src/\127.agda"; "src/\255.agda" ]);
  it "should require a name and a complete revision for each checkout"
    (fun () ->
      let pins name revision =
        let entry =
          Json.object_
            [ ("name", Json.string name); ("revision", Json.string revision) ]
        in
        Corpus.Comparison.checkout_pins
          (Json.object_ [ ("input_checkouts", Json.array [ entry ]) ])
      in
      let revision = String.make 40 'a' in
      assert_eq ~expected:revision
        (Corpus.Comparison.Checkouts.find "example" (pins "example" revision));
      List.iter
        (fun (name, sha) ->
          raises ~expected:"invalid checkout pin"
            ~matches:(function
              | Corpus.Comparison.Invalid message ->
                  message = "invalid checkout pin for " ^ name
              | _ -> false)
            (fun () -> ignore (pins name sha)))
        [ ("", revision); ("example", String.make 39 'a') ]);
  it "should reject invalid fixture names before opening snapshot files"
    (fun () ->
      List.iter
        (fun fixture ->
          raises ~expected:"expected a fixture name"
            ~matches:(function
              | Arg.Bad "expected a fixture name" -> true | _ -> false)
            (fun () ->
              ignore
                (Corpus.Comparison.compare_fixture ~fixture ~before:"before"
                   ~after:"after")))
        [ "results"; "."; "group/library" ])
