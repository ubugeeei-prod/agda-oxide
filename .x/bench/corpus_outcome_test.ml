let describe, equal_string, assert_eq = Test.(describe, equal_string, assert_eq)

let run () =
  describe "corpus outcomes" @@ fun it ->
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
      check (Exited 0) "checked A.agda (0 definitions)\n" "A.agda:\n"
        "process_failure";
      check (Exited 1) "" "typing error" "rejected";
      check (Exited 2) "" "usage" "process_failure";
      check (Exited 3) "" "budget" "resource";
      check (Exited 4) "" "I/O error" "io";
      check (Exited 70) "" "internal error" "internal";
      check (Signaled Sys.sigkill) "" "" "process_failure";
      check Timed_out "" "" "timeout");
  it "should require one-based decimal coordinates on each warning" (fun () ->
      let file = "A.agda" and stdout = "checked A.agda (1 definitions)\n" in
      let classify position =
        let stderr = file ^ ":" ^ position ^ ": warning: unused name\n" in
        Corpus.classify file { Exec.status = Exited 0; stdout; stderr }
      in
      assert_eq ~expected:Corpus.Accepted (classify "1:1");
      List.iter
        (fun position ->
          assert_eq ~expected:Corpus.Process_failure (classify position))
        [ "0:1"; "1:0"; "-1:1"; "1:+1"; "01:1"; "1:0x10"; "1_0:1" ]);
  it "should reject blank or truncated warning lines on a successful exit"
    (fun () ->
      let file = "src/A.agda" in
      let first = file ^ ":2:1: warning: first: detail" in
      let last = file ^ ":5:12: warning: second" in
      let classify stderr =
        let stdout = "checked src/A.agda (1 definitions)\n" in
        Corpus.classify file { Exec.status = Exited 0; stdout; stderr }
      in
      assert_eq ~expected:Corpus.Accepted (classify "");
      assert_eq
        ~expected:(Some [ first; last ])
        (Corpus.warnings file (first ^ "\n" ^ last ^ "\n"));
      List.iter
        (fun stderr ->
          assert_eq ~expected:Corpus.Process_failure (classify stderr))
        [ "\n"; first; first ^ "\n" ^ last; first ^ "\n\n" ^ last ^ "\n" ]);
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
      assert_eq ~expected:3 (Corpus.Counts.incomplete counts 6))
