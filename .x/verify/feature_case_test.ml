let describe, assert_eq, require = Test.(describe, assert_eq, require)
let source, parsed, accept = Feature_input_test.(source, parsed, accept)

let () =
  describe "feature case" @@ fun it ->
  Feature_input_test.register it;
  it "should classify agx exit statuses" (fun () ->
      let classify exit diagnostics =
        Feature_case.classify ~exit ~diagnostics
      in
      assert_eq ~expected:(Some Feature_case.Accepted) (classify 0 "");
      assert_eq ~expected:(Some Feature_case.Rejected)
        (classify 1 "a:1:1: typing: Bool !=< Nat");
      assert_eq ~expected:(Some Feature_case.Unsupported)
        (classify 1 "a:1:1: syntax: unsupported syntax: pattern-matching binder");
      assert_eq ~expected:(Some Feature_case.Exhausted) (classify 3 "limit");
      List.iter
        (fun exit -> assert_eq ~expected:None (classify exit ""))
        [ 2; 4; 42 ]);
  it "should fail parity only when agx accepts what Agda rejects" (fun () ->
      let reject = Feature_case.Reject "error" in
      require (not (Feature_case.sound reject Accepted)) "unsound";
      List.iter
        (fun outcome ->
          require (Feature_case.sound reject outcome) "reject";
          require (Feature_case.sound Accept outcome) "accept")
        [ Rejected; Unsupported; Exhausted ];
      require (Feature_case.sound Accept Accepted) "accepted");
  it "should normalize the first diagnostic line" (fun () ->
      assert_eq ~expected:"ch08/ex01.agda:3:1: typing: _ x != _ y_2"
        (Feature_case.first_line ~prefix:"../owned/features/"
           "\n\
            ../owned/features/ch08/ex01.agda:3:1:\ttyping: _12 x != _345 y_2\n\
            next\n");
      let long = String.make 199 'a' ^ "λ" in
      assert_eq ~expected:(String.make 199 'a')
        (Feature_case.first_line ~prefix:"" long));
  it "should round-trip outcome records" (fun () ->
      let records =
        [
          {
            Feature_case.case_name = "ex01_base";
            expected = `Accept;
            outcome = Accepted;
            diagnostic = "";
          };
          {
            case_name = "ex02_bad";
            expected = `Reject;
            outcome = Unsupported;
            diagnostic = "x.agda:1:1: syntax: unsupported syntax: y";
          };
        ]
      in
      let text = String.concat "" (List.map Feature_case.render records) in
      assert_eq ~expected:"ex01_base\taccept\taccepted\n"
        (Feature_case.render (List.hd records));
      assert_eq ~expected:(Ok records) (Feature_case.parse_records text);
      List.iter
        (fun line ->
          require (Result.is_error (Feature_case.parse_records line)) line)
        [
          "ex01\taccept\taccepted";
          "ex01_a\tmaybe\taccepted";
          "ex01_a\taccept\tpassed";
          "ex01_a\taccept\taccepted\tdiagnostic";
          "ex01_a\taccept\trejected";
        ]);
  it "should parse the known wrong acceptances" (fun () ->
      assert_eq
        ~expected:
          (Ok
             [
               {
                 Feature_case.known_path = "ch08_datatypes/ex02_bad.agda";
                 reason = "occurs check (fix: index unification)";
               };
             ])
        (Feature_case.parse_known
           "# comment\n\n\
            ch08_datatypes/ex02_bad.agda: occurs check (fix: index unification)\n");
      List.iter
        (fun text ->
          require (Result.is_error (Feature_case.parse_known text)) text)
        [
          "ch08_datatypes/ex02_bad.agda\n";
          "ch08_datatypes/ex02_bad.agda:\n";
          "data_types/bad.agda: reason\n";
          "ch08_datatypes/ex02_bad.agda: a\nch08_datatypes/ex02_bad.agda: b\n";
        ]);
  let chapter = List.nth Feature_case.chapters 7 in
  let case = parsed (source accept "") in
  let negative =
    {
      case with
      name = "ex04_negative";
      path = "ch08_datatypes/ex04_negative.agda";
      expectation = Reject "error";
    }
  in
  let record ?(diagnostic = "d") case_name expected outcome =
    { Feature_case.case_name; expected; outcome; diagnostic }
  in
  let known =
    [ { Feature_case.known_path = negative.path; reason = "fix in progress" } ]
  in
  it "should require known entries to name rejected cases" (fun () ->
      assert_eq ~expected:(Ok ())
        (Feature_case.check_known known [ case; negative ]);
      require
        (Result.is_error (Feature_case.check_known known [ case ]))
        "missing";
      require
        (Result.is_error
           (Feature_case.check_known
              [ { Feature_case.known_path = case.path; reason = "r" } ]
              [ case ]))
        "accept case");
  it "should fail parity on an unlisted wrong acceptance" (fun () ->
      let accepted =
        [ record ~diagnostic:"" "ex04_negative" `Reject Accepted ]
      in
      assert_eq ~expected:1
        (List.length (Feature_case.parity chapter [] accepted));
      assert_eq ~expected:[] (Feature_case.parity chapter known accepted));
  it "should fail parity when a listed case is no longer accepted" (fun () ->
      let rejected = [ record "ex04_negative" `Reject Rejected ] in
      assert_eq ~expected:[] (Feature_case.parity chapter [] rejected);
      assert_eq ~expected:1
        (List.length (Feature_case.parity chapter known rejected));
      assert_eq ~expected:1 (List.length (Feature_case.parity chapter known [])));
  it "should total the matrix columns per chapter" (fun () ->
      let unrecorded = { case with name = "ex05_new" } in
      let records =
        [
          record "ex03_indexed_vector" `Accept Rejected;
          record ~diagnostic:"" "ex04_negative" `Reject Accepted;
        ]
      in
      let table chapters_known =
        Feature_case.matrix ~known:chapters_known
          [ (chapter, [ case; negative; unrecorded ], records) ]
      in
      let listed = table known in
      require
        (Test.contains listed
           "| [`ch08_datatypes`](ch08_datatypes/README.md) — Data Types | 3 | \
            2 | 1 |  |  |  |  | 1 | 1 | 1 |\n")
        listed;
      require
        (Test.contains listed
           "| **Total** | 3 | 2 | 1 |  |  |  |  | 1 | 1 | 1 |\n")
        listed;
      require
        (Test.contains listed
           "- `.x/fixtures/owned/features/ch08_datatypes/ex04_negative.agda`: \
            fix in progress\n")
        listed;
      let unlisted = table [] in
      require
        (Test.contains unlisted
           "| **Total** | 3 | 2 | 1 |  |  |  |  |  | 2 | 1 |\n")
        unlisted);
  it "should update only the marked README summary and count both verdicts"
    (fun () ->
      let records =
        [
          record ~diagnostic:"" "ex03_indexed_vector" `Accept Accepted;
          record "ex04_negative" `Reject Rejected;
        ]
      in
      let missing = { case with name = "ex05_new" } in
      let update =
        Feature_case.update_readme ~known:[]
          [ (chapter, [ case; negative; missing ], records) ]
      in
      let start = "<!-- feature-matrix:start -->\n" in
      let stop = "<!-- feature-matrix:end -->\n" in
      let original = "title\n" ^ start ^ "old\n" ^ stop ^ "tail\n" in
      let updated = Result.get_ok (update original) in
      require (Test.contains updated "2 / 3 cases (66.67%)") updated;
      require
        (Test.contains updated "Ag2O accepts 1 of 2 positive cases")
        updated;
      require (String.starts_with ~prefix:("title\n" ^ start) updated) updated;
      require (String.ends_with ~suffix:(stop ^ "tail\n") updated) updated;
      assert_eq ~expected:(Ok updated) (update updated);
      List.iter
        (fun broken -> require (Result.is_error (update broken)) broken)
        [ ""; start; stop ^ start; original ^ original; start ^ start ^ stop ]);
  it "should describe a case by its first explanation comment" (fun () ->
      let described header body = (parsed (source header body)).description in
      assert_eq ~expected:"One line. Two lines."
        (described (accept @ [ "-- One line."; "-- Two lines." ]) "");
      assert_eq ~expected:"After the module line."
        (described accept
           "\n-- After the module line.\n\n-- Not this paragraph.\n");
      assert_eq ~expected:"" (described accept "open import Agda.Builtin.Nat\n"));
  it "should list every case of a chapter with its outcome" (fun () ->
      let described =
        { case with description = "Explained."; topic = "indexed datatypes" }
      in
      let records =
        [
          record ~diagnostic:"ch08_datatypes/ex04_negative.agda:7:9: typing: no"
            "ex04_negative" `Reject Rejected;
        ]
      in
      let readme =
        Feature_case.chapter_readme ~known:[] chapter [ described; negative ]
          records
      in
      require (Test.contains readme "# ch08_datatypes — Data Types\n") readme;
      require
        (Test.contains readme
           "1. [`ex03_indexed_vector`](ex03_indexed_vector.agda) — *indexed \
            datatypes*. Explained. Agda accepts; agx is not recorded.\n")
        readme;
      require
        (Test.contains readme
           "2. [`ex04_negative`](ex04_negative.agda) — *indexed datatypes*. \
            Agda rejects with `error`; agx rejects: `7:9: typing: no`.\n")
        readme)
