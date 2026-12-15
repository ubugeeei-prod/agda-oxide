let describe, assert_eq = Test.(describe, assert_eq)
let require, equal_int, equal_string = Test.(require, equal_int, equal_string)
let contains = Test.contains

let () =
  describe "progress" @@ fun it ->
  it "should count complete native report lines with or without a group name"
    (fun () ->
      let output =
        "core: 12 named cases passed\n16 named cases passed\n"
        ^ String.make 5000 'x' ^ ": 3 named cases passed"
      in
      equal_int ~expected:31 (Progress.count_cases output));
  it "should ignore activity and invalid summaries in a native report"
    (fun () ->
      let output =
        "test: core / should preserve values\n\
         core: many named cases passed\n\
         core: 3 named cases failed\n\
         core: 4 named cases passed later\n"
      in
      equal_int ~expected:0 (Progress.count_cases output));
  it "should display complete suites as chunks arrive" (fun () ->
      let out = Buffer.create 64 in
      let progress =
        Progress.create ~mode:Rich ~interactive:false ~color:false
          ~write:(fun text -> Buffer.add_string out text)
          ()
      in
      Progress.start progress "Native behavior";
      assert_eq ~expected:true (Buffer.length out > 0);
      Progress.feed progress Exec.Stdout "core: 12 named ca";
      Progress.feed progress Exec.Stdout "ses passed\n";
      Progress.native_tick progress;
      Progress.feed progress Exec.Stdout "parse: 16 named cases passed\n";
      Progress.finish progress;
      let text = Buffer.contents out in
      require (contains text "core") "a completed suite was not displayed";
      require
        (contains text "2 groups · 28 tests")
        "split output was double-counted or lost";
      assert_eq ~expected:false (String.contains text '\027'));
  it "should keep compact output concise and informative" (fun () ->
      let out = Buffer.create 64 in
      let progress =
        Progress.create ~mode:Compact ~interactive:false ~color:false
          ~write:(fun text -> Buffer.add_string out text)
          ()
      in
      Progress.start progress "Native behavior";
      Progress.feed progress Exec.Stdout
        "test: core / should preserve values\ncore: 12 named cases passed\n";
      Progress.finish progress;
      let text = Buffer.contents out in
      assert_eq ~expected:false (contains text "should preserve values");
      require
        (contains text "1 group · 12 tests")
        "the compact summary lost test counts");
  it "should show current cases on interactive terminals" (fun () ->
      let out = Buffer.create 64 in
      let progress =
        Progress.create ~mode:Rich ~interactive:true ~color:false
          ~write:(fun text -> Buffer.add_string out text)
          ()
      in
      Progress.start progress "Native behavior";
      Progress.feed progress Exec.Stdout "test: core / should preserve values\n";
      Progress.native_tick progress;
      require
        (contains (Buffer.contents out) "core / preserve values")
        "the active case was hidden";
      Progress.finish progress);
  it "should show the dump kind and filename after a fixture completes"
    (fun () ->
      let out = Buffer.create 128 in
      let progress =
        Progress.create ~mode:Rich ~interactive:false ~color:false
          ~write:(fun text -> Buffer.add_string out text)
          ()
      in
      Progress.start progress "Native tests";
      Progress.feed progress Exec.Stdout
        "test: owned fixture dumps / should match the clif dump of \
         sibling_builtins/own_nat.agda\n\
         owned fixture dumps: 1 named cases passed\n";
      Progress.native_tick progress;
      require
        (contains (Buffer.contents out) "clif / own_nat.agda")
        "the completion line hid the fixture");
  it "should show the source file for a sharded conformance check" (fun () ->
      let out = Buffer.create 128 in
      let progress =
        Progress.create ~mode:Rich ~interactive:true ~color:false
          ~write:(fun text -> Buffer.add_string out text)
          ()
      in
      Progress.start progress "Native tests";
      Progress.feed progress Exec.Stdout
        "test: pinned source conformance 3/8 / should check for \
         .x/fixtures/git/agda_categories/src/Categories/2-Category.agda\n";
      Progress.native_tick progress;
      require
        (contains (Buffer.contents out) "3/8 / 2-Category.agda")
        "the shard name hid the file");
  it "should retain periodic progress from completed suites in the terminal"
    (fun () ->
      let out = Buffer.create 128 and now = ref 0. in
      let progress =
        Progress.create ~mode:Rich ~interactive:true ~color:true
          ~clock:(fun () -> !now)
          ~write:(fun text -> Buffer.add_string out text)
          ()
      in
      Progress.start progress "Native tests";
      Progress.feed progress Exec.Stdout "core: 2 named cases passed\n";
      Progress.native_tick progress;
      now := 1.;
      Progress.feed progress Exec.Stdout "parse: 3 named cases passed\n";
      Progress.native_tick progress;
      now := 10.1;
      Progress.feed progress Exec.Stdout "index: 4 named cases passed\n";
      Progress.native_tick progress;
      Progress.finish progress;
      let text = Buffer.contents out in
      assert_eq ~expected:false (contains text "groups · parse\n");
      assert_eq ~expected:true
        (contains text "  00:10 · 9 tests passed · 3 groups · index\n"));
  it "should preserve partial lines across separate streams" (fun () ->
      let out = Buffer.create 64 in
      let progress =
        Progress.create ~mode:Rich ~interactive:false ~color:false
          ~write:(fun text -> Buffer.add_string out text)
          ()
      in
      Progress.start progress "Native behavior";
      Progress.feed progress Exec.Stdout "core: 2 named ";
      Progress.feed progress Exec.Stderr "parse: 3 named cases passed\n";
      Progress.feed progress Exec.Stdout "cases passed\n";
      Progress.finish progress;
      assert_eq ~expected:true
        (contains (Buffer.contents out) "2 groups · 5 tests"));
  it "should preserve failure status in the terminal view" (fun () ->
      let out = Buffer.create 64 in
      let progress =
        Progress.create ~mode:Rich ~interactive:true ~color:false
          ~write:(fun text -> Buffer.add_string out text)
          ()
      in
      Progress.start progress "Native behavior";
      Progress.feed progress Exec.Stdout "test: core / should preserve values\n";
      Progress.fail progress;
      let text = Buffer.contents out in
      assert_eq ~expected:true (contains text "✗ Native behavior");
      assert_eq ~expected:false (contains text "✓ Native behavior"));
  it "should keep terminal activity on one bounded line" (fun () ->
      let out = Buffer.create 64 and now = ref 0. in
      let progress =
        Progress.create ~mode:Rich ~interactive:true ~color:true
          ~clock:(fun () -> !now)
          ~write:(fun text -> Buffer.add_string out text)
          ()
      in
      Progress.start progress "Native behavior";
      Buffer.clear out;
      for _ = 1 to 100 do
        Progress.feed progress Exec.Stdout
          ("test: " ^ String.make 500 'g' ^ " / should preserve values\n");
        Progress.native_tick progress
      done;
      let text = Buffer.contents out in
      assert_eq ~expected:false (String.contains text '\n');
      assert_eq ~expected:false (contains text "should preserve values");
      assert_eq ~expected:false (contains text "test:");
      assert_eq ~expected:false (contains text (String.make 55 'g'));
      assert_eq ~expected:true (contains text "00:00 · Running tests");
      assert_eq ~expected:true (String.ends_with ~suffix:"…" text);
      assert_eq ~expected:2 (String.split_on_char '\r' text |> List.length);
      Progress.finish progress;
      assert_eq ~expected:true
        (contains (Buffer.contents out) "\027[32m✓\027[0m Native behavior"));
  it "should rate-limit progress in redirected output" (fun () ->
      let out = Buffer.create 64 and now = ref 0. in
      let progress =
        Progress.create
          ~clock:(fun () -> !now)
          ~mode:Rich ~interactive:false ~color:false
          ~write:(fun text -> Buffer.add_string out text)
          ()
      in
      Progress.start progress "Native behavior";
      for _ = 1 to 100 do
        Progress.feed progress Exec.Stdout "core: 1 named cases passed\n"
      done;
      Progress.native_tick progress;
      now := 4.9;
      Progress.native_tick progress;
      now := 5.1;
      Progress.feed progress Exec.Stdout "parse: 2 named cases passed\n";
      Progress.native_tick progress;
      Progress.finish progress;
      let text = Buffer.contents out in
      assert_eq ~expected:5 (String.split_on_char '\n' text |> List.length);
      assert_eq ~expected:true (contains text "101 groups · 102 tests");
      assert_eq ~expected:false (String.contains text '\027'));
  it "should show elapsed time while native targets produce no output"
    (fun () ->
      let out = Buffer.create 64 and now = ref 0. in
      let progress =
        Progress.create ~mode:Rich ~interactive:false ~color:false
          ~clock:(fun () -> !now)
          ~write:(fun text -> Buffer.add_string out text)
          ()
      in
      Progress.start progress "Native tests";
      Progress.native_tick progress;
      now := 6.;
      Progress.native_tick progress;
      require
        (contains (Buffer.contents out) "00:06 · Preparing test targets")
        "a silent build did not report elapsed time");
  it "should honor terminal color preferences" (fun () ->
      let enabled preference ~interactive ~no_color ~term =
        Progress.color_enabled preference ~interactive ~no_color ~term
      in
      assert_eq ~expected:true
        (enabled Auto ~interactive:true ~no_color:false ~term:(Some "xterm"));
      assert_eq ~expected:false
        (enabled Auto ~interactive:false ~no_color:false ~term:None);
      assert_eq ~expected:false
        (enabled Auto ~interactive:true ~no_color:true ~term:None);
      assert_eq ~expected:false
        (enabled Auto ~interactive:true ~no_color:false ~term:(Some "dumb"));
      assert_eq ~expected:false
        (enabled Never ~interactive:true ~no_color:false ~term:None);
      assert_eq ~expected:true
        (enabled Always ~interactive:false ~no_color:true ~term:(Some "dumb")));
  it "should keep compact phase output to one summary" (fun () ->
      let out = Buffer.create 64 in
      let progress =
        Progress.create ~mode:Compact ~interactive:false ~color:false
          ~write:(fun text -> Buffer.add_string out text)
          ()
      in
      Progress.start ~announce:false progress "Check specifications";
      Progress.update progress ~completed:1 ~total:2 "current.agda";
      Progress.finish ~detail:"2 safe specifications" progress;
      let text = Buffer.contents out in
      require
        (contains text "✓ Check specifications · 2 safe specifications")
        "the phase total disappeared";
      require
        (not (contains text "current.agda"))
        "compact output leaked activity";
      equal_int ~expected:2 (List.length (String.split_on_char '\n' text)));
  it "should explain a successful phase without fresh test counts" (fun () ->
      let out = Buffer.create 64 in
      let progress =
        Progress.create ~mode:Rich ~interactive:false ~color:false
          ~write:(fun text -> Buffer.add_string out text)
          ()
      in
      Progress.start progress "Native tests";
      Progress.finish ~empty_detail:"test targets current" progress;
      assert_eq ~expected:true
        (contains (Buffer.contents out) "✓ Native tests · test targets current"));
  it "should find a failure before subsequent linker output" (fun () ->
      let warnings =
        String.concat "" (List.init 100 (fun _ -> "ld: warning\n"))
      in
      let error = "Fatal error: the compiler test failed\n" in
      let excerpt =
        Progress.failure_excerpt ~limit:80 ~stdout:"test: compiler\n"
          ~stderr:(warnings ^ error ^ warnings)
      in
      require
        (String.starts_with ~prefix:error excerpt)
        "the diagnostic was lost";
      require (String.length excerpt <= 80) "the excerpt exceeded its budget";
      equal_string ~expected:"error: invalid target\n"
        (Progress.failure_excerpt ~limit:80 ~stdout:"error: invalid target\n"
           ~stderr:warnings));
  it "should keep compiler warnings promoted to errors in compact output"
    (fun () ->
      let diagnostic =
        "Error (warning 9 [missing-record-field-pattern]): missing fields\n"
      in
      let command = "(cd _build/default && ocamlopt " ^ String.make 8192 'x' in
      let stderr =
        "File \"package/entry.ml\", lines 19-22:\n" ^ diagnostic ^ command
      in
      equal_string ~expected:diagnostic
        (Progress.failure_excerpt ~limit:(String.length diagnostic) ~stdout:""
           ~stderr));
  it "should keep the compiler location and source lines with their error"
    (fun () ->
      let location = "File \"package/entry.ml\", line 1, characters 21-23:\n" in
      let source =
        "1 | let label : string = 12\n                         ^^\n"
      in
      let message = "Error: The constant 12 has type int\n" in
      let diagnostic = location ^ source ^ message in
      let noise = String.make 2000 'x' ^ "\n" in
      let stderr = noise ^ diagnostic ^ noise in
      equal_string ~expected:diagnostic
        (Progress.failure_excerpt ~limit:(String.length diagnostic) ~stdout:""
           ~stderr);
      equal_string ~expected:message
        (Progress.failure_excerpt ~limit:(String.length message) ~stdout:""
           ~stderr);
      equal_string ~expected:(location ^ message)
        (Progress.failure_excerpt ~limit:1600 ~stderr:""
           ~stdout:(noise ^ location ^ message));
      equal_string ~expected:message
        (Progress.failure_excerpt ~limit:1600 ~stdout:""
           ~stderr:(location ^ source ^ "Warning: unused\n" ^ message)));
  it "should keep the rich checker diagnostic ahead of later activity"
    (fun () ->
      let diagnostic = "error · typing: unsolved goal\n" in
      let stdout = "Checking import\n" ^ diagnostic ^ String.make 8192 'x' in
      equal_string ~expected:diagnostic
        (Progress.failure_excerpt ~limit:(String.length diagnostic) ~stdout
           ~stderr:"Repeated progress"));
  it "should bound excerpts without splitting UTF-8 code points" (fun () ->
      equal_string ~expected:"seconderr"
        (Progress.failure_excerpt ~limit:9 ~stdout:"first\nsecond" ~stderr:"err");
      equal_string ~expected:"Error: "
        (Progress.failure_excerpt ~limit:8 ~stdout:"Error: λ" ~stderr:"");
      equal_string ~expected:"end"
        (Progress.failure_excerpt ~limit:4 ~stdout:"λend" ~stderr:"");
      equal_string ~expected:""
        (Progress.failure_excerpt ~limit:0 ~stdout:"Error: bad" ~stderr:""))
