let describe, equal_string, assert_eq, raises =
  Test.(describe, equal_string, assert_eq, raises)

(* Exercise the actual capture limit without waiting for a process timeout. *)
let () =
  match Sys.argv with
  | [| _; "--mock-check"; file |] ->
      Printf.printf "checked %s (1 definitions)\n" file;
      (match file with
      | "src/Warning.agda" -> Printf.eprintf "%s:1:1: warning: unused\n" file
      | "src/Partial.agda" -> Printf.eprintf "%s:1:1: warning: interrupted" file
      | "src/Noisy.agda" -> prerr_string (String.make 65537 'x')
      | _ -> exit 2);
      exit 0
  | _ -> ()

let run () =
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
      assert_eq ~expected:3 (Corpus.Counts.incomplete counts 6));
  it "should sum per-package outcomes independently" (fun () ->
      let fixture total accepted incomplete =
        { Corpus.summary = Json.null; total; accepted; incomplete }
      in
      assert_eq ~expected:(0, 0, 0) (Corpus.totals []);
      assert_eq ~expected:(11, 5, 3)
        (Corpus.totals [ fixture 6 2 3; fixture 5 3 0 ]));
  let package ?warnings name ~total ~accepted ~rejected ~resource ~timeout =
    let optional =
      match warnings with
      | None -> []
      | Some n -> [ ("accepted_with_warnings", Json.int n) ]
    in
    Json.object_
      (optional
      @ [
          ("name", Json.string name);
          ("total", Json.int total);
          ("accepted", Json.int accepted);
          ("rejected", Json.int rejected);
          ("resource", Json.int resource);
          ("timeout", Json.int timeout);
          ("internal", Json.int 0);
          ("io", Json.int 0);
          ("output_limit", Json.int 0);
          ("process_failure", Json.int 0);
        ])
  in
  let report fixtures ~total ~accepted ~incomplete =
    let summary =
      Json.object_
        [
          ("total", Json.int total);
          ("accepted", Json.int accepted);
          ("incomplete", Json.int incomplete);
        ]
    in
    Json.object_ [ ("summary", summary); ("fixtures", Json.array fixtures) ]
  in
  let refuse expected snapshot =
    raises ~expected
      ~matches:(function
        | Corpus.Comparison.Invalid message -> message = expected | _ -> false)
      (fun () -> ignore (Corpus.Comparison.select snapshot "selected"))
  in
  it "should reconcile all packages when selecting a single fixture" (fun () ->
      let selected =
        package "selected" ~total:3 ~accepted:2 ~rejected:1 ~resource:0
          ~timeout:0
      in
      let other =
        package "other" ~total:5 ~accepted:1 ~rejected:1 ~resource:2 ~timeout:1
      in
      let snapshot = report [ other; selected ] in
      assert_eq ~expected:selected
        (Corpus.Comparison.select
           (snapshot ~total:8 ~accepted:3 ~incomplete:3)
           "selected");
      refuse "inconsistent summary count for total"
        (snapshot ~total:3 ~accepted:3 ~incomplete:3);
      refuse "inconsistent summary count for accepted"
        (snapshot ~total:8 ~accepted:2 ~incomplete:3);
      refuse "inconsistent summary count for incomplete"
        (snapshot ~total:8 ~accepted:3 ~incomplete:1);
      refuse "duplicate fixture other in fixtures"
        (report [ selected; other; other ] ~total:13 ~accepted:4 ~incomplete:6));
  it "should reject impossible counts in an unselected package" (fun () ->
      let selected =
        package "selected" ~total:1 ~accepted:1 ~rejected:0 ~resource:0
          ~timeout:0
      in
      let snapshot ~total ~resource ~timeout =
        let other =
          package "other" ~total ~accepted:0 ~rejected:0 ~resource ~timeout
        in
        report [ selected; other ] ~total:2 ~accepted:1 ~incomplete:1
      in
      refuse "inconsistent fixture total for other"
        (snapshot ~total:1 ~resource:1 ~timeout:1);
      refuse "invalid count for other: timeout"
        (snapshot ~total:1 ~resource:2 ~timeout:(-1));
      refuse "corpus count overflow"
        (snapshot ~total:max_int ~resource:max_int ~timeout:1);
      refuse "corpus count overflow"
        (snapshot ~total:max_int ~resource:max_int ~timeout:0));
  it "should bound warnings by acceptances even outside the focused package"
    (fun () ->
      let entry ?warnings name =
        package ?warnings name ~total:2 ~accepted:1 ~rejected:1 ~resource:0
          ~timeout:0
      in
      let selected = entry "selected" in
      let snapshot other =
        report [ selected; other ] ~total:4 ~accepted:2 ~incomplete:0
      in
      assert_eq ~expected:selected
        (Corpus.Comparison.select
           (snapshot (entry ~warnings:1 "other"))
           "selected");
      refuse "inconsistent count for accepted_with_warnings in other"
        (snapshot (entry ~warnings:2 "other"));
      refuse "invalid count for other: accepted_with_warnings"
        (snapshot (entry ~warnings:(-1) "other"));
      refuse "empty fixture name" (snapshot (entry ""));
      let empty =
        package "other" ~total:0 ~accepted:0 ~rejected:0 ~resource:0 ~timeout:0
      in
      refuse "empty fixture other"
        (report [ selected; empty ] ~total:2 ~accepted:1 ~incomplete:0));
  let example () =
    let manifest =
      Printf.sprintf
        {|{"schema":1,"fixtures":[{"name":"example","path":".x/fixtures/git/example","release":"test","revision":"%s","oracle_version":"2.8.0","notices":{"LICENSE":"none"},"entrypoints":[],"flags":[],"coverage_roots":["src"],"include":["src"]}]}|}
        (String.make 40 'a')
    in
    List.hd (Result.get_ok (Manifest.parse manifest))
  in
  it "should reject ignored inputs that the active checker can discover"
    (fun () ->
      Exec.with_directory (fun directory ->
          let git args = Corpus.git ("-C" :: directory :: args) in
          let check libraries =
            Corpus.check_ignored_inputs ~libraries git "example"
          in
          let refuse libraries =
            raises ~expected:"ignored Agda inputs"
              ~matches:(function
                | Failure message ->
                    message = "fixture has ignored Agda inputs: example"
                | _ -> false)
              (fun () -> check libraries)
          in
          let write path text =
            Out_channel.with_open_bin (Filename.concat directory path)
              (fun channel -> output_string channel text)
          in
          ignore (git [ "init"; "-q"; "--template=" ]);
          Sys.mkdir (Filename.concat directory "src") 0o700;
          write ".gitignore" "src/\n";
          write "src/Cached.agdai" "";
          check true;
          write "src/local.agda-lib" "name: local\n";
          refuse true;
          check false;
          List.iter
            (fun suffix ->
              let path = "src/A" ^ suffix in
              write path "module A where\n";
              refuse false;
              Sys.remove (Filename.concat directory path))
            [ ".agda"; ".lagda"; ".lagda.md"; ".lagda.tex" ]));
  it "should reject a file used as a pinned include directory" (fun () ->
      let fixture = example () in
      let path = Sys.executable_name in
      let fixture = { fixture with coverage_includes = [ path ] } in
      let expected = "missing corpus include directory: " ^ path in
      raises ~expected
        ~matches:(function Failure message -> message = expected | _ -> false)
        (fun () ->
          ignore (Corpus.prepare ~libraries:true [ fixture ] [ fixture ])));
  it "should separate warnings from interrupted and oversized diagnostics"
    (fun () ->
      let fixture = example () in
      let files =
        [ "src/Warning.agda"; "src/Partial.agda"; "src/Noisy.agda" ]
      in
      Exec.with_directory (fun directory ->
          let result =
            Corpus.collect_fixture ~jobs:2
              (Exec.absolute Sys.executable_name)
              directory
              (fixture, files, [ "--mock-check" ])
          in
          assert_eq ~expected:(3, 1, 2) (Corpus.totals [ result ]);
          assert_eq
            ~expected:(Some (Json.int 1))
            (Json.member result.summary "accepted_with_warnings");
          let outcomes, _, _ =
            Corpus.Comparison.read_files directory fixture.name result.summary
          in
          assert_eq
            ~expected:
              [
                ("src/Noisy.agda", Corpus.Output_limit);
                ("src/Partial.agda", Process_failure);
                ("src/Warning.agda", Accepted);
              ]
            (Corpus.Comparison.Files.bindings outcomes)));
  it "should restrict tracked sources to the declared roots and path budget"
    (fun () ->
      let fixture = example () in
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
      List.iter
        (fun path -> assert_eq ~expected:[] (tracked path))
        [ "src/A.lagda"; "src/A.lagda.md"; "src/A.lagda.tex" ];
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
        [ "results"; "."; "group/library" ]);
  (* The report omits the optional digest so the reader must
     reconcile the supplied rows with the declared counts. *)
  let snapshot ?(dependency = 'b') ?(overrides = []) rows use =
    let rec edit = function
      | Json.Object fields ->
          let replace (key, value) =
            match List.assoc_opt key overrides with
            | Some replacement -> (key, replacement)
            | None -> (key, edit value)
          in
          Json.object_ (List.map replace fields)
      | Json.Array values -> Json.array (List.map edit values)
      | value -> value
    in
    Exec.with_directory (fun directory ->
        let results = Filename.concat directory "results.json" in
        let sources = Filename.concat directory "example.json" in
        let pin = String.make 40 'a' and sha = String.make 64 'c' in
        let metadata =
          Printf.sprintf
            {|{"schema":1,"manifest_sha256":"%s","profile":"release",
               "timeout_ms":30000,"max_output_bytes_per_stream":65536,
               "compiler_revision":"%s","working_tree":false,
               "executable_sha256":"%s","host":"test","jobs":1,
               "input_checkouts":[{"name":"example","revision":"%s"},
                                  {"name":"dependency","revision":"%s"}],
               "summary":{"total":6,"accepted":3,"incomplete":0},
               "fixtures":[{"name":"example","revision":"%s","roots":["src"],
                 "arguments":["--check"],"outcomes":"example.json",
                 "total":6,"accepted":3,"rejected":3,"resource":0,"timeout":0,
                 "internal":0,"io":0,"output_limit":0,"process_failure":0}]}|}
            sha pin sha pin
            (String.make 40 dependency)
            pin
        in
        let row (file, outcome) = Corpus.row file outcome None "" "" in
        Out_channel.with_open_bin results (fun ch ->
            output_string ch (Json.render (edit (Json.parse metadata))));
        Out_channel.with_open_bin sources (fun ch ->
            output_string ch (Json.render (Json.array (List.map row rows))));
        use directory)
  in
  let baseline : (string * Corpus.outcome) list =
    [
      ("src/A.agda", Accepted);
      ("src/B.agda", Rejected);
      ("src/Left/A.agda", Accepted);
      ("src/Left/B.agda", Rejected);
      ("src/Right/A.agda", Rejected);
      ("src/Right/B.agda", Accepted);
    ]
  in
  let compare before after =
    Corpus.Comparison.compare_fixture ~fixture:"example" ~before ~after
  in
  it "should list every loss and gain when all package totals stay fixed"
    (fun () ->
      let changed : (string * Corpus.outcome) list =
        [
          ("src/Right/B.agda", Rejected);
          ("src/Right/A.agda", Accepted);
          ("src/Left/B.agda", Accepted);
          ("src/Left/A.agda", Rejected);
          ("src/B.agda", Rejected);
          ("src/A.agda", Accepted);
        ]
      in
      let result =
        snapshot baseline (fun before -> snapshot changed (compare before))
      in
      let field, string, array = Corpus.Comparison.(field, string, array) in
      let rows key = array (field result key) in
      assert_eq ~expected:(Json.int 1) (field result "schema");
      assert_eq
        ~expected:
          [
            ("src/Left/A.agda", "accepted", "rejected");
            ("src/Left/B.agda", "rejected", "accepted");
            ("src/Right/A.agda", "rejected", "accepted");
            ("src/Right/B.agda", "accepted", "rejected");
          ]
        (List.map
           (fun row ->
             (string row "file", string row "before", string row "after"))
           (rows "changes"));
      assert_eq
        ~expected:
          [
            ("accepted", "accepted", Json.int 1);
            ("accepted", "rejected", Json.int 2);
            ("rejected", "accepted", Json.int 2);
            ("rejected", "rejected", Json.int 1);
          ]
        (List.map
           (fun row ->
             (string row "before", string row "after", field row "count"))
           (rows "transitions")));
  it "should reject different limits and dependency pins even on identical rows"
    (fun () ->
      snapshot baseline (fun before ->
          let refuse expected after =
            raises ~expected
              ~matches:(function
                | Failure message -> message = expected | _ -> false)
              (fun () -> ignore (compare before after))
          in
          snapshot
            ~overrides:[ ("timeout_ms", Json.int 1) ]
            baseline
            (refuse "different corpus inputs: timeout_ms");
          snapshot ~dependency:'d' baseline
            (refuse "different corpus checkout: dependency")));
  it "should read a one-file package without a historical warning count"
    (fun () ->
      let overrides =
        [
          ("total", Json.int 1);
          ("accepted", Json.int 1);
          ("rejected", Json.int 0);
        ]
      in
      let file = "src/Only.agda" in
      let run =
        snapshot ~overrides
          [ (file, Accepted) ]
          (Corpus.Comparison.snapshot ~fixture:"example")
      in
      assert_eq
        ~expected:[ (file, Corpus.Accepted) ]
        (Corpus.Comparison.Files.bindings run.files));
  it "should verify run metadata even when the selected rows agree" (fun () ->
      let refuse ((key, _) as override) =
        snapshot ~overrides:[ override ] baseline (fun directory ->
            let expected = "invalid " ^ key in
            raises ~expected
              ~matches:(function
                | Corpus.Comparison.Invalid message -> message = expected
                | _ -> false)
              (fun () ->
                ignore (Corpus.Comparison.snapshot ~fixture:"example" directory)))
      in
      List.iter refuse
        [
          ("timeout_ms", Json.int 0);
          ("max_output_bytes_per_stream", Json.string "65536");
          ("jobs", Json.int 0);
          ("working_tree", Json.string "false");
          ("profile", Json.null);
          ("host", Json.string "");
          ("compiler_revision", Json.null);
          ("manifest_sha256", Json.string (String.make 64 'g'));
          ("executable_sha256", Json.null);
          ("roots", Json.array []);
          ("arguments", Json.array [ Json.string "check"; Json.null ]);
        ]);
  it "should detect a missing rejection and an unreported loss of acceptance"
    (fun () ->
      let refuse expected rows =
        snapshot rows (fun directory ->
            raises ~expected
              ~matches:(function
                | Corpus.Comparison.Invalid message -> message = expected
                | _ -> false)
              (fun () ->
                ignore (Corpus.Comparison.snapshot ~fixture:"example" directory)))
      in
      let without_b = List.remove_assoc "src/B.agda" baseline in
      refuse "inconsistent count for total" without_b;
      refuse "invalid source path src/B.txt"
        (("src/B.txt", Rejected) :: without_b);
      refuse "invalid source path src/B.lagda.md"
        (("src/B.lagda.md", Rejected) :: without_b);
      refuse "inconsistent count for accepted"
        (("src/A.agda", Rejected) :: List.remove_assoc "src/A.agda" baseline))
