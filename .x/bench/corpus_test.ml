let describe, require, equal_int = Test.(describe, require, equal_int)
let equal_string, raises, fail = Test.(equal_string, raises, fail)
let self = Exec.absolute Sys.executable_name

let mock_checker () =
  let name = Filename.basename Sys.argv.(0) in
  if name = "checker" || name = "changed" then
    let file = Sys.argv.(Array.length Sys.argv - 1) in
    match Filename.basename file with
    | "B.agda" when name = "changed" ->
        Printf.eprintf "%s:1:1: warning: [EmptyWhere] Empty where block\n" file;
        Printf.printf "checked %s (1 definitions)\n" file;
        exit 0
    | _ when name = "changed" -> exit 1
    | "A.agda" when Array.mem "--no-libraries" Sys.argv ->
        Printf.eprintf "%s:1:1: typing: needs its library\n" file;
        exit 1
    | "A.agda" ->
        Printf.eprintf "%s:1:1: warning: [EmptyWhere] Empty where block\n" file;
        Printf.printf "checked %s (1 definitions)\n" file;
        exit 0
    | "B.agda" | "Notes.lagda.md" | "Book.lagda.tex" ->
        Printf.eprintf "%s:1:1: typing: rejected\n" file;
        exit 1
    | "Truncated.agda" | "Main.lagda" ->
        Printf.printf "checked %s (" file;
        exit 0
    | "CreateLibrary.agda" ->
        let library =
          Filename.concat (Filename.dirname file) "local.agda-lib"
        in
        Out_channel.with_open_bin library (fun channel ->
            output_string channel "name: local\n");
        Printf.printf "checked %s (1 definitions)\n" file;
        exit 0
    | _ ->
        Printf.eprintf "%s: internal failure\n" file;
        exit 70

let () =
  mock_checker ();
  describe "corpus" @@ fun it ->
  it "should select each requested package once in manifest order" (fun () ->
      let manifest =
        In_channel.with_open_bin "../fixtures/manifest.json"
          In_channel.input_all
        |> Manifest.parse |> Result.get_ok
      in
      let selected =
        Corpus.select manifest [ "cubical"; "standard_library"; "cubical" ]
      in
      Test.assert_eq
        ~expected:[ "standard_library"; "cubical" ]
        (List.map (fun (fixture : Manifest.fixture) -> fixture.name) selected));
  it "should honor the manifest rewriting flag with either library policy"
    (fun () ->
      let manifest =
        In_channel.with_open_bin "../fixtures/manifest.json"
          In_channel.input_all
        |> Manifest.parse |> Result.get_ok
      in
      let fixture name = List.hd (Corpus.select manifest [ name ]) in
      let arguments ~libraries name =
        Corpus.checker_arguments ~libraries (fixture name)
      in
      Test.assert_eq
        ~expected:
          [
            "check";
            "--diagnostics";
            "compact";
            "--rewriting";
            "--include";
            ".x/fixtures/git/cart_cube/agda";
          ]
        (arguments ~libraries:true "cart_cube");
      let explicit = arguments ~libraries:false "hott_agda" in
      require
        (List.mem "--no-libraries" explicit && List.mem "--rewriting" explicit)
        "lost an explicit root option";
      require
        (not (List.mem "--without-K" explicit))
        "forwarded an unsupported flag";
      require
        (not
           (List.mem "--rewriting" (arguments ~libraries:true "type_topology")))
        "enabled rewriting for a project with --no-rewriting");
  (* Fixture repositories and their reports, for the cases below. *)
  let write path content =
    Out_channel.with_open_bin path (fun channel ->
        output_string channel content)
  in
  let read path =
    In_channel.with_open_bin path In_channel.input_all |> Json.parse
  in
  let field name object_ = Option.get (Json.member object_ name) in
  let integer name object_ = Option.get (Json.integer (field name object_)) in
  let text name object_ =
    match field name object_ with
    | Json.String value -> value
    | _ -> fail ("expected string for " ^ name)
  in
  let command arguments =
    let result = Exec.run arguments in
    require (result.status = Exec.Exited 0) (result.stdout ^ result.stderr);
    String.trim result.stdout
  in
  let with_fixture ?(root = "src") ?(extensions = "") sources action =
    Exec.with_directory (fun directory ->
        Exec.in_directory directory (fun () ->
            let git args =
              command ("git" :: "-c" :: "core.hooksPath=/dev/null" :: args)
            in
            let commit command =
              ignore
                (command
                   [
                     "-c";
                     "user.email=fixture@example.invalid";
                     "-c";
                     "user.name=Fixture";
                     "-c";
                     "maintenance.auto=false";
                     "commit";
                     "--no-gpg-sign";
                     "--no-verify";
                     "-qm";
                     "fixture";
                   ])
            in
            let path = ".x/fixtures/git/example" in
            List.iter
              (fun path -> Unix.mkdir path 0o700)
              [ ".x"; ".x/fixtures"; ".x/fixtures/git"; path; path ^ "/src" ];
            ignore (git [ "init"; "-q"; "--template=" ]);
            let fixture args = git ([ "-C"; path ] @ args) in
            ignore (fixture [ "init"; "-q"; "--template=" ]);
            List.iter
              (fun name -> write (Filename.concat path name) "")
              ("outside.agda" :: "src/input.txt" :: sources);
            ignore (fixture [ "add"; "." ]);
            commit fixture;
            let revision = fixture [ "rev-parse"; "HEAD" ] in
            ignore
              (git
                 [
                   "update-index";
                   "--add";
                   "--cacheinfo";
                   "160000," ^ revision ^ "," ^ path;
                 ]);
            let document =
              Printf.sprintf
                {|{"schema":1,"fixtures":[{"name":"example","path":"%s","release":"test","revision":"%s","oracle_version":"2.8.0","notices":{"LICENSE":"none"},"entrypoints":[],"flags":[],"coverage_roots":["%s"],"include":["%s/src"]%s}]}|}
                path revision root path extensions
            in
            write ".x/fixtures/manifest.json" document;
            ignore (git [ "add"; ".x/fixtures/manifest.json" ]);
            commit git;
            let executable = Filename.concat directory "checker" in
            Unix.symlink self executable;
            action executable revision path))
  in
  it "should collect only opted-in literate files throughout a checkout"
    (fun () ->
      let extensions =
        {|,"coverage_extensions":[".lagda",".lagda.md",".lagda.tex"]|}
      in
      with_fixture ~root:"." ~extensions
        [
          "src/A.agda";
          "Main.lagda";
          "Notes.lagda.md";
          "src/Book.lagda.tex";
          "src/Notes.md";
          "src/Book.lagda.tex.bak";
        ] (fun executable _ path ->
          raises ~expected:"incomplete checker summary"
            ~matches:(function
              | Failure message -> message = "1 incomplete checks" | _ -> false)
            (fun () ->
              Corpus.run ~jobs:1 ~names:[] ~output:(Some "results") executable);
          let snapshot =
            Corpus.Comparison.snapshot ~fixture:"example" "results"
          in
          Test.assert_eq
            ~expected:
              [
                (path ^ "/Main.lagda", Corpus.Process_failure);
                (path ^ "/Notes.lagda.md", Corpus.Rejected);
                (path ^ "/src/Book.lagda.tex", Corpus.Rejected);
              ]
            (Corpus.Comparison.Files.bindings snapshot.files)));
  it "should reject an unknown fixture even before a valid selection" (fun () ->
      with_fixture [ "src/A.agda" ] (fun executable _ _ ->
          raises ~expected:"unknown fixture"
            ~matches:(function
              | Arg.Bad "unknown fixture: missing" -> true | _ -> false)
            (fun () ->
              Corpus.collect_main executable
                [
                  "--fixture";
                  "missing";
                  "--fixture";
                  "example";
                  "--output";
                  "bad";
                ]);
          require (not (Sys.file_exists "bad")) "wrote a partial snapshot"));
  it "should report tracked sources in order and refuse modified inputs"
    (fun () ->
      with_fixture [ "src/B.agda"; "src/A.agda"; "src/Notes.lagda.md" ]
        (fun executable revision path ->
          Corpus.run ~jobs:2 ~names:[ "example" ] ~output:(Some "results")
            executable;
          let report = read "results/results.json" in
          let summary = field "summary" report in
          equal_int ~expected:2 (integer "total" summary);
          equal_int ~expected:1 (integer "accepted" summary);
          equal_int ~expected:0 (integer "incomplete" summary);
          (match field "fixtures" report with
          | Json.Array [ fixture ] ->
              equal_string ~expected:revision (text "revision" fixture);
              equal_int ~expected:1 (integer "accepted_with_warnings" fixture)
          | _ -> fail "expected one fixture in snapshot");
          (match read "results/example.json" with
          | Json.Array [ accepted; rejected ] ->
              equal_string ~expected:(path ^ "/src/A.agda")
                (text "file" accepted);
              equal_string ~expected:"accepted" (text "outcome" accepted);
              require
                (field "accepted" accepted = Json.bool true
                && field "accepted" rejected = Json.bool false)
                "accepted is recorded apart from the outcome";
              (match field "warnings" accepted with
              | Json.Array [ Json.String warning ] ->
                  require
                    (String.ends_with ~suffix:"Empty where block" warning)
                    warning
              | _ -> fail "expected one warning");
              equal_string ~expected:(path ^ "/src/B.agda")
                (text "file" rejected);
              equal_string ~expected:"rejected" (text "outcome" rejected)
          | _ -> fail "expected two source outcomes");
          write (path ^ "/src/B.agda") "changed";
          raises ~expected:"modified fixture"
            ~matches:(function
              | Failure message -> Test.contains message "has changes"
              | _ -> false)
            (fun () ->
              Corpus.run ~jobs:2 ~names:[] ~output:(Some "dirty") executable);
          require (not (Sys.file_exists "dirty")) "dirty inputs left a snapshot"));
  it "should check without libraries only when asked" (fun () ->
      with_fixture [ "src/A.agda" ] (fun executable _ _ ->
          Corpus.run ~libraries:false ~jobs:1 ~names:[] ~output:(Some "results")
            executable;
          let summary = read "results/results.json" |> field "summary" in
          equal_int ~expected:0 (integer "accepted" summary)));
  it
    "should withhold the report if ignored library options appear during \
     checking" (fun () ->
      with_fixture [ "src/CreateLibrary.agda" ] (fun executable _ path ->
          let info = path ^ "/.git/info" in
          if not (Sys.file_exists info) then Unix.mkdir info 0o700;
          write (path ^ "/.git/info/exclude") "*.agda-lib\n";
          let refuse output =
            raises ~expected:"ignored library"
              ~matches:(function
                | Failure message -> Test.contains message "ignored Agda inputs"
                | _ -> false)
              (fun () ->
                Corpus.run ~jobs:1 ~names:[] ~output:(Some output) executable)
          in
          refuse "results";
          require (Sys.file_exists "results/example.json") "checker did not run";
          require
            (not (Sys.file_exists "results/results.json"))
            "published results for changed library inputs";
          refuse "retry";
          require (not (Sys.file_exists "retry")) "started with unpinned inputs";
          Corpus.run ~libraries:false ~jobs:1 ~names:[] ~output:(Some "bare")
            executable;
          let summary = read "bare/results.json" |> field "summary" in
          equal_int ~expected:1 (integer "accepted" summary)));
  it "should retain every row when a check is incomplete" (fun () ->
      with_fixture [ "src/A.agda"; "src/Crash.agda"; "src/Truncated.agda" ]
        (fun executable _ _ ->
          raises ~expected:"incomplete run"
            ~matches:(function
              | Failure message -> String.equal message "2 incomplete checks"
              | _ -> false)
            (fun () ->
              Corpus.run ~jobs:2 ~names:[] ~output:(Some "results") executable);
          let summary = read "results/results.json" |> field "summary" in
          equal_int ~expected:1 (integer "accepted" summary);
          equal_int ~expected:2 (integer "incomplete" summary);
          match read "results/example.json" with
          | Json.Array [ accepted; crash; truncated ] ->
              equal_string ~expected:"accepted" (text "outcome" accepted);
              equal_int ~expected:70 (integer "code" crash);
              equal_string ~expected:"internal" (text "outcome" crash);
              equal_int ~expected:0 (integer "code" truncated);
              equal_string ~expected:"process_failure"
                (text "outcome" truncated)
          | _ -> fail "expected all three rows"));
  it "should isolate agda2hs in a full snapshot and track resource outcomes"
    (fun () ->
      let comparison =
        Corpus.Comparison.compare_fixture ~fixture:"agda2hs"
          ~before:"history/2026_12_12_fixture_compatibility_5035c396/all"
          ~after:"history/2026_12_12_branch_coverage_f584101b/agda2hs"
      in
      equal_int ~expected:81 (integer "incomplete" (field "before" comparison));
      equal_int ~expected:0 (integer "incomplete" (field "after" comparison));
      match field "transitions" comparison with
      | Json.Array rows ->
          Test.assert_eq
            ~expected:
              [
                ("accepted", "accepted", 17);
                ("rejected", "accepted", 1);
                ("rejected", "rejected", 4);
                ("resource", "accepted", 28);
                ("resource", "rejected", 53);
              ]
            (List.map
               (fun row ->
                 (text "before" row, text "after" row, integer "count" row))
               rows)
      | _ -> fail "missing transitions");
  let comparison () =
    Corpus.Comparison.compare_fixture ~fixture:"example" ~before:"before"
      ~after:"after"
  in
  let refuses fragment =
    raises ~expected:fragment
      ~matches:(function
        | Failure message -> Test.contains message fragment | _ -> false)
      (fun () -> ignore (comparison ()))
  in
  it "should identify offsetting verdicts and completed checks by file"
    (fun () ->
      with_fixture [ "src/A.agda"; "src/B.agda"; "src/Crash.agda" ]
        (fun executable _ path ->
          let collect directory executable =
            Corpus.run ~jobs:1 ~names:[] ~output:(Some directory) executable
          in
          raises ~expected:"incomplete baseline"
            ~matches:(function
              | Failure message -> String.equal message "1 incomplete checks"
              | _ -> false)
            (fun () -> collect "before" executable);
          let changed =
            Filename.concat (Filename.dirname executable) "changed"
          in
          Unix.symlink self changed;
          collect "after" changed;
          let comparison = comparison () in
          equal_int ~expected:1 (integer "accepted" (field "before" comparison));
          equal_int ~expected:1 (integer "accepted" (field "after" comparison));
          equal_int ~expected:1
            (integer "incomplete" (field "before" comparison));
          equal_int ~expected:0
            (integer "incomplete" (field "after" comparison));
          let transition row = (text "before" row, text "after" row) in
          let expected =
            [
              ("accepted", "rejected");
              ("rejected", "accepted");
              ("internal", "rejected");
            ]
          in
          match
            (field "changes" comparison, field "transitions" comparison)
          with
          | Json.Array changes, Json.Array totals ->
              Test.assert_eq ~expected (List.map transition changes);
              Test.assert_eq ~expected (List.map transition totals);
              Test.assert_eq ~expected:[ 1; 1; 1 ]
                (List.map (integer "count") totals);
              Test.assert_eq
                ~expected:
                  (List.map
                     (fun name -> path ^ "/src/" ^ name)
                     [ "A.agda"; "B.agda"; "Crash.agda" ])
                (List.map (text "file") changes)
          | _ -> fail "expected per-file changes and transition counts"));
  it "should refuse a comparison with different checking options" (fun () ->
      with_fixture [ "src/A.agda" ] (fun executable _ _ ->
          Corpus.run ~jobs:1 ~names:[] ~output:(Some "before") executable;
          Corpus.run ~jobs:1 ~names:[] ~libraries:false ~output:(Some "after")
            executable;
          refuses "different corpus inputs: arguments"));
  let update key f = function
    | Json.Object fields ->
        Json.object_
          (List.map
             (fun (name, value) ->
               (name, if name = key then f value else value))
             fields)
    | _ -> fail "expected a report object"
  in
  let only_entry f = function
    | Json.Array [ entry ] -> Json.array [ f entry ]
    | _ -> fail "expected one fixture"
  in
  it "should reject a stale outcome file even when all counts agree" (fun () ->
      with_fixture [ "src/A.agda"; "src/B.agda" ] (fun executable _ _ ->
          let changed =
            Filename.concat (Filename.dirname executable) "changed"
          in
          Unix.symlink self changed;
          Corpus.run ~jobs:1 ~names:[] ~output:(Some "before") executable;
          Corpus.run ~jobs:1 ~names:[] ~output:(Some "after") changed;
          ignore (comparison ());
          write "after/example.json"
            (In_channel.with_open_bin "before/example.json" In_channel.input_all);
          refuses "outcome digest mismatch"));
  it "should check checkout revisions and accepted warning counts" (fun () ->
      with_fixture [ "src/A.agda" ] (fun executable _ _ ->
          Corpus.run ~jobs:1 ~names:[] ~output:(Some "before") executable;
          Unix.mkdir "after" 0o700;
          write "after/example.json"
            (In_channel.with_open_bin "before/example.json" In_channel.input_all);
          let revise key name value =
            read "before/results.json"
            |> update key (only_entry (update name (fun _ -> value)))
            |> Json.render |> write "after/results.json"
          in
          revise "input_checkouts" "revision" (Json.string (String.make 40 'a'));
          refuses "inconsistent checkout revision";
          revise "fixtures" "accepted_with_warnings" (Json.int 0);
          refuses "inconsistent count for accepted_with_warnings"));
  it "should refuse a summary that hides an incomplete check" (fun () ->
      with_fixture [ "src/A.agda"; "src/Crash.agda" ] (fun executable _ _ ->
          raises ~expected:"incomplete run"
            ~matches:(function
              | Failure message -> String.equal message "1 incomplete checks"
              | _ -> false)
            (fun () ->
              Corpus.run ~jobs:1 ~names:[] ~output:(Some "before") executable);
          Unix.mkdir "after" 0o700;
          write "after/example.json"
            (In_channel.with_open_bin "before/example.json" In_channel.input_all);
          read "before/results.json"
          |> update "summary" (update "incomplete" (fun _ -> Json.int 0))
          |> Json.render |> write "after/results.json";
          refuses "inconsistent summary count for incomplete"));
  it "should compare shared checkout pins without requiring unrelated inputs"
    (fun () ->
      with_fixture [ "src/A.agda" ] (fun executable _ _ ->
          Corpus.run ~jobs:1 ~names:[] ~output:(Some "before") executable;
          Unix.mkdir "after" 0o700;
          write "after/example.json"
            (In_channel.with_open_bin "before/example.json" In_channel.input_all);
          let original = read "before/results.json" in
          let pin name digit =
            Json.object_
              [
                ("name", Json.string name);
                ("revision", Json.string (String.make 40 digit));
              ]
          in
          let set directory extras =
            original
            |> update "input_checkouts" (function
                 | Json.Array current -> Json.array (extras @ current)
                 | _ -> fail "expected checkout pins")
            |> Json.render
            |> write (directory ^ "/results.json")
          in
          let shared = pin "dependency" 'b' in
          set "before" [ shared; pin "unrelated" 'c' ];
          set "after" [ shared ];
          Test.assert_eq ~expected:(Json.array [])
            (field "changes" (comparison ()));
          set "after" [ pin "dependency" 'd' ];
          refuses "different corpus checkout: dependency";
          set "after" [ shared; shared ];
          refuses "duplicate checkout dependency"));
  it "should verify legacy row identity and counts independently of file order"
    (fun () ->
      with_fixture [ "src/A.agda"; "src/B.agda" ] (fun executable _ _ ->
          Corpus.run ~jobs:1 ~names:[] ~output:(Some "before") executable;
          Unix.mkdir "after" 0o700;
          let legacy = function
            | Json.Object fields ->
                Json.object_ (List.remove_assoc "outcomes_sha256" fields)
            | _ -> fail "expected a fixture"
          in
          read "before/results.json"
          |> update "fixtures" (only_entry legacy)
          |> Json.render |> write "after/results.json";
          let replace rows =
            write "after/example.json" (Json.render (Json.array rows))
          in
          match read "before/example.json" with
          | Json.Array [ a; b ] ->
              replace [ b; a ];
              Test.assert_eq ~expected:(Json.array [])
                (field "changes" (comparison ()));
              replace [ a; a ];
              refuses "duplicate source";
              replace [ a ];
              refuses "inconsistent count for total";
              replace [ a; Corpus.row "other.agda" Rejected None "" "" ];
              refuses "different corpus sources";
              replace [ a; Corpus.row "other.agda" Accepted None "" "" ];
              refuses "inconsistent count for accepted";
              let row outcome =
                Json.parse
                  (Printf.sprintf
                     {|{"file":"other.agda","outcome":%S,"accepted":false}|}
                     outcome)
              in
              replace [ a; row "accepted" ];
              refuses "inconsistent acceptance";
              replace [ a; row "missing" ];
              refuses "unknown outcome"
          | _ -> fail "expected two results"))
