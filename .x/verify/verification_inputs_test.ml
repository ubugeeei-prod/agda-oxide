let require, equal_string, contains = Test.(require, equal_string, contains)
let self = Exec.absolute Sys.executable_name

let run_with_exit checker ?environment code arguments =
  let result = Exec.run ?environment (checker :: arguments) in
  require
    (result.status = Exec.Exited code)
    (Printf.sprintf "expected exit %d: %s%s" code result.stdout result.stderr);
  result

let environment ?(proof_jobs = 2) directory mode =
  Exec.environment_with
    [
      ("PATH", Some directory);
      ("AGX_VERIFY_MOCK", Some mode);
      ("AGX_VERIFY_TRACE", Some (Filename.concat directory "trace.log"));
      ("AGX_PROOF_JOBS", Some (string_of_int proof_jobs));
    ]

let with_specifications ?(additional = []) action =
  Exec.with_directory (fun directory ->
      Exec.in_directory directory (fun () ->
          List.iter
            (fun path -> Unix.mkdir path 0o700)
            [ "agda-oxide"; "agda-oxide/syntax"; "agda-oxide/syntax/lex"; ".x" ];
          let write path text =
            Out_channel.with_open_bin path (fun channel ->
                output_string channel text)
          in
          List.iter
            (fun base ->
              write (base ^ ".ml") "";
              write (base ^ "_test.ml") "";
              write (base ^ ".agda") "{-# OPTIONS --safe --without-K #-}\n")
            ([ "agda-oxide/syntax/lex/lex"; ".x/x" ] @ additional);
          action directory))

let register checker it =
  let run_with_exit = run_with_exit checker in
  it "should self-check safe specifications with every evaluator" (fun () ->
      with_specifications (fun _ ->
          Unix.mkdir "lib" 0o700;
          let rules = (run_with_exit 0 [ "check-rules" ]).stdout in
          List.iter
            (fun path -> require (contains rules path) ("missing " ^ path))
            [ "../.x/x.agda"; "../agda-oxide/syntax/lex/lex.agda" ];
          List.iter
            (fun mode ->
              let check =
                "%{exe:../agda-oxide/bin/ag2o.exe} check --safe --eval-mode "
                ^ mode ^ " %{sources}"
              in
              require (contains rules check) ("missing " ^ check))
            [ "reference"; "cached"; "native"; "projection" ]));
  it "should ensure that proof discovery includes the processor" (fun () ->
      with_specifications (fun directory ->
          let agda = Filename.concat directory "agda" in
          Unix.symlink self agda;
          ignore
            (run_with_exit
               ~environment:(environment directory "allowed")
               0
               [ "proofs"; "--agda"; agda ]);
          let invoked =
            In_channel.with_open_bin
              (Filename.concat directory "trace.log")
              In_channel.input_all
          in
          equal_string ~expected:".x/x.agda\nagda-oxide/syntax/lex/lex.agda"
            (String.split_on_char '\n' invoked
            |> List.filter (fun path -> Filename.check_suffix path ".agda")
            |> List.sort String.compare |> String.concat "\n")));
  it "should check sibling proofs and invalidate their transitive importers"
    (fun () ->
      with_specifications (fun directory ->
          let agda = Filename.concat directory "agda" in
          Unix.symlink self agda;
          let trace = Filename.concat directory "trace.log" in
          let lex = "agda-oxide/syntax/lex/" in
          let write name body =
            Exec.write_file
              (lex ^ name ^ ".agda")
              ("{-# OPTIONS --safe --without-K #-}\nmodule " ^ name ^ " where\n"
             ^ body)
          in
          write "lex" "import tokens\n";
          write "tokens" "import positions\n";
          write "positions" "";
          let checked () =
            ignore
              (run_with_exit
                 ~environment:(environment ~proof_jobs:1 directory "allowed")
                 0
                 [ "proofs"; "--agda"; agda ]);
            if not (Sys.file_exists trace) then []
            else
              let paths =
                In_channel.with_open_bin trace In_channel.input_lines
              in
              Sys.remove trace;
              List.filter (fun path -> Filename.check_suffix path ".agda") paths
              |> List.sort String.compare
          in
          let group =
            List.map (( ^ ) lex) [ "lex.agda"; "positions.agda"; "tokens.agda" ]
          in
          Test.assert_eq ~expected:(".x/x.agda" :: group) (checked ());
          Test.assert_eq ~expected:[] (checked ());
          write "positions" "-- edited\n";
          Test.assert_eq ~expected:group (checked ())));
  it "should keep safe sibling proofs separate from required proofs and tests"
    (fun () ->
      with_specifications (fun directory ->
          let agda = Filename.concat directory "agda" in
          Unix.symlink self agda;
          let rejected message =
            let result = run_with_exit 1 [ "proofs"; "--agda"; agda ] in
            require (contains result.stderr message) result.stderr
          in
          Exec.write_file ".x/helper.agda" "module helper where\n";
          rejected "specification does not declare --safe: .x/helper.agda";
          Exec.write_file ".x/helper.agda"
            "{-# OPTIONS --safe --without-K #-}\n";
          Sys.remove ".x/x_test.ml";
          rejected "missing module tests: .x/x.ml";
          Sys.remove ".x/x.agda";
          rejected "missing colocated proof: .x/x.ml"));
  it "should check proof directories concurrently" (fun () ->
      with_specifications (fun directory ->
          let agda = Filename.concat directory "agda" in
          Unix.symlink self agda;
          let result =
            run_with_exit
              ~environment:(environment directory "proof_parallel")
              0
              [ "proofs"; "--agda"; agda ]
          in
          require
            (contains result.stdout "2 safe specifications")
            "the summary did not report both completed proofs"));
  it "should finish a proof directory before admitting another" (fun () ->
      with_specifications ~additional:[ "agda-oxide/syntax/lex/lex_sibling" ]
        (fun directory ->
          let agda = Filename.concat directory "agda" in
          Unix.symlink self agda;
          ignore
            (run_with_exit
               ~environment:(environment ~proof_jobs:1 directory "allowed")
               0
               [ "proofs"; "--no-cache"; "--agda"; agda ]);
          let paths =
            In_channel.with_open_bin
              (Filename.concat directory "trace.log")
              In_channel.input_lines
            |> List.filter (fun path -> Filename.check_suffix path ".agda")
          in
          Test.assert_eq
            ~expected:
              [
                "agda-oxide/syntax/lex/lex.agda";
                "agda-oxide/syntax/lex/lex_sibling.agda";
                ".x/x.agda";
              ]
            paths));
  it "should reuse unchanged proofs and recheck an edited directory" (fun () ->
      with_specifications (fun directory ->
          let agda = Filename.concat directory "agda" in
          Unix.symlink self agda;
          let trace = Filename.concat directory "trace.log" in
          let checked () =
            let paths =
              if Sys.file_exists trace then
                In_channel.with_open_bin trace In_channel.input_all
                |> String.split_on_char '\n'
                |> List.filter (fun path -> Filename.check_suffix path ".agda")
              else []
            in
            if Sys.file_exists trace then Sys.remove trace;
            List.sort String.compare paths
          in
          let proofs flags =
            run_with_exit
              ~environment:(environment directory "allowed")
              0
              ([ "proofs"; "--agda"; agda ] @ flags)
          in
          let both = [ ".x/x.agda"; "agda-oxide/syntax/lex/lex.agda" ] in
          ignore (proofs [ "--no-cache" ]);
          let arguments =
            In_channel.with_open_bin trace In_channel.input_lines
          in
          List.iter
            (fun flag ->
              let flags = List.filter (String.equal flag) arguments in
              Test.assert_eq ~expected:[ flag; flag ] flags)
            [
              "--no-libraries";
              "--ignore-interfaces";
              "--safe";
              "--without-K";
              "--double-check";
            ];
          require (checked () = both) "uncached proofs did not run";
          ignore (proofs []);
          require
            (checked () = both)
            "the uncached run left reusable proof results";
          let result = proofs [] in
          require (checked () = []) "an unchanged proof was checked again";
          require
            (contains result.stdout "2 safe specifications · 2 unchanged")
            "the summary did not report the reused proofs";
          ignore (proofs [ "--full"; "--no-cache" ]);
          require (checked () = both) "forced proofs reused cached results";
          Out_channel.with_open_bin "agda-oxide/syntax/lex/lex.agda"
            (fun channel ->
              output_string channel
                "{-# OPTIONS --safe --without-K #-}\n-- edited\n");
          ignore (proofs []);
          require
            (checked () = [ "agda-oxide/syntax/lex/lex.agda" ])
            "only the edited directory should be checked again"));
  it "should check the proof prelude and cover it in every stamp" (fun () ->
      with_specifications (fun directory ->
          let prelude = "lib/proof_prelude/proof_prelude.agda" in
          let write text =
            Out_channel.with_open_bin prelude (fun channel ->
                output_string channel text)
          in
          Unix.mkdir "lib" 0o700;
          Unix.mkdir "lib/proof_prelude" 0o700;
          write "{-# OPTIONS --safe --without-K #-}\n";
          let rules = (run_with_exit 0 [ "check-rules" ]).stdout in
          require (contains rules ("../" ^ prelude)) "missing prelude source";
          require
            (contains rules
               "check --safe --include lib/proof_prelude --eval-mode reference")
            "missing prelude include";
          let agda = Filename.concat directory "agda" in
          Unix.symlink self agda;
          let trace = Filename.concat directory "trace.log" in
          let arguments () =
            let lines = In_channel.with_open_bin trace In_channel.input_lines in
            Sys.remove trace;
            lines
          in
          let proofs () =
            ignore
              (run_with_exit
                 ~environment:(environment directory "allowed")
                 0
                 [ "proofs"; "--agda"; agda ])
          in
          let sources lines =
            List.filter (fun line -> Filename.check_suffix line ".agda") lines
            |> List.sort String.compare
          in
          let all =
            [ ".x/x.agda"; "agda-oxide/syntax/lex/lex.agda"; prelude ]
          in
          proofs ();
          let first = arguments () in
          Test.assert_eq ~expected:all (sources first);
          (* Each of the three checks reads the prelude directory. *)
          Test.equal_int ~expected:3
            (List.length (List.filter (String.equal "lib/proof_prelude") first));
          proofs ();
          require
            (not (Sys.file_exists trace))
            "an unchanged proof was checked again";
          write "{-# OPTIONS --safe --without-K #-}\n-- edited\n";
          proofs ();
          Test.assert_eq ~expected:all (sources (arguments ()))));
  it "should check every Agda library module with both checkers" (fun () ->
      with_specifications (fun directory ->
          let write path text =
            Out_channel.with_open_bin path (fun channel ->
                output_string channel text)
          in
          List.iter
            (fun path -> Unix.mkdir path 0o700)
            [
              "lib";
              "lib/agda";
              "lib/agda/prelude";
              "lib/agda/prelude/prelude";
              "lib/agda/markdown";
              "lib/agda/markdown/markdown";
            ];
          write "lib/agda/README.md" "";
          write "lib/agda/prelude/prelude.agda-lib"
            "name: ag2o-prelude\ninclude: .\nflags: --safe\n";
          write "lib/agda/markdown/markdown.agda-lib"
            "name: ag2o-markdown\n\
             depend: ag2o-prelude\n\
             include: .\n\
             flags: --safe\n";
          let prelude = "lib/agda/prelude/prelude/list.agda" in
          let markdown = "lib/agda/markdown/markdown/block.agda" in
          write prelude "module prelude.list where\n";
          write markdown "module markdown.block where\n";
          let rules = (run_with_exit 0 [ "check-rules" ]).stdout in
          List.iter
            (fun expected ->
              require (contains rules expected) ("missing " ^ expected))
            [
              "\"../" ^ markdown ^ "\"";
              "\"../lib/agda/markdown/markdown.agda-lib\"";
              "\"../lib/agda/prelude/prelude.agda-lib\"";
              "check --safe --include lib/agda/prelude --eval-mode projection";
            ];
          let agda = Filename.concat directory "agda" in
          Unix.symlink self agda;
          let trace = Filename.concat directory "trace.log" in
          let proofs () =
            run_with_exit
              ~environment:(environment directory "allowed")
              0
              [ "proofs"; "--agda"; agda ]
          in
          let result = proofs () in
          require
            (contains result.stdout "2 safe specifications · 2 library modules")
            result.stdout;
          let arguments =
            In_channel.with_open_bin trace In_channel.input_lines
          in
          Sys.remove trace;
          List.iter
            (fun expected ->
              require (List.mem expected arguments) ("missing " ^ expected))
            [
              markdown;
              prelude;
              "--library=ag2o-markdown";
              "--library=ag2o-prelude";
              "--library-file=.tools/check_cache/agda_libraries";
            ];
          equal_string
            ~expected:
              "lib/agda/markdown/markdown.agda-lib\n\
               lib/agda/prelude/prelude.agda-lib\n"
            (Exec.read_file ".tools/check_cache/agda_libraries");
          ignore (proofs ());
          require
            (not (Sys.file_exists trace))
            "an unchanged library module was checked again";
          (* Editing a dependency's library file checks its dependents
                 again. *)
          write "lib/agda/prelude/prelude.agda-lib"
            "name: ag2o-prelude\ninclude: .\nflags: --safe --without-K\n";
          ignore (proofs ());
          let checked =
            In_channel.with_open_bin trace In_channel.input_lines
            |> List.filter (fun line -> Filename.check_suffix line ".agda")
            |> List.sort String.compare
          in
          Test.assert_eq ~expected:[ markdown; prelude ] checked;
          write "lib/agda/markdown/markdown.agda-lib"
            "name: ag2o-markdown\ndepend: ag2o-missing\ninclude: .\n";
          let result = run_with_exit 1 [ "check-rules" ] in
          require
            (contains result.stderr "flags must contain --safe")
            result.stderr))
