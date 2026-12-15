let describe, assert_eq, require = Test.(describe, assert_eq, require)

let () =
  describe "proof stamp" @@ fun it ->
  let module Stamp = Proof_stamp in
  let workspace action =
    Exec.with_directory (fun root -> Exec.in_directory root action)
  in
  it "should check a specification with its directory and the prelude"
    (fun () ->
      workspace (fun () ->
          assert_eq
            ~expected:
              [
                "agda";
                "--no-libraries";
                "--ignore-interfaces";
                "--safe";
                "--without-K";
                "--double-check";
                "-i";
                "lib/x";
                "lib/x/x.agda";
              ]
            (Stamp.invocation ~agda:"agda" "lib/x/x.agda");
          Exec.make_directories Stamp.prelude;
          Exec.write_file Stamp.prelude_source "";
          assert_eq ~expected:[ "lib/x"; Stamp.prelude ]
            (Stamp.includes "lib/x/x.agda");
          assert_eq ~expected:[ Stamp.prelude ]
            (Stamp.includes Stamp.prelude_source)));
  it "should track unifier inputs for the evaluator level specifications"
    (fun () ->
      workspace (fun () ->
          let evaluator = "agda-oxide/semantics/core/eval" in
          let unifier = "agda-oxide/semantics/core/unify" in
          let levels = evaluator ^ "/eval_levels.agda"
          and umbrella = evaluator ^ "/eval.agda"
          and fields = evaluator ^ "/eval_fields.agda"
          and proof = unifier ^ "/unify_level_order.agda" in
          assert_eq ~expected:[ evaluator; unifier ] (Stamp.includes levels);
          assert_eq ~expected:[ evaluator; unifier ] (Stamp.includes umbrella);
          assert_eq ~expected:[ evaluator ] (Stamp.includes fields);
          assert_eq
            ~expected:[ [ levels; proof; fields ] ]
            (Stamp.groups [ levels; proof; fields ]);
          Exec.make_directories evaluator;
          Exec.make_directories unifier;
          Exec.write_file levels "levels";
          Exec.write_file proof "first";
          let list directory =
            Sys.readdir directory |> Array.to_list |> List.sort String.compare
            |> List.map (Filename.concat directory)
          in
          let before = Stamp.observe ~list in
          let previous = Stamp.inputs before levels in
          Exec.write_file proof "second";
          assert_eq ~expected:previous (Stamp.inputs before levels);
          require
            (Stamp.inputs (Stamp.observe ~list) levels <> previous)
            "editing an imported proof did not invalidate the evaluator stamp"));
  it "should check a library module as part of its library" (fun () ->
      let library ?(depends = []) base =
        match
          Agda_library.parse ~directory:("lib/agda/" ^ base)
            (Printf.sprintf "name: ag2o-%s\ninclude: .\nflags: --safe\n%s" base
               (if depends = [] then ""
                else "depend: " ^ String.concat " " depends ^ "\n"))
        with
        | Ok library -> library
        | Error message -> Test.fail message
      in
      let libraries =
        match
          Agda_library.closure
            [ library "base"; library ~depends:[ "ag2o-base" ] "data" ]
        with
        | Ok resolved -> resolved
        | Error message -> Test.fail message
      in
      assert_eq
        ~expected:
          [
            "agda";
            "--library-file=" ^ Stamp.libraries_file;
            "--library=ag2o-data";
            "--ignore-interfaces";
            "--double-check";
            "lib/agda/data/List.agda";
          ]
        (Stamp.invocation ~libraries ~agda:"agda" "lib/agda/data/List.agda");
      assert_eq
        ~expected:[ "lib/agda/data"; "lib/agda/base" ]
        (Stamp.includes ~libraries "lib/agda/data/List.agda"));
  it "should group specifications by directory, largest group first" (fun () ->
      assert_eq
        ~expected:[ [ "b/1.agda"; "b/2.agda" ]; [ "a/1.agda" ] ]
        (Stamp.groups [ "b/1.agda"; "a/1.agda"; "b/2.agda" ]);
      assert_eq ~expected:[] (Stamp.groups []));
  it "should change the stamp with the checker, the arguments, or an input"
    (fun () ->
      let key = Stamp.key ~checker:"agda" [ "a.agda" ] [ "a.agda"; "0" ] in
      assert_eq ~expected:key
        (Stamp.key ~checker:"agda" [ "a.agda" ] [ "a.agda"; "0" ]);
      List.iter
        (fun other -> require (other <> key) "a changed input kept the stamp")
        [
          Stamp.key ~checker:"agda2" [ "a.agda" ] [ "a.agda"; "0" ];
          Stamp.key ~checker:"agda" [ "b.agda" ] [ "a.agda"; "0" ];
          Stamp.key ~checker:"agda" [ "a.agda" ] [ "a.agda"; "1" ];
        ]);
  it "should read each directory once per observation" (fun () ->
      workspace (fun () ->
          Exec.make_directories "lib/x";
          Exec.write_file "lib/x/x.agda" "first";
          Exec.write_file "lib/x/x.agda-lib" "name: x";
          Exec.write_file "lib/x/notes.md" "ignored";
          let list directory =
            Sys.readdir directory |> Array.to_list |> List.sort String.compare
            |> List.map (Filename.concat directory)
          in
          let before = Stamp.observe ~list in
          let first = Stamp.inputs before "lib/x/x.agda" in
          assert_eq
            ~expected:
              [
                "lib/x/x.agda";
                Digest.to_hex (Digest.string "first");
                "lib/x/x.agda-lib";
                Digest.to_hex (Digest.string "name: x");
              ]
            first;
          Exec.write_file "lib/x/x.agda" "second";
          assert_eq ~expected:first (Stamp.inputs before "lib/x/x.agda");
          require
            (Stamp.inputs (Stamp.observe ~list) "lib/x/x.agda" <> first)
            "a new observation missed an edit"));
  it "should resolve the checker or name the missing program" (fun () ->
      assert_eq
        ~expected:(Error "Agda executable not found: no-such-agda-binary")
        (Stamp.checker "no-such-agda-binary");
      require
        (Result.is_ok (Stamp.checker "/bin/sh"))
        "an absolute checker path was not resolved")
