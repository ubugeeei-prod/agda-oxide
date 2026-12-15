let describe, assert_eq, require = Test.(describe, assert_eq, require)

let () =
  describe "proof stamp" @@ fun it ->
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
            (Proof_stamp.invocation ~agda:"agda" "lib/x/x.agda");
          Exec.make_directories Proof_stamp.prelude;
          Exec.write_file Proof_stamp.prelude_source "";
          assert_eq
            ~expected:[ "lib/x"; Proof_stamp.prelude ]
            (Proof_stamp.includes "lib/x/x.agda");
          assert_eq ~expected:[ Proof_stamp.prelude ]
            (Proof_stamp.includes Proof_stamp.prelude_source)));
  it "should track unifier inputs for the evaluator level specifications"
    (fun () ->
      workspace (fun () ->
          let evaluator = "agda-oxide/semantics/core/eval" in
          let unifier = "agda-oxide/semantics/core/unify" in
          let levels = evaluator ^ "/eval_levels.agda"
          and umbrella = evaluator ^ "/eval.agda"
          and fields = evaluator ^ "/eval_fields.agda"
          and proof = unifier ^ "/unify_level_order.agda" in
          assert_eq ~expected:[ evaluator; unifier ]
            (Proof_stamp.includes levels);
          assert_eq ~expected:[ evaluator; unifier ]
            (Proof_stamp.includes umbrella);
          assert_eq ~expected:[ evaluator ] (Proof_stamp.includes fields);
          assert_eq
            ~expected:[ [ levels; proof; fields ] ]
            (Proof_stamp.groups [ levels; proof; fields ]);
          Exec.make_directories evaluator;
          Exec.make_directories unifier;
          Exec.write_file levels "levels";
          Exec.write_file proof "first";
          let list directory =
            Sys.readdir directory |> Array.to_list |> List.sort String.compare
            |> List.map (Filename.concat directory)
          in
          let before = Proof_stamp.observe ~list in
          let previous = Proof_stamp.inputs before levels in
          Exec.write_file proof "second";
          assert_eq ~expected:previous (Proof_stamp.inputs before levels);
          require
            (Proof_stamp.inputs (Proof_stamp.observe ~list) levels <> previous)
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
            "--library-file=" ^ Proof_stamp.libraries_file;
            "--library=ag2o-data";
            "--ignore-interfaces";
            "--double-check";
            "lib/agda/data/List.agda";
          ]
        (Proof_stamp.invocation ~libraries ~agda:"agda"
           "lib/agda/data/List.agda");
      assert_eq
        ~expected:[ "lib/agda/data"; "lib/agda/base" ]
        (Proof_stamp.includes ~libraries "lib/agda/data/List.agda"));
  it "should group specifications by directory, largest group first" (fun () ->
      assert_eq
        ~expected:[ [ "b/1.agda"; "b/2.agda" ]; [ "a/1.agda" ] ]
        (Proof_stamp.groups [ "b/1.agda"; "a/1.agda"; "b/2.agda" ]);
      assert_eq ~expected:[] (Proof_stamp.groups []));
  it "should change the stamp with the checker, the arguments, or an input"
    (fun () ->
      let key =
        Proof_stamp.key ~checker:"agda" [ "a.agda" ] [ "a.agda"; "0" ]
      in
      assert_eq ~expected:key
        (Proof_stamp.key ~checker:"agda" [ "a.agda" ] [ "a.agda"; "0" ]);
      List.iter
        (fun other -> require (other <> key) "a changed input kept the stamp")
        [
          Proof_stamp.key ~checker:"agda2" [ "a.agda" ] [ "a.agda"; "0" ];
          Proof_stamp.key ~checker:"agda" [ "b.agda" ] [ "a.agda"; "0" ];
          Proof_stamp.key ~checker:"agda" [ "a.agda" ] [ "a.agda"; "1" ];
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
          let before = Proof_stamp.observe ~list in
          let first = Proof_stamp.inputs before "lib/x/x.agda" in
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
          assert_eq ~expected:first (Proof_stamp.inputs before "lib/x/x.agda");
          require
            (Proof_stamp.inputs (Proof_stamp.observe ~list) "lib/x/x.agda"
            <> first)
            "a new observation missed an edit"));
  it "should resolve the checker or name the missing program" (fun () ->
      assert_eq
        ~expected:(Error "Agda executable not found: no-such-agda-binary")
        (Proof_stamp.checker "no-such-agda-binary");
      require
        (Result.is_ok (Proof_stamp.checker "/bin/sh"))
        "an absolute checker path was not resolved")
