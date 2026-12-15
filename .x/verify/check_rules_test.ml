let describe, assert_eq, require = Test.(describe, assert_eq, require)

let () =
  describe "check rules" @@ fun it ->
  let count text fragment =
    let length = String.length fragment in
    let rec go position found =
      if position + length > String.length text then found
      else
        go (position + 1)
          (if String.sub text position length = fragment then found + 1
           else found)
    in
    go 0 0
  in
  it "should check the specifications in every mode with the prelude" (fun () ->
      let text =
        Check_rules.self ~prelude:(Some "lib/proof_prelude")
          [
            "lib/proof_prelude/proof_prelude.agda";
            "lib/a/a.agda";
            "lib/a/b.agda";
          ]
      in
      require
        (String.starts_with
           ~prefix:
             "(rule (alias self)\n\
             \ (deps (sandbox always) (:sources\n\
             \  (glob_files \"../lib/proof_prelude/*.agda\")\n\
             \  (glob_files \"../lib/a/*.agda\")\n\
             \ )\n\
             \  \"../lib/proof_prelude/proof_prelude.agda\"\n\
             \  \"../lib/a/a.agda\"\n\
             \  \"../lib/a/b.agda\"\n\
             \ )\n"
           text)
        text;
      assert_eq ~expected:4
        (count text "--include lib/proof_prelude --eval-mode");
      assert_eq ~expected:0
        (count (Check_rules.self ~prelude:None [ "lib/a/a.agda" ]) "--include"));
  it "should expose the unifier proofs only to the evaluator batch" (fun () ->
      let evaluator = "agda-oxide/semantics/core/eval" in
      let unifier = "agda-oxide/semantics/core/unify" in
      let levels = evaluator ^ "/eval_levels.agda"
      and umbrella = evaluator ^ "/eval.agda"
      and fields = evaluator ^ "/eval_fields.agda"
      and proof = unifier ^ "/unify.agda" in
      let text =
        Check_rules.self ~prelude:None [ fields; umbrella; proof; levels ]
      in
      assert_eq ~expected:2 (count text "(rule (alias self)");
      assert_eq ~expected:4 (count text ("--include " ^ unifier ^ " "));
      assert_eq ~expected:2
        (count text ("(glob_files \"../" ^ unifier ^ "/*.agda\")"));
      let text = Check_rules.self ~prelude:None [ proof ] in
      assert_eq ~expected:0 (count text "--include"));
  it "should give each directory one lint rule" (fun () ->
      let text =
        Check_rules.lint ~action:"(run audit %{sources})"
          [ "lib/b/b.ml"; "lib/a/a.ml"; "lib/a/a.mli"; "lib/a/a.agda" ]
      in
      assert_eq ~expected:2 (count text "(rule (alias lint)");
      assert_eq ~expected:1 (count text "(glob_files \"../lib/a/*.agda\")");
      assert_eq ~expected:0 (count text "(glob_files \"../lib/b/*.agda\")");
      require
        (Test.contains text "  \"../lib/a/a.ml\"\n  \"../lib/a/a.mli\"\n")
        "a directory's sources stay together in order";
      assert_eq ~expected:"" (Check_rules.lint ~action:"x" []));
  it "should include each library dependency and depend on its files" (fun () ->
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
      let resolved =
        match
          Agda_library.closure
            [ library "base"; library ~depends:[ "ag2o-base" ] "data" ]
        with
        | Ok resolved -> resolved
        | Error message -> Test.fail message
      in
      let modules (library : Agda_library.t) =
        [ library.directory ^ "/M.agda" ]
      in
      let text = Check_rules.libraries ~modules resolved in
      assert_eq ~expected:2 (count text "(rule (alias self)");
      assert_eq ~expected:4 (count text "--include lib/agda/base --eval-mode");
      require
        (Test.contains text
           "  \"../lib/agda/data/data.agda-lib\"\n\
           \  \"../lib/agda/base/base.agda-lib\"\n\
           \  \"../lib/agda/base/M.agda\"\n")
        text;
      assert_eq ~expected:""
        (Check_rules.libraries ~modules:(fun _ -> []) resolved));
  it "should check a foreign library without --safe" (fun () ->
      let foreign =
        match
          Agda_library.parse ~directory:"lib/agda/ffi_js"
            "name: ag2o-ffi_js\ninclude: .\nflags: --without-K\n"
        with
        | Ok library -> library
        | Error message -> Test.fail message
      in
      let text =
        Check_rules.libraries
          ~modules:(fun library -> [ library.directory ^ "/M.agda" ])
          [ (foreign, []) ]
      in
      assert_eq ~expected:4 (count text "ag2o.exe} check --eval-mode");
      assert_eq ~expected:0 (count text "--safe"))
