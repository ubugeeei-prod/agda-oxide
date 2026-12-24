let describe, require, equal_int, equal_string, same, fail =
  Test.(describe, require, equal_int, equal_string, same, fail)

let run () =
  describe "literate checking" @@ fun it ->
  it "should check literate code at the source positions in its document"
    (fun () ->
      let path = "Bad.lagda.md" in
      let source =
        Source.of_string
          "Bad header\n```agda\nmodule Bad where\nA : Set\nA = Set\n```\n"
      in
      let error = Result.get_error (Check.run ~path source) in
      Test.assert_eq ~expected:Check.Typing error.kind;
      equal_int ~expected:5 error.line;
      equal_int ~expected:5 error.column;
      same source (Option.get error.source);
      let error = Result.get_error (Check.run ~path ~max_bytes:20 source) in
      Test.assert_eq ~expected:Check.Resource error.kind;
      let wrong = Source.of_string "```agda\nmodule Other where\n```\n" in
      let mismatch = Result.get_error (Check.run ~path wrong) in
      require
        (Test.contains mismatch.message "does not match the file name")
        "a literate module name was unchecked";
      List.iter
        (fun text ->
          let error =
            Result.get_error (Check.run ~path (Source.of_string text))
          in
          Test.assert_eq ~expected:Check.Lexical error.kind)
        [ "```agda\n```````\n```\n````agda\n"; "```agda, lagda\nx\n```\n" ];
      List.iter
        (fun text ->
          let checked =
            Result.get_ok (Check.run ~path (Source.of_string text))
          in
          equal_int ~expected:0 (Check.declarations checked))
        [ ""; "Only prose\n"; "```agda\n-- only a comment\n" ]);
  it "should check every declaration through the end of literate code"
    (fun () ->
      let check_blocks path start stop =
        let prefix =
          String.concat "\n"
            [ "Notes"; start; "module End where"; stop; "more"; start; "" ]
        in
        let check tail = Check.run ~path (Source.of_string (prefix ^ tail)) in
        let checked = Result.get_ok (check "A : Set₁\nA = Set") in
        equal_int ~expected:1 (Check.declarations checked);
        let error = Result.get_error (check "A : Set\nA = Set") in
        Test.assert_eq ~expected:Check.Typing error.kind;
        equal_int ~expected:8 error.line;
        equal_int ~expected:5 error.column;
        Test.assert_eq ~expected:Check.Lexical
          (Result.get_error (check "{- never closed")).kind;
        Test.assert_eq ~expected:Check.Syntax
          (Result.get_error (check "A : (Set")).kind
      in
      check_blocks "End.lagda.md" "```agda" "```";
      check_blocks "End.lagda" "\\begin{code}" "\\end{code}";
      check_blocks "End.lagda.tex" "\\begin{code}" "\\end{code}");
  it "should infer a literate basename without either extension" (fun () ->
      let path = "Leaf.lagda.tex" in
      let source =
        Source.of_string
          "\\section{Leaf}\n\
           \\begin{code}\n\
           {-# OPTIONS --safe #-}\n\
           module _ where\n\
           U : Set₁\n\
           U = Set\n\
           \\end{code}\n"
      in
      let checked = Result.get_ok (Check.run ~path source) in
      equal_int ~expected:1 (Check.declarations checked);
      equal_string ~expected:"Leaf"
        (Check.module_name ~path (Check.syntax checked));
      let load _ = Check.Loaded (path, source, Check.No_library) in
      let bad =
        Result.get_error
          (Check.run ~load
             (Source.of_string "module Root where\nimport Other\n"))
      in
      require
        (Test.contains bad.message "inferred module name Leaf instead of Other")
        "an anonymous imported module lost its basename");
  it "should stop resolving literate sources on a refused read" (fun () ->
      let path = Filename.concat "lib" "Leaf.lagda" in
      let read candidate =
        if candidate = path then Check.Refused (Check.Import_limit path)
        else if Filename.check_suffix candidate ".agda" then Check.Missing
        else fail "read a fallback after a refused import"
      in
      Test.assert_eq ~expected:(Check.Refused (Check.Import_limit path))
        (Check.resolve_import ~roots:[ "lib" ] ~read "Leaf"));
  it "should refuse ambiguous source formats within a single import root"
    (fun () ->
      let path suffix = Filename.concat "lib" ("Leaf" ^ suffix) in
      let hit candidate =
        Check.Loaded (candidate, Source.of_string "", Check.No_library)
      in
      List.iter
        (fun (first, other) ->
          let read candidate =
            if candidate = path first || candidate = path other then
              hit candidate
            else Check.Missing
          in
          let load = Check.resolve_import ~roots:[ "lib" ] ~read in
          Test.assert_eq
            ~expected:(Check.Conflicting_sources (path first, path other))
            (load "Leaf");
          let error =
            Result.get_error
              (Check.run ~load
                 (Source.of_string "module Root where\nimport Leaf\n"))
          in
          Test.assert_eq ~expected:Check.Typing error.kind;
          equal_int ~expected:2 error.line;
          require
            (Test.contains error.message "[AmbiguousTopLevelModuleName]")
            "a conflicting format did not produce an ambiguity")
        [
          (".agda", ".lagda");
          (".agda", ".lagda.md");
          (".agda", ".lagda.tex");
          (".lagda", ".lagda.md");
          (".lagda", ".lagda.tex");
          (".lagda.md", ".lagda.tex");
        ];
      let refusal = Check.Refused (Check.Import_limit (path ".lagda")) in
      let read candidate =
        if candidate = path ".agda" then hit candidate
        else if candidate = path ".lagda" then refusal
        else fail "a refused ambiguity probe did not stop lookup"
      in
      Test.assert_eq ~expected:refusal
        (Check.resolve_import ~roots:[ "lib"; "other" ] ~read "Leaf"));
  it "should search roots in order and never read malformed module names"
    (fun () ->
      let reads = ref [] in
      let read path =
        reads := path :: !reads;
        if path = Filename.concat "second" ("A" ^ Filename.dir_sep ^ "B.agda")
        then
          Check.Loaded
            (path, Source.of_string "module A.B where\n", Check.No_library)
        else Check.Missing
      in
      let load = Check.resolve_import ~roots:[ "first"; "second" ] ~read in
      (match load "A.B" with
      | Check.Loaded (path, _, _) ->
          equal_string
            ~expected:
              (Filename.concat "second" ("A" ^ Filename.dir_sep ^ "B.agda"))
            path
      | _ -> fail "a module in the second root was not loaded");
      Test.assert_eq
        ~expected:
          [
            Filename.concat "first" ("A" ^ Filename.dir_sep ^ "B.agda");
            Filename.concat "second" ("A" ^ Filename.dir_sep ^ "B.agda");
            Filename.concat "second" ("A" ^ Filename.dir_sep ^ "B.lagda");
            Filename.concat "second" ("A" ^ Filename.dir_sep ^ "B.lagda.md");
            Filename.concat "second" ("A" ^ Filename.dir_sep ^ "B.lagda.tex");
          ]
        (List.rev !reads);
      reads := [];
      List.iter
        (fun name ->
          match load name with
          | Check.Missing -> ()
          | _ -> fail ("a malformed module name was resolved: " ^ name))
        [ "A..B"; ".A"; "A."; "A/B"; "A\\B"; "A\000B" ];
      Test.assert_eq ~expected:[] !reads)
