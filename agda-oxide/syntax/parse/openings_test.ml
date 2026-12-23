let require, equal_int, assert_eq, fail =
  Test.(require, equal_int, assert_eq, fail)

let scan, declarations, rejects, rejects_at, clause =
  Parse_support_test.(scan, declarations, rejects, rejects_at, clause)

let register it =
  it "should keep as in ordinary and let-open arguments" (fun () ->
      let tokens =
        scan "open R _ as\nf as = let open R as using (out) in out\n"
      in
      let arguments (declaration : Parse.declaration) =
        match declaration.decl with
        | Open { arguments; _ } -> List.map (Parse.name_text tokens) arguments
        | _ -> fail "expected an open declaration"
      in
      match Parse.declarations (Parse.parse tokens) with
      | [ outer; f ] -> (
          assert_eq ~expected:[ "_"; "as" ] (arguments outer);
          match (clause f).rhs with
          | Some { form = Let ([ inner ], _); _ } ->
              assert_eq ~expected:[ "as" ] (arguments inner)
          | _ -> fail "expected an open in a let")
      | _ -> fail "expected an open and a clause");
  it "should interpret only a final import pair as an alias" (fun () ->
      let check source expected_args expected_alias =
        let tokens = scan source in
        match Parse.declarations (Parse.parse tokens) with
        | [ { decl = Parse.Import { arguments; alias; _ }; _ } ] ->
            assert_eq ~expected:expected_args
              (List.map (Parse.name_text tokens) arguments);
            assert_eq ~expected:expected_alias
              (Option.map (Lex.text tokens) alias)
        | _ -> fail "expected one import"
      in
      check "open import M as" [ "as" ] None;
      check "open import M as using (out)" [ "as" ] None;
      check "import M as as Y" [ "as" ] (Some "Y");
      check "import M as as Y using (out)" [ "as" ] (Some "Y");
      check "open import M as as _" [ "as" ] None;
      check "open import M as X.Y Z" [ "as"; "X.Y"; "Z" ] None;
      rejects "open import M as (x)" "expected a module alias";
      rejects "open import M as X.Y" "expected a module alias");
  it "should keep the directives of imports" (fun () ->
      match
        declarations
          "open import A.B using (x; module M) hiding (y) renaming (z to w) \
           public\n\
           import C as D\n"
      with
      | [
       { decl = Parse.Import { opened = true; directive; _ }; _ };
       { decl = Parse.Import { opened = false; alias = Some _; _ }; _ };
      ] ->
          equal_int ~expected:2
            (List.length (Option.value directive.using ~default:[]));
          equal_int ~expected:1 (List.length directive.hiding);
          equal_int ~expected:1 (List.length directive.renaming);
          require (directive.public_keywords <> []) "public was dropped"
      | _ -> fail "import directives were not parsed");
  it "should respect layout when extending open with import or module"
    (fun () ->
      (match
         declarations
           "module Root where\n\
           \  open\n\
           \    import M\n\
           \  open module N = M\n\
           \  open N"
       with
      | [
       { token = 7; decl = Parse.Import { opened = true; _ } };
       { token = 15; decl = Module_alias { opened = true; _ } };
       { token = 26; decl = Open _ };
      ] ->
          ()
      | _ -> fail "expected three declarations starting at open");
      rejects_at "module Root where\n  open\n  import M" 10
        "expected a module name";
      rejects_at "open {- gap -} module N where\n" 8
        "expected a module application")
