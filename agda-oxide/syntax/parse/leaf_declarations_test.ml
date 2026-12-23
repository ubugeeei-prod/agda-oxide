let assert_eq, fail = Test.(assert_eq, fail)

let parse, declarations, rejects, rejects_at, clause =
  Parse_support_test.(parse, declarations, rejects, rejects_at, clause)

let register it =
  it "should read the names, relevance and visibility a signature declares"
    (fun () ->
      let check source ~names ~irrelevant ~visibility =
        let file = parse (source ^ " : A\n") in
        match Parse.declarations file with
        | [ { token = 0; decl = Signature signature } ] ->
            assert_eq ~expected:names
              (List.map (Lex.text (Parse.tokens file)) signature.names);
            assert_eq ~expected:irrelevant signature.irrelevant;
            assert_eq ~expected:visibility signature.visibility
        | _ -> fail "expected one signature"
      in
      check "x _ y" ~names:[ "x"; "_"; "y" ] ~irrelevant:false
        ~visibility:Parse.Explicit;
      check ".x" ~names:[ "x" ] ~irrelevant:true ~visibility:Explicit;
      check "{x y}" ~names:[ "x"; "y" ] ~irrelevant:false ~visibility:Implicit;
      check ".{{x}}" ~names:[ "x" ] ~irrelevant:true ~visibility:Instance;
      check "⦃ .x ⦄" ~names:[ "x" ] ~irrelevant:true ~visibility:Instance;
      rejects_at "x (y) : A" 2 "expected a declared name";
      rejects_at "x A.y : A" 2 "expected a declared name");
  it "should keep the names of unquoting declarations and macro blocks"
    (fun () ->
      let file =
        parse
          "unquoteDecl f g = m\n\
           unquoteDef h = n\n\
           unquoteDecl data D constructor c {- gap -} d = o\n\
           unquoteDecl data E = p\n\
           unquoteDecl data F constructor = q\n\
           macro\n\
          \  k = l\n"
      in
      match Parse.declarations file with
      | [
       { decl = Parse.Unquote { kind = Unquote_decl; names; _ }; _ };
       { decl = Parse.Unquote { kind = Unquote_def; names = [ _ ]; _ }; _ };
       { decl = Parse.Unquote { kind = Unquote_data; names = data; _ }; _ };
       { decl = Parse.Unquote { kind = Unquote_data; names = [ _ ]; _ }; _ };
       { decl = Parse.Unquote { kind = Unquote_data; names = [ _ ]; _ }; _ };
       { decl = Parse.Block (Parse.Macro, [ _ ]); _ };
      ] ->
          let spellings = List.map (Lex.text (Parse.tokens file)) in
          assert_eq ~expected:[ "f"; "g" ] (spellings names);
          assert_eq ~expected:[ "D"; "c"; "d" ] (spellings data)
      | _ -> fail "the reflection declarations were not kept");
  it "should report the exact token and diagnostic for missing or extra names"
    (fun () ->
      rejects_at "unquoteDecl = m\n" 2 "expected a name to define";
      rejects_at "unquoteDef data D = m\n" 2 "expected a name to define";
      rejects_at "unquoteDecl data = m\n" 4 "expected a datatype name";
      rejects_at "unquoteDecl data D c = m\n" 6 "expected equals";
      rejects_at "infixl 5\nf = x\n" 4 "expected an operator name");
  it "should keep the tactic of a field" (fun () ->
      (match declarations "@(tactic t) {x} : A\n" with
      | [
       {
         decl =
           Parse.Signature
             { tactic = Some _; erasure = None; visibility = Implicit; _ };
         _;
       };
      ] ->
          ()
      | _ -> fail "expected a hidden signature with a tactic");
      rejects "@(tactic t) f = x\n" "unsupported syntax: a tactic on a clause")
