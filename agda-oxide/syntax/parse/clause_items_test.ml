let require, equal_int, assert_eq, fail =
  Test.(require, equal_int, assert_eq, fail)

let parse, declarations, rejects, rejects_at, clause =
  Parse_support_test.(parse, declarations, rejects, rejects_at, clause)

let register it =
  it "should require parentheses around non-atomic with arguments" (fun () ->
      let source argument = "f x with " ^ argument ^ "\n... | y = y\n" in
      List.iter
        (fun argument -> rejects (source argument) "parenthesize")
        [ "λ y → y"; "x >>= λ y → y"; "x | let y = x in y"; "A → B" ];
      List.iter
        (fun argument -> ignore (parse (source argument)))
        [ "(λ y → y)"; "x >>= (λ y → y)"; "x | (let y = x in y)"; "(A → B)" ];
      ignore (parse "f x = x >>= λ y → y\n"));
  it "should read consecutive rewrite keywords as one sequence" (fun () ->
      match declarations "f x\n  rewrite p x\n  rewrite q x | r x\n  = s\n" with
      | [ declaration ] ->
          let rewritten = clause declaration in
          equal_int ~expected:3 (List.length rewritten.rewrites);
          require (rewritten.rhs <> None) "the body was lost"
      | _ -> fail "a rewrite started a new declaration");
  it "should keep clause items in order across bars and repeated keywords"
    (fun () ->
      let file =
        parse
          "f x rewrite a x | b rewrite c using p ← y | q <- g p using r ← h q \
           = r\n"
      in
      let text = Parse.name_text (Parse.tokens file) in
      match Parse.declarations file with
      | [ declaration ] ->
          let parsed = clause declaration in
          assert_eq ~expected:[ "a x"; "b"; "c" ]
            (List.map text parsed.rewrites);
          assert_eq
            ~expected:[ ("p", "y"); ("q", "g p"); ("r", "h q") ]
            (List.map (fun (p, e) -> (text p, text e)) parsed.using_);
          assert_eq ~expected:(Some "r") (Option.map text parsed.rhs)
      | _ -> fail "expected a single clause");
  it "should require an item after each rewrite or using separator" (fun () ->
      rejects_at "f rewrite | p = x" 4 "expected an expression";
      rejects_at "f rewrite p | using q ← z = x" 8 "expected an expression";
      rejects_at "f rewrite p rewrite = x" 8 "expected an expression";
      rejects_at "f using p ← x | q = x" 12 "a using binding needs a left arrow";
      rejects_at "f using p ← x using q <- = x" 14
        "a using binding needs a pattern and an expression";
      rejects_at "f using p ← x |" 11 "expected an expression");
  it "should retain sequential using bindings before a with expression"
    (fun () ->
      match
        declarations "f x using p ← g x | q <- h p with q\n... | n = n\n"
      with
      | [ parent; child ] ->
          let parent = clause parent in
          let child = clause child in
          equal_int ~expected:2 (List.length parent.using_);
          equal_int ~expected:1 (List.length parent.withs);
          equal_int ~expected:1 (List.length child.with_patterns)
      | _ -> fail "using and with clauses were not split into siblings");
  it "should preserve the pattern, arrow, and expression spans of inline with"
    (fun () ->
      let parsed =
        parse "f v with box x ← fit v in eq | refl <- proof v = x\n"
      in
      let tokens = Parse.tokens parsed in
      let matches index spelling =
        require
          (Lex.matches tokens index spelling)
          ("expected token " ^ spelling)
      in
      match Parse.declarations parsed with
      | [ declaration ] -> (
          match (clause declaration).withs with
          | [
           {
             expression;
             inversion = Some (pattern, arrow);
             binder = Some eq;
             starts_group = false;
             rewrites_after = [];
           };
           {
             expression = proof;
             inversion = Some (refl, ascii);
             binder = None;
             starts_group = false;
             rewrites_after = [];
           };
          ] ->
              matches pattern.first "box";
              matches pattern.last "x";
              matches arrow "←";
              matches expression.first "fit";
              matches expression.last "v";
              matches eq "eq";
              matches refl.first "refl";
              matches ascii "<-";
              matches proof.first "proof";
              matches proof.last "v"
          | _ -> fail "an inline with lost an item")
      | _ -> fail "expected one clause");
  it "should reject malformed inline with items" (fun () ->
      rejects "f x with ← x = x\n" "needs a pattern and an expression";
      rejects "f x with p <- = x\n" "needs a pattern and an expression";
      rejects "f x with g x | p ← h x = x\n"
        "an inline with item cannot follow an ordinary one");
  it "should retain the start of each consecutive with group" (fun () ->
      match
        declarations "f x\n  with y ← g x | z ← h x\n  with v ← h y\n  = v\n"
      with
      | [ declaration ] -> (
          match (clause declaration).withs with
          | [
           { starts_group = false; _ };
           { starts_group = false; _ };
           { starts_group = true; _ };
          ] ->
              ()
          | _ -> fail "expected two groups with three inline items")
      | _ -> fail "expected one clause");
  it "should attach a rewrite to the inline group whose names it uses"
    (fun () ->
      match
        declarations
          "f x with y ← f x | z ← g x rewrite proof y | eq z with w ← h x = w\n"
      with
      | [ declaration ] -> (
          let parsed = clause declaration in
          equal_int ~expected:0 (List.length parsed.rewrites);
          match parsed.withs with
          | [
           { rewrites_after = []; _ };
           { rewrites_after = [ _; _ ]; starts_group = false; _ };
           { rewrites_after = []; starts_group = true; _ };
          ] ->
              ()
          | _ -> fail "the rewrite did not follow the inline group")
      | _ -> fail "expected one clause")
