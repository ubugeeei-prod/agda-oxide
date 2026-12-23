let describe, equal_int = Test.(describe, equal_int)
let fail = Test.fail
let expression, rejects = Grammar_support_test.(expression, rejects)

let () =
  describe "grammar" @@ fun it ->
  it "should keep applications raw" (fun () ->
      (match (expression "f x + g y").form with
      | Concrete.Raw_app atoms -> equal_int ~expected:5 (List.length atoms)
      | _ -> fail "an application was resolved by the grammar");
      match (expression "f λ x → x y").form with
      | Concrete.Raw_app
          [
            _;
            {
              form = Concrete.Lambda ([ _ ], { form = Concrete.Raw_app _; _ });
              _;
            };
          ] ->
          ()
      | _ -> fail "a trailing lambda did not extend to the end");
  it "should associate arrows to the right" (fun () ->
      match (expression "A → B → C").form with
      | Concrete.Arrow
          (_, { form = Concrete.Arrow (_, { form = Concrete.Ident; _ }); _ }) ->
          ()
      | _ -> fail "A → B → C is not A → (B → C)");
  it "should read a parenthesized arrow as one domain" (fun () ->
      match (expression "(A → B) → C").form with
      | Concrete.Arrow
          ({ form = Concrete.Paren { form = Concrete.Arrow _; _ }; _ }, _) ->
          ()
      | _ -> fail "the parenthesized domain was flattened");
  Grammar_tokens_test.register it;
  Binding_lookahead_test.register it;
  Binders_test.register it;
  Lambda_test.register it;
  Atom_forms_test.register it;
  Statements_test.register it;
  it "should keep reflection keywords as atoms of an application" (fun () ->
      match
        (expression "def (quote f) (quoteTerm x ∷ unquote m ∷ [])").form
      with
      | Concrete.Raw_app
          [
            _;
            {
              form =
                Concrete.Paren
                  {
                    form = Concrete.Raw_app [ { form = Concrete.Quote; _ }; _ ];
                    _;
                  };
              _;
            };
            {
              form =
                Concrete.Paren
                  {
                    form =
                      Concrete.Raw_app
                        ({ form = Concrete.Quote; _ }
                        :: _ :: _
                        :: { form = Concrete.Quote; _ }
                        :: _);
                    _;
                  };
              _;
            };
          ] ->
          ()
      | _ -> fail "the reflection keywords were not atoms");
  it "should keep signed exponent literals as one atom" (fun () ->
      List.iter
        (fun s ->
          match (expression s).form with
          | Concrete.Float -> ()
          | _ -> fail ("expected a float: " ^ s))
        [ "50e3"; "-5.0e+12"; "1.01e-16"; "4.2E9" ]);
  it "should reject malformed expressions" (fun () ->
      rejects "" "expected an expression";
      rejects "(x" "expected right_paren";
      rejects "λ → x" "a lambda needs a binder";
      rejects "∀ → x" "a quantifier needs a binder";
      rejects "(x : A) y" "expected arrow";
      (match (expression "f 1.5 -2.25").form with
      | Concrete.Raw_app
          [ _; { form = Concrete.Float; _ }; { form = Concrete.Float; _ } ] ->
          ()
      | _ -> fail "the floating-point literals were not kept");
      rejects "λ (x , y)" "expected arrow";
      rejects "∀ (x , y) → x" "unsupported syntax: pattern-matching binder";
      rejects "∀ () → x" "unsupported syntax: pattern-matching binder");
  it "should reject unsupported and excessively long do blocks" (fun () ->
      rejects "do" "a do block needs a statement";
      rejects "do x ←" "a do bind needs an expression";
      rejects "do x ← m" "a do block must end with an expression";
      rejects "do\n  ← m\n  x" "a do bind needs a pattern";
      rejects "do\n  m\n    where b → n\n  x"
        "a where block in a do block needs a bind";
      rejects "do\n  x ← m\n    where\n  x" "expected lambda clauses";

      rejects "do { x ; y }" "unsupported syntax: explicit braces";
      let parse max_depth block =
        Grammar.expression
          (Cursor.cursor_of ~max_depth (Lex.scan (Source.of_string block)))
      in
      let bounded block max_depth =
        ignore (parse max_depth block);
        match parse (max_depth - 1) block with
        | _ -> fail "a do block exceeded its depth limit"
        | exception Concrete.Resource_exhausted -> ()
      in
      bounded "do\n  x\n  x\n  x" 5;
      bounded "do\n  x\n  do\n    x\n    x" 6)

let () = Markup_test.run ()
