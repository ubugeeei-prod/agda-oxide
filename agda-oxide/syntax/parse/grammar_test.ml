let describe, equal_int = Test.(describe, equal_int)
let same, fail = Test.(same, fail)

let cursor, expression, rejects =
  Grammar_support_test.(cursor, expression, rejects)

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
  Lambda_test.register it;
  Atom_forms_test.register it;
  it "should retain erasure on visible, hidden, and instance binders" (fun () ->
      match
        (expression "λ (@erased x) {@0 y z} {{@0 instanceArg}} → x").form
      with
      | Concrete.Lambda
          ( [
              { visibility = Explicit; erasure = Some _; irrelevant = false; _ };
              { visibility = Implicit; erasure = Some both; _ };
              { visibility = Implicit; erasure = Some other; _ };
              { visibility = Instance; erasure = Some _; _ };
            ],
            _ ) ->
          same both other
      | _ -> fail "erased domain-free binders were lost or reclassified");
  it "should distinguish explicit unrestricted quantities from inferred ones"
    (fun () ->
      (match (expression "λ {@ω p q : A} (@plenty _ : A) x → p").form with
      | Concrete.Lambda
          ( [
              {
                visibility = Implicit;
                names = [ _; _ ];
                erasure = Some { quantity = Omega; _ };
                _;
              };
              {
                visibility = Explicit;
                erasure = Some { quantity = Omega; _ };
                _;
              };
              { erasure = None; _ };
            ],
            _ ) ->
          ()
      | _ -> fail "unrestricted binder quantities were lost");
      List.iter
        (fun source -> rejects source "conflicting erasure annotations")
        [
          "λ (@ω @0 x : A) → x";
          "λ (@0 @plenty x : A) → x";
          "λ (@ω @ω x : A) → x";
        ];
      rejects "λ (@ωx : A) → x" "unsupported syntax: expected @0 or @erased");
  it "should read idiom brackets standing alone" (fun () ->
      let atom text = (Grammar.atom (cursor text)).form in
      (match atom "⦇ f a b ⦈" with
      | Concrete.Idiom [ { form = Concrete.Raw_app [ _; _; _ ]; _ } ] -> ()
      | _ -> fail "an idiom bracket around an application");
      (match atom "⦇ f ⦈" with
      | Concrete.Idiom [ { form = Concrete.Ident; _ } ] -> ()
      | _ -> fail "an idiom bracket around a name");
      (* Joined to other characters the brackets are part of a name. *)
      (match atom "⦇f" with Concrete.Ident -> () | _ -> fail "a name with ⦇");
      (match (expression "f ⦇ g a ⦈ b").form with
      | Concrete.Raw_app [ _; { form = Concrete.Idiom _; _ }; _ ] -> ()
      | _ -> fail "an idiom bracket as an argument");
      (match (expression "f (| g (| h a |) b |)").form with
      | Concrete.Raw_app
          [
            _;
            {
              form =
                Concrete.Idiom
                  [
                    {
                      form =
                        Concrete.Raw_app
                          [ _; { form = Concrete.Idiom _; _ }; _ ];
                      _;
                    };
                  ];
              _;
            };
          ] ->
          ()
      | _ -> fail "nested ASCII idiom brackets");
      List.iter
        (fun text ->
          match atom text with
          | Concrete.Idiom [] -> ()
          | _ -> fail "an idiom bracket without alternatives")
        [ "(|)"; "⦇⦈" ];
      (match atom "⦇ x | (| f a | g b |) | y ⦈" with
      | Concrete.Idiom
          [
            { form = Ident; _ };
            {
              form = Idiom [ { form = Raw_app _; _ }; { form = Raw_app _; _ } ];
              _;
            };
            { form = Ident; _ };
          ] ->
          ()
      | _ -> fail "alternatives with nested ASCII and Unicode delimiters");
      rejects "(| f a )" "expected |) to close the idiom bracket";
      rejects "(| f a | )" "expected |) to close the idiom bracket";
      rejects "(| f a | |)" "expected an expression";
      rejects "(| λ a → a | f |)" "parenthesize this expression";
      rejects "(| |)" "expected an expression";
      rejects "(| )" "expected an expression";
      rejects "⦇ f a" "expected ⦈ to close the idiom bracket";
      rejects "⦇ ⦈" "expected an expression");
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
  it "should keep binder relevance separate from quantity" (fun () ->
      (match (expression "@irr F x → B").form with
      | Concrete.Arrow ({ form = Dot { form = Raw_app [ _; _ ]; _ }; _ }, _) ->
          ()
      | _ -> fail "irrelevance did not cover the domain application");
      (match (expression "@0 @irrelevant A → B").form with
      | Concrete.Erased_arrow (_, { form = Dot _; _ }, _) -> ()
      | _ -> fail "lost the irrelevant erased domain");
      (match (expression "{@irr @0 x : A} → B").form with
      | Concrete.Pi
          ( [ { visibility = Implicit; irrelevant = true; erasure = Some _; _ } ],
            _ ) ->
          ()
      | _ -> fail "lost relevance on a hidden binder");
      (match (expression "λ (@irrelevant x) → y").form with
      | Concrete.Lambda ([ { irrelevant = true; erasure = None; _ } ], _) -> ()
      | _ -> fail "lost relevance on a domain-free lambda binder");
      rejects "@irr @irrelevant A → B" "conflicting relevance annotations";
      rejects ".(@irr x : A) → B" "conflicting relevance annotations";
      rejects "(@0 @irr @0 x : A) → B" "conflicting erasure annotations");
  it "should read the default relevance and quantity on arrows" (fun () ->
      (match (expression "@relevant A → B").form with
      | Concrete.Arrow ({ form = Ident; _ }, _) -> ()
      | _ -> fail "@relevant changed the domain");
      (match (expression "@ω @relevant A → B").form with
      | Concrete.Erased_arrow ({ quantity = Omega; _ }, { form = Ident; _ }, _)
        ->
          ()
      | _ -> fail "lost the unrestricted quantity of an arrow");
      (match (expression "@plenty A → B").form with
      | Concrete.Erased_arrow ({ quantity = Omega; _ }, _, _) -> ()
      | _ -> fail "@plenty was not read as unrestricted");
      (match (expression "(@relevant @0 x : A) → B").form with
      | Concrete.Pi
          ( [ { irrelevant = false; erasure = Some { quantity = Zero; _ }; _ } ],
            _ ) ->
          ()
      | _ -> fail "@relevant changed a binder");
      List.iter
        (fun source -> rejects source "conflicting relevance annotations")
        [
          "@irr @relevant A → B";
          "@relevant @relevant A → B";
          ".(@relevant x : A) → B";
          "(@relevant @irrelevant x : A) → B";
        ];
      rejects "@ω @0 A → B" "conflicting erasure annotations");
  it "should read tactic attributes with erasure in any order" (fun () ->
      (match (expression "{@0 @(tactic t x) i : A} → B").form with
      | Concrete.Pi
          ( [
              {
                visibility = Implicit;
                erasure = Some _;
                tactic =
                  Some
                    {
                      form = Concrete.Paren { form = Concrete.Raw_app _; _ };
                      _;
                    };
                _;
              };
            ],
            _ ) ->
          ()
      | _ -> fail "the tactic attribute was not kept");
      (match (expression "λ {@(tactic t) @0 i} → i").form with
      | Concrete.Lambda ([ { tactic = Some _; erasure = Some _; _ } ], _) -> ()
      | _ -> fail "the lambda binder's tactic was not kept");
      rejects "{@(tactic t) @(tactic u) i : A} → B"
        "unsupported syntax: a second tactic attribute";
      rejects "(@(tactic) x : A) → A" "expected an expression");
  it "should reject unknown quantities and incomplete annotations" (fun () ->
      rejects "@1 A → A" "unsupported syntax: expected @0 or @erased";
      rejects "(@linear x : A) → A" "unsupported syntax: expected @0 or @erased";
      rejects "@0 A" "expected arrow";
      rejects "λ {@0} → A" "expected a hidden binder name";
      rejects "λ (@erased) → A" "expected a hidden binder name");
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
