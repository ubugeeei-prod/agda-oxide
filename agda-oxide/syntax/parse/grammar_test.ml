let describe, require, equal_int = Test.(describe, require, equal_int)
let equal_string, same, fail, failf = Test.(equal_string, same, fail, failf)
let assert_eq = Test.assert_eq

let () =
  describe "grammar" @@ fun it ->
  let cursor text = Cursor.cursor_of (Lex.scan (Source.of_string text)) in
  let expression text = Grammar.expression (cursor text) in
  let rejects text fragment =
    match expression text with
    | _ -> failf "accepted %S" text
    | exception Concrete.Error { message; _ } ->
        require
          (String.length fragment <= String.length message
          && String.sub message 0 (String.length fragment) = fragment)
          (Printf.sprintf "expected %S, got %S" fragment message)
  in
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
  it "should bind telescopes before their codomain" (fun () ->
      match (expression "(x y : A) {z : B} .(w : C) → D").form with
      | Concrete.Pi ([ first; second; third ], _) ->
          equal_int ~expected:2 (List.length first.names);
          assert_eq ~expected:Concrete.Explicit first.visibility;
          assert_eq ~expected:Concrete.Implicit second.visibility;
          require (third.irrelevant && not first.irrelevant) "irrelevance";
          require (third.type_ <> None) "a typed binder lost its type"
      | _ -> fail "the telescope was not parsed");
  it "should read a name in parentheses as a quantified binder" (fun () ->
      rejects "∀ (x y) → B" "unsupported syntax: pattern-matching binder";
      match (expression "∀ (x) (_) {y} → B").form with
      | Concrete.Pi
          ( [
              { visibility = Explicit; names = [ _ ]; type_ = None; _ };
              { visibility = Explicit; names = [ _ ]; type_ = None; _ };
              { visibility = Implicit; names = [ _ ]; _ };
            ],
            _ ) ->
          ()
      | _ -> fail "the parenthesized names were not binders");
  it "should allow untyped binders in quantifiers" (fun () ->
      match (expression "∀ {n} m (k : A) → B").form with
      | Concrete.Pi ([ hidden; plain; typed ], _) ->
          require
            (hidden.visibility = Concrete.Implicit && hidden.type_ = None)
            "hidden";
          require
            (plain.visibility = Concrete.Explicit && plain.type_ = None)
            "plain";
          require (typed.type_ <> None) "typed"
      | _ -> fail "the quantifier was not parsed");
  it "should preserve relevance in untyped binders" (fun () ->
      let show modes =
        List.map
          (fun (visibility, irrelevant, type_) ->
            let visibility =
              match visibility with
              | Concrete.Explicit -> "explicit"
              | Concrete.Implicit -> "implicit"
              | Concrete.Instance -> "instance"
            in
            Printf.sprintf "%s %b %b" visibility irrelevant (type_ = None))
          modes
        |> String.concat ", "
      in
      let modes bindings =
        List.map
          (fun (binder : Concrete.binding) ->
            (binder.visibility, binder.irrelevant, binder.type_))
          bindings
      in
      (match (expression "∀ .x .(y z) .{n} .{{i}} .⦃ j ⦄ → T").form with
      | Concrete.Pi (bindings, _) ->
          assert_eq ~show
            ~expected:
              [
                (Concrete.Explicit, true, None);
                (Concrete.Explicit, true, None);
                (Concrete.Explicit, true, None);
                (Concrete.Implicit, true, None);
                (Concrete.Instance, true, None);
                (Concrete.Instance, true, None);
              ]
            (modes bindings)
      | _ -> fail "the quantifier was not parsed");
      match (expression "λ .{x} .y → z").form with
      | Concrete.Lambda (bindings, _) ->
          assert_eq ~show
            ~expected:
              [
                (Concrete.Implicit, true, None); (Concrete.Explicit, true, None);
              ]
            (modes bindings)
      | _ -> fail "the lambda was not parsed");
  it "should read a binder as a pattern, with or without a name" (fun () ->
      (match (expression "((a , b) : A) → B").form with
      | Concrete.Pi ([ { names = []; pattern = Some _; _ } ], _) -> ()
      | _ -> fail "a pattern in place of the names");
      (match (expression "(p@(a , b) : A) → B").form with
      | Concrete.Pi
          ( [
              { names = [ _ ]; pattern = Some { form = Concrete.Paren _; _ }; _ };
            ],
            _ ) ->
          ()
      | _ -> fail "a name and a pattern");
      (* An as-pattern that is no binder is an application argument. *)
      match (expression "f p@(a , b)").form with
      | Concrete.Raw_app [ _; { form = Concrete.As _; _ } ] -> ()
      | _ -> fail "an as-pattern among arguments");
  it "should distinguish lambda binders, clauses, and absurdity" (fun () ->
      (match (expression "λ {x} y → x").form with
      | Concrete.Lambda ([ hidden; plain ], _) ->
          assert_eq ~expected:Concrete.Implicit hidden.visibility;
          assert_eq ~expected:Concrete.Explicit plain.visibility
      | _ -> fail "binders");
      (match (expression "λ { (c x) → x ; d → e }").form with
      | Concrete.Ext_lambda (None, [ first; second ]) ->
          require (first.body <> None && second.body <> None) "clause bodies"
      | _ -> fail "clauses");
      (match (expression "λ { () }").form with
      | Concrete.Ext_lambda (None, [ { body = None; _ } ]) -> ()
      | _ -> fail "an absurd clause");
      (match (expression "λ { (_ , () , _) }").form with
      | Concrete.Ext_lambda
          ( None,
            [
              {
                patterns = [ { form = Concrete.Paren _; _ } ];
                body = None;
                local_where = None;
              };
            ] ) ->
          ()
      | _ -> fail "an absurd clause with a nested pattern");
      (match (expression "λ {f : A → B} → f").form with
      | Concrete.Lambda
          ( [ { visibility = Implicit; type_ = Some { form = Arrow _; _ }; _ } ],
            _ ) ->
          ()
      | _ -> fail "a typed hidden binder with an arrow in its type");
      match (expression "λ ()").form with
      | Concrete.Absurd_lambda Concrete.Explicit -> ()
      | _ -> fail "an absurd lambda");
  it "should preserve the erasure of a pattern-matching lambda" (fun () ->
      List.iter
        (fun source ->
          match (expression source).form with
          | Concrete.Ext_lambda (Some _, [ { body = Some _; _ } ]) -> ()
          | _ -> fail "erased clauses")
        [ "λ @0 { n → n }"; "λ @erased where\n  n → n" ];
      rejects "λ @0 n → n" "an erased pattern-matching lambda needs clauses");
  it "should name a lambda argument that a pattern takes apart" (fun () ->
      match (expression "λ p@(a , b) q → p").form with
      | Concrete.Lambda
          ( [
              {
                names = [ _ ];
                pattern = Some { form = Concrete.Paren _; _ };
                visibility = Explicit;
                _;
              };
              { names = [ _ ]; pattern = None; _ };
            ],
            _ ) ->
          ()
      | _ -> fail "an as-pattern lambda binder");
  it "should take hidden lambda arguments apart by patterns" (fun () ->
      (match (expression "λ {(a , b) c} d → a").form with
      | Concrete.Lambda
          ( [
              {
                visibility = Implicit;
                names = [];
                pattern = Some { form = Concrete.Paren _; _ };
                _;
              };
              { visibility = Implicit; names = [ _ ]; pattern = None; _ };
              { visibility = Explicit; names = [ _ ]; _ };
            ],
            _ ) ->
          ()
      | _ -> fail "a hidden pattern binder");
      (* A quantifier binds names only. *)
      rejects "∀ {(a , b)} → A" "expected a binder name");
  it "should keep a face constraint inside parentheses" (fun () ->
      let cursor = cursor "λ { (i = i0) → x ; (j ∨ ~ i = i1) → y }" in
      let text = Concrete.name_text cursor.tokens in
      (match (Grammar.expression cursor).form with
      | Concrete.Ext_lambda
          ( None,
            [
              {
                patterns =
                  [
                    {
                      form =
                        Concrete.Paren
                          ({ form = Concrete.Equal (left, right); _ } as face);
                      _;
                    };
                  ];
                _;
              };
              {
                patterns =
                  [
                    {
                      form =
                        Concrete.Paren
                          { form = Concrete.Equal (disjunction, endpoint); _ };
                      _;
                    };
                  ];
                _;
              };
            ] ) ->
          equal_string ~expected:"i = i0" (text face);
          equal_string ~expected:"i" (text left);
          equal_string ~expected:"i0" (text right);
          equal_string ~expected:"j ∨ ~ i" (text disjunction);
          equal_string ~expected:"i1" (text endpoint)
      | _ -> fail "the face constraints were not kept");
      rejects "(i = )" "expected an expression";
      rejects "(i = i0 = i1)" "expected right_paren");
  it "should keep the argument name of a named hidden lambda binder" (fun () ->
      let cursor = cursor "λ {A = X} {B = _} y → y" in
      let text = Lex.text cursor.tokens in
      (match (Grammar.expression cursor).form with
      | Concrete.Lambda
          ( [
              {
                visibility = Implicit;
                names = [ x ];
                pattern = Some { form = Concrete.Named (a, _); _ };
                _;
              };
              {
                names = [ _ ];
                pattern =
                  Some
                    {
                      form =
                        Concrete.Named (_, { form = Concrete.Underscore; _ });
                      _;
                    };
                _;
              };
              { visibility = Explicit; pattern = None; _ };
            ],
            _ ) ->
          equal_string ~expected:"A" (text a);
          equal_string ~expected:"X" (text x)
      | _ -> fail "named hidden binders");
      (match (expression "λ {A = X : Set} → X").form with
      | Concrete.Lambda
          ( [
              {
                visibility = Implicit;
                pattern = Some { form = Concrete.Named _; _ };
                type_ = Some { form = Concrete.Ident; _ };
                _;
              };
            ],
            _ ) ->
          ()
      | _ -> fail "a typed named hidden binder");
      rejects "λ {p = (a , b)} → b" "expected a binder name";
      rejects "λ {A = X : } → X" "expected an expression";
      rejects "λ {A = X Y} → Y" "expected right_brace");
  it "should end an absurd lambda after its binders" (fun () ->
      (match (expression "λ _ {y} ()").form with
      | Concrete.Lambda
          ( [ { visibility = Explicit; _ }; { visibility = Implicit; _ } ],
            { form = Concrete.Absurd_lambda Concrete.Explicit; first; last } )
        ->
          equal_int ~expected:(last - 1) first
      | _ -> fail "binders before an explicit absurd pattern");
      (match (expression "λ x {}").form with
      | Concrete.Lambda
          ([ _ ], { form = Concrete.Absurd_lambda Concrete.Implicit; _ }) ->
          ()
      | _ -> fail "a binder before a hidden absurd pattern");
      rejects "λ x {y" "expected a binder name");
  it "should end absurd where clauses at an enclosing delimiter" (fun () ->
      (match (expression "f (λ where (c ())) x").form with
      | Concrete.Raw_app
          [
            _;
            {
              form =
                Concrete.Paren
                  {
                    form = Concrete.Ext_lambda (None, [ { body = None; _ } ]);
                    _;
                  };
              _;
            };
            _;
          ] ->
          ()
      | _ -> fail "a parenthesized absurd where clause");
      (match (expression "record { f = λ where {i = ()} }").form with
      | Concrete.Record_expr
          [
            (_, { form = Concrete.Ext_lambda (None, [ { body = None; _ } ]); _ });
          ] ->
          ()
      | _ -> fail "a braced absurd where clause");
      rejects "λ { () ) }" "expected a lambda clause arrow");
  it "should keep the pattern forms of atoms" (fun () ->
      let atom text = (Grammar.atom (cursor text)).form in
      (match atom ".x" with Concrete.Dot _ -> () | _ -> fail "dot");
      (match atom "()" with Concrete.Absurd -> () | _ -> fail "absurd");
      (match atom "x@(c y)" with Concrete.As (_, _) -> () | _ -> fail "as");
      (match atom "{x = y}" with
      | Concrete.Braces { form = Concrete.Named (_, _); _ } -> ()
      | _ -> fail "named");
      (match atom "{{x}}" with
      | Concrete.Double_braces _ -> ()
      | _ -> fail "instance");
      (match atom "..." with Concrete.Ellipsis -> () | _ -> fail "ellipsis");
      (match atom "A.B.c" with Concrete.Ident -> () | _ -> fail "qualified");
      (* [R.constructor] ends a qualified name with the keyword. *)
      (match expression "R.constructor x" with
      | {
       form = Concrete.Raw_app [ { form = Concrete.Ident; first; last }; _ ];
       _;
      }
        when last = first + 2 ->
          ()
      | _ -> fail "R.constructor");
      match atom "record { a = x ; b = y }" with
      | Concrete.Record_expr [ _; _ ] -> ()
      | _ -> fail "record");
  it "should keep a record update base and its field assignments" (fun () ->
      let cursor = cursor "record (make x) { first = y ; second = z }" in
      let update = Grammar.expression cursor in
      (match update.form with
      | Concrete.Record_update (original, [ (first, _); (second, _) ]) ->
          equal_string ~expected:"(make x)"
            (Concrete.name_text cursor.tokens original);
          equal_string ~expected:"first" (Lex.text cursor.tokens first);
          equal_string ~expected:"second" (Lex.text cursor.tokens second)
      | _ -> fail "the update did not retain its base and fields");
      (match (expression "record old {}").form with
      | Concrete.Record_update ({ form = Ident; _ }, []) -> ()
      | _ -> fail "the update did not keep the empty field list");
      rejects "record make x { a = y }" "expected left_brace";
      rejects "record old { Fields }" "expected a field assignment";
      rejects "record old { R.a = y }" "expected an unqualified field name");
  it "should bound nesting through record update bases" (fun () ->
      let tokens =
        Lex.scan (Source.of_string "record (record (record old {}) {}) {}")
      in
      let parse max_depth = Grammar.atom (Cursor.cursor_of ~max_depth tokens) in
      ignore (parse 32);
      match parse 3 with
      | _ -> fail "a record update exceeded its depth limit"
      | exception Concrete.Resource_exhausted -> ());
  it "should preserve instance visibility and the original delimiters"
    (fun () ->
      let parse text expected =
        let cursor = cursor text in
        let node = Grammar.atom cursor in
        equal_string ~expected:text (Concrete.name_text cursor.tokens node);
        match node.form with
        | Concrete.Double_braces { form = Ident; _ } -> ()
        | _ -> fail expected
      in
      parse "⦃ x ⦄" "a Unicode pair is an instance argument";
      parse "{{ x ⦄" "a Unicode close completes an ASCII instance argument";
      parse "⦃ x }}" "an ASCII close completes a Unicode instance argument";
      (match (expression "∀ ⦃ x : A ⦄ ⦃ @0 y ⦄ → A").form with
      | Concrete.Pi
          ( [
              { visibility = Instance; type_ = Some _; erasure = None; _ };
              { visibility = Instance; type_ = None; erasure = Some _; _ };
            ],
            _ ) ->
          ()
      | _ -> fail "the Unicode binders did not survive the telescope");
      rejects "⦃ x } }" "expected adjacent closing instance braces";
      rejects "{ x ⦄" "expected right_brace");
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
  it "should preserve do statements and their source intervals" (fun () ->
      let cursor = cursor "do\n  x ← f y\n  _ <- g x\n  h x\n  x" in
      let expression = Grammar.expression cursor in
      let text = Concrete.name_text cursor.tokens in
      equal_string ~expected:"do\n  x ← f y\n  _ <- g x\n  h x\n  x"
        (text expression);
      match expression.form with
      | Concrete.Do
          ([ Do_bind first; Do_bind second; Do_then action ], Do_result result)
        ->
          equal_string ~expected:"x" (Lex.text cursor.tokens first.name);
          equal_string ~expected:"←" (Lex.text cursor.tokens first.arrow);
          equal_string ~expected:"f y" (text first.value);
          equal_string ~expected:"_" (Lex.text cursor.tokens second.name);
          equal_string ~expected:"<-" (Lex.text cursor.tokens second.arrow);
          equal_string ~expected:"g x" (text second.value);
          equal_string ~expected:"h x" (text action);
          equal_string ~expected:"x" (text result)
      | _ -> fail "the do statements were not parsed in source order");
  it "should preserve the pattern and value of a final absurd bind" (fun () ->
      let cursor = cursor "do\n  x ← m\n  whole@(()) <- f x" in
      let text = Concrete.name_text cursor.tokens in
      match (Grammar.expression cursor).form with
      | Concrete.Do ([ Do_bind _ ], Do_absurd { pattern; arrow; value }) ->
          equal_string ~expected:"whole@(())" (text pattern);
          equal_string ~expected:"<-" (Lex.text cursor.tokens arrow);
          equal_string ~expected:"f x" (text value)
      | _ -> fail "an absurd bind should be the last statement");
  it "should keep the pattern of a do bind that is not one name" (fun () ->
      let cursor = cursor "do\n  (a , b) ← f\n  c x ← g a\n  h b" in
      let expression = Grammar.expression cursor in
      let text = Concrete.name_text cursor.tokens in
      match expression.form with
      | Concrete.Do ([ Do_match pair; Do_match applied ], _) ->
          equal_string ~expected:"(a , b)" (text pair.pattern);
          equal_string ~expected:"f" (text pair.value);
          equal_string ~expected:"c x" (text applied.pattern);
          equal_string ~expected:"←" (Lex.text cursor.tokens applied.arrow);
          equal_string ~expected:"g a" (text applied.value)
      | _ -> fail "the pattern binds were not kept in source order");
  it "should keep the alternatives of a bind in a do block" (fun () ->
      let cursor =
        cursor
          "do\n\
          \  just y ← m where nothing → n\n\
          \  z ← k y\n\
          \    where suc w → w\n\
          \          zero → o\n\
          \  f z"
      in
      let text = Concrete.name_text cursor.tokens in
      match (Grammar.expression cursor).form with
      | Concrete.Do
          ( [
              Do_match { pattern; alternatives = [ nothing ]; _ };
              Do_match
                {
                  pattern = { form = Concrete.Ident; _ } as name;
                  alternatives = [ { patterns = [ successor ]; _ }; _ ];
                  _;
                };
            ],
            _ ) ->
          equal_string ~expected:"just y" (text pattern);
          equal_string ~expected:"nothing" (text (List.hd nothing.patterns));
          equal_string ~expected:"z" (text name);
          equal_string ~expected:"suc w" (text successor)
      | _ -> fail "the binds and alternatives were not kept");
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

(* [html⟦ … ⟧] under [--html-syntax]. *)
let () =
  describe "grammar markup" @@ fun it ->
  let markup text =
    let tokens =
      Lex.scan (Source.of_string ("{-# OPTIONS --html-syntax #-}\n" ^ text))
    in
    let cursor = Cursor.cursor_of tokens in
    cursor.position <- 1;
    (tokens, Grammar.expression cursor)
  in
  let root text =
    match markup text with
    | tokens, { form = Concrete.Html root; _ } -> (tokens, root)
    | _ -> failf "%S is not markup" text
  in
  let rejects text fragment =
    match markup text with
    | _ -> failf "accepted %S" text
    | exception Concrete.Error { token; message } ->
        require
          (String.length fragment <= String.length message
          && String.sub message 0 (String.length fragment) = fragment)
          (Printf.sprintf "expected %S, got %S" fragment message);
        token
  in
  it "should leave html⟦ a name without the option" (fun () ->
      let cursor = Cursor.cursor_of (Lex.scan (Source.of_string "html⟦ x ⟧")) in
      match (Grammar.expression cursor).form with
      | Concrete.Raw_app
          [ { form = Concrete.Ident; _ }; _; { form = Concrete.Ident; _ } ] ->
          ()
      | _ -> fail "html⟦ changed meaning without the option");
  it "should parse an element with attributes, text, splices, and a void child"
    (fun () ->
      let tokens, root =
        root
          "html⟦\n\
          \  <div class=\"c\" onClick={modify n suc}>\n\
          \    Count: {show n}\n\
          \    <br/>\n\
          \  </div>\n\
           ⟧"
      in
      let text token = Lex.text tokens token in
      match root.node with
      | Concrete.Html_element
          {
            tag;
            attributes =
              [
                { attribute = c; value = Concrete.Html_quoted value };
                {
                  attribute = click;
                  value =
                    Concrete.Html_braced
                      {
                        node =
                          Concrete.Html_splice
                            { form = Concrete.Raw_app [ _; _; _ ]; _ };
                        _;
                      };
                };
              ];
            children =
              Some
                [
                  { node = Concrete.Html_text count; _ };
                  { node = Concrete.Html_splice _; _ };
                  {
                    node =
                      Concrete.Html_element
                        { tag = br; attributes = []; children = None };
                    _;
                  };
                ];
          } ->
          assert_eq
            ~expected:[ "div"; "class"; "\"c\""; "onClick"; "br" ]
            (List.map text [ tag; c; value; click; br ]);
          assert_eq ~expected:(Ok (Lex.Text "Count: "))
            (Lex.literal tokens count);
          equal_string ~expected:"<" (text root.markup_first);
          equal_string ~expected:">" (text root.markup_last)
      | _ -> fail "unexpected markup tree");
  it "should parse an element as an attribute value and keep html⟦ an atom"
    (fun () ->
      match markup "f html⟦<S fallback={<p>Wait</p>}><h1>{x}</h1></S>⟧ y" with
      | ( _,
          {
            form =
              Concrete.Raw_app
                [
                  _;
                  {
                    form =
                      Concrete.Html
                        {
                          node =
                            Concrete.Html_element
                              {
                                attributes =
                                  [
                                    {
                                      value =
                                        Concrete.Html_braced
                                          {
                                            node =
                                              Concrete.Html_nested
                                                {
                                                  node = Concrete.Html_element _;
                                                  _;
                                                };
                                            _;
                                          };
                                      _;
                                    };
                                  ];
                                children = Some [ _ ];
                                _;
                              };
                          _;
                        };
                    _;
                  };
                  _;
                ];
            _;
          } ) ->
          ()
      | _ -> fail "unexpected markup tree");
  it "should report mismatched and unclosed elements at their names" (fun () ->
      let at text fragment expected =
        let token = rejects text fragment in
        let tokens =
          Lex.scan (Source.of_string ("{-# OPTIONS --html-syntax #-}\n" ^ text))
        in
        equal_string ~expected (Lex.text tokens token)
      in
      at "html⟦<div><p>a</span></div>⟧" "closing tag </span> does not match <p>"
        "span";
      at "html⟦<div><p>a</div>⟧" "closing tag </div> does not match <p>" "div";
      at "html⟦<div>a⟧" "element <div> is not closed" "div";
      at "html⟦<p>a</p><p>b</p>⟧" "html⟦ … ⟧ holds one element" "<";
      at "html⟦\n  ⟧" "html⟦ ⟧ needs an element" "html⟦";
      at "html⟦<p>{}</p>⟧" "expected an expression between" "}";
      at "html⟦<p x=y></p>⟧" "expected a string or {…}" "y";
      at "html⟦</p>⟧" "a closing tag without its element" "</";
      at "html⟦<>a</p>⟧" "closing tag </p> does not match <>" "p";
      at "html⟦<>a⟧" "fragment <> is not closed" "<");
  it "should parse fragments and bare attributes" (fun () ->
      match root "html⟦<>a<input disabled value=\"v\"/>{<>b</>}</>⟧" with
      | ( tokens,
          {
            node =
              Concrete.Html_fragment
                [
                  { node = Concrete.Html_text _; _ };
                  {
                    node =
                      Concrete.Html_element
                        {
                          attributes =
                            [
                              { attribute; value = Concrete.Html_bare };
                              { value = Concrete.Html_quoted _; _ };
                            ];
                          children = None;
                          _;
                        };
                    _;
                  };
                  {
                    node =
                      Concrete.Html_nested
                        { node = Concrete.Html_fragment [ _ ]; _ };
                    _;
                  };
                ];
            _;
          } ) ->
          equal_string ~expected:"disabled" (Lex.text tokens attribute)
      | _ -> fail "unexpected markup tree")
