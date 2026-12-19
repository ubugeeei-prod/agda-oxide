let require, equal_int, equal_string = Test.(require, equal_int, equal_string)
let assert_eq, fail = Test.(assert_eq, fail)

let cursor, expression, rejects =
  Grammar_support_test.(cursor, expression, rejects)

let register it =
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
  it "should retain unrestricted quantities on grouped lambda patterns"
    (fun () ->
      (match (expression "λ (@ω x y p@(a , b) (c , d)) → p").form with
      | Concrete.Lambda ([ x; y; named; pair ], _) ->
          List.iter
            (fun (binding : Concrete.binding) ->
              match binding.erasure with
              | Some { quantity = Omega; _ } -> ()
              | _ -> fail "missing unrestricted quantity")
            [ x; y; named; pair ];
          equal_int ~expected:1 (List.length named.names);
          assert_eq ~expected:[] pair.names;
          require
            (Option.is_some named.pattern && Option.is_some pair.pattern)
            "missing pair patterns"
      | _ -> fail "grouped patterns");
      rejects "∀ (@ω (a , b)) → A" "expected a binder name";
      rejects "λ (@0 (a , b)) → a" "expected a binder name");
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
      rejects "λ { () ) }" "expected a lambda clause arrow")
