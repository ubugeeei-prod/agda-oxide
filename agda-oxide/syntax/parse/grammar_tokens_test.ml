let require, equal_int = Test.(require, equal_int)
let assert_eq, fail = Test.(assert_eq, fail)
let expression, rejects = Grammar_support_test.(expression, rejects)

let register it =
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
      | _ -> fail "the lambda was not parsed")
