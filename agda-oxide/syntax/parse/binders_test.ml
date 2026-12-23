let require, equal_int, assert_eq, same, fail =
  Test.(require, equal_int, assert_eq, same, fail)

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
      | _ -> fail "the lambda was not parsed");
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
      rejects "(@(tactic) x : A) → A" "expected an expression")
