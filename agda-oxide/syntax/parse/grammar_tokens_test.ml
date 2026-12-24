let fail = Test.fail
let expression, rejects = Grammar_support_test.(expression, rejects)

let register it =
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
  it "should read flat domains and binders" (fun () ->
      List.iter
        (fun source ->
          match (expression source).form with
          | Concrete.Pi ([ { Concrete.erasure = Some erasure; _ } ], _) ->
              if not (Concrete.is_flat (Some erasure)) then
                fail "the binder is not flat"
          | _ -> fail "the flat binder was lost")
        [ "(@♭ x : A) → B"; "{@flat x : A} → B" ]);
  it "should reject unknown quantities and incomplete annotations" (fun () ->
      rejects "@1 A → A" "unsupported syntax: expected @0 or @erased";
      rejects "(@linear x : A) → A" "unsupported syntax: expected @0 or @erased";
      rejects "@0 A" "expected arrow";
      rejects "λ {@0} → A" "expected a hidden binder name";
      rejects "λ (@erased) → A" "expected a hidden binder name")
