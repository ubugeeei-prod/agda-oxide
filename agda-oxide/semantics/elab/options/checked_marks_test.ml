let assert_eq = Test.assert_eq

let register it refusal =
  it "should recognize nested names in explicit clause patterns" (fun () ->
      let check pattern body =
        refusal "MisplacedAttributes"
          ("module M where\nf t = go t\n  where\n  go " ^ pattern ^ " = " ^ body
         ^ "\n")
      in
      let nested = "(pi a@(arg i@(info _ m) t) b)" in
      assert_eq ~expected:None (check nested "i");
      let refused = Some ("MisplacedAttributes", "@") in
      assert_eq ~expected:refused (check nested "a@(arg x y)");
      assert_eq ~expected:refused (check "(pi .(arg i@(info _ m) t) b)" "b");
      assert_eq ~expected:refused (check "(pi a@_ b)" "b"));
  it "should mark the name in a named hidden clause pattern" (fun () ->
      let check pattern =
        refusal "MisplacedAttributes"
          ("module M where\nf {xs = " ^ pattern ^ "} = xs\n")
      in
      assert_eq ~expected:None (check "all@(x ∷ xs)");
      let refused = Some ("MisplacedAttributes", "@") in
      assert_eq ~expected:refused (check "all@_");
      assert_eq ~expected:refused (check ".(all@(x ∷ xs))"));
  it "should recognize a tactic on a hidden function argument" (fun () ->
      let check ty =
        refusal "MisplacedAttributes" ("module M where\nf : " ^ ty ^ " → Nat\n")
      in
      assert_eq ~expected:None (check "{@(tactic (solve x)) n : Nat}");
      let refused = Some ("MisplacedAttributes", "@") in
      assert_eq ~expected:refused (check "(@(tactic solve) n : Nat)");
      assert_eq ~expected:refused (check "{@(tactic solve (x@_)) n : Nat}"));
  it "should mark only the outer at-sign of a typed pattern binder" (fun () ->
      let check binder =
        refusal "MisplacedAttributes"
          ("module M where\ntake : {" ^ binder ^ " : Box} → Nat\n")
      in
      assert_eq ~expected:None (check "a@(box n) b@(box m)");
      assert_eq
        ~expected:(Some ("MisplacedAttributes", "@"))
        (check "a@(box (b@(box m)))"));
  it "should distinguish a do match from attributes in the action" (fun () ->
      let check pattern action =
        refusal "MisplacedAttributes"
          ("module M where\nf = do\n  " ^ pattern ^ " ← " ^ action
         ^ "\n    where _ → fallback\n  pure x\n")
      in
      assert_eq ~expected:None (check "x@(box n)" "read");
      let refused = Some ("MisplacedAttributes", "@") in
      assert_eq ~expected:refused (check "x@(box (y@(box n)))" "read");
      assert_eq ~expected:refused (check "x@(box n)" "read (y@_)"));
  it "should recognize explicit pattern names in extended lambdas" (fun () ->
      let check pattern body =
        refusal "MisplacedAttributes"
          ("module M where\nf = read >>= λ where\n  " ^ pattern ^ " → " ^ body
         ^ "\n  x@(suc n) → x\n")
      in
      assert_eq ~expected:None (check "z@(zero)" "z");
      let refused = Some ("MisplacedAttributes", "@") in
      assert_eq ~expected:refused (check "x@(suc (y@(suc n)))" "x");
      assert_eq ~expected:refused (check "z@(zero)" "z@_"));
  it "should distinguish simple macro definitions from argument clauses"
    (fun () ->
      let check body = refusal "UselessMacro" ("module M where\n" ^ body) in
      let signed = "macro\n  f : T\n  f = t\n" in
      let unsigned = "macro\n  g x = t x\n" in
      assert_eq ~expected:None (check "macro g = t\n");
      assert_eq ~expected:None (check signed);
      List.iter
        (fun body ->
          assert_eq ~expected:(Some ("UselessMacro", "macro")) (check body))
        [ unsigned; signed ^ unsigned ]);
  it "should check quantities and named absurd patterns in nested blocks"
    (fun () ->
      let check flag body = refusal flag ("module M where\n" ^ body) in
      assert_eq ~expected:None
        (check "MisplacedAttributes" "private variable\n  @0 A : Set\n");
      let method_ body =
        check "MisplacedAttributes"
          ("record R : Set₁ where\n  field A : Set\n  " ^ body ^ "\n")
      in
      assert_eq ~expected:None (method_ "f : (@0 A → A) → A");
      assert_eq
        ~expected:(Some ("MisplacedAttributes", "@"))
        (method_ "f (x@_) = x");
      let flag = "AbsurdPatternRequiresAbsentRHS" in
      let branch rhs =
        check flag ("f : E → B\nf = keep λ { ()" ^ rhs ^ " }\n")
      in
      assert_eq ~expected:None (branch "");
      assert_eq ~expected:(Some (flag, "(")) (branch " → yes");
      let clause = "opaque\n  f : {x : E} → E\n  f {x = ()}" in
      assert_eq ~expected:None (check flag (clause ^ "\n"));
      assert_eq ~expected:(Some (flag, "(")) (check flag (clause ^ " = f\n")))
