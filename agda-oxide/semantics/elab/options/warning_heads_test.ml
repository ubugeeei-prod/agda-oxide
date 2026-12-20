let assert_eq = Test.assert_eq

let register it refusal =
  it "should distinguish forced arguments from changed projection syntax"
    (fun () ->
      let flag = "WithClauseProjectionFixityMismatch" in
      let check parent child =
        refusal flag
          ("module M where\nf : A → A\n" ^ parent ^ " with view x\n" ^ child
         ^ " | z = x\n")
      in
      assert_eq ~expected:None (check "f x" "f .zero");
      assert_eq ~expected:None (check "f x" "f {n = n} .(suc x)");
      let mismatch = Some (flag, ".") in
      let nested head =
        refusal flag
          ("module M where\nf : A → B\nf x .proj with view x\n"
         ^ "f x .proj | yes with other x\n... | y = x\n" ^ head ^ " | no = x\n"
          )
      in
      assert_eq ~expected:None (nested "f x .proj");
      assert_eq ~expected:mismatch (nested "proj (f x)");
      assert_eq ~expected:mismatch (check "f x" "f .zero .proj");
      assert_eq ~expected:mismatch (check "f .proj" "proj f");
      assert_eq ~expected:mismatch (check "proj f" "f .proj"));
  it "should follow a repeated plain head through nested opaque with clauses"
    (fun () ->
      let flag = "WithClauseProjectionFixityMismatch" in
      let check head =
        refusal flag
          ({|module M where
opaque
  f : A → A
  f x with view x
  f x | yes with other x
  |}
         ^ head ^ {| | yes | y = y
  f x | no = x
g : B
g .proj = a
|})
      in
      assert_eq ~expected:None (check "f x");
      assert_eq ~expected:(Some (flag, ".")) (check "f x .proj"));
  it "should follow a hidden pattern after a base case through nested splits"
    (fun () ->
      let flag = "WithClauseProjectionFixityMismatch" in
      let check head =
        refusal flag
          ({|module M where
r : R
r .val = zero
f : Nat → {n : Nat} → Nat
f x {n = zero} = zero
f x {n = suc k} with x
f x {n = suc k} | zero = zero
f x {n = suc k} | suc y with k
|}
         ^ head ^ " | suc y | zero = x\n")
      in
      assert_eq ~expected:None (check "f x {n = suc k}");
      let changed = Some (flag, ".") in
      assert_eq ~expected:changed (check "f x {n = suc k} .proj");
      assert_eq ~expected:changed (check "proj (f x {n = suc k})"));
  it "should check split arguments and subsequent with heads independently"
    (fun () ->
      let flag = "WithClauseProjectionFixityMismatch" in
      let check first second =
        refusal flag
          ({|module M where
r : R
r .val = zero
f : {p : P} → Nat → Nat
f {p} x with p x | view x
|}
         ^ first ^ {| | yes | y = y
f {p} (suc n) with p n | view n
|} ^ second
         ^ " | no | _ = n\n")
      in
      let split = "f (suc n)" and repeated = "f {p} (suc n)" in
      assert_eq ~expected:None (check split repeated);
      let mismatch = Some (flag, ".") in
      assert_eq ~expected:mismatch (check "f {p} .val" repeated);
      assert_eq ~expected:mismatch (check "f (suc n) .val" repeated);
      assert_eq ~expected:mismatch (check split "val (f {p} (suc n))"))
