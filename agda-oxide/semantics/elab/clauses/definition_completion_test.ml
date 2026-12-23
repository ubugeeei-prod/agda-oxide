let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it "should check both nested point endpoints after terminating the recursor"
    (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let count left right value =
        {|open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Nat

data T : Set where
  leaf : T
  node : T → T
  step : (x : T) → |}
        ^ left ^ " ≡ " ^ right
        ^ {|

count : T → Nat
count leaf = zero
count (node x) = suc (count x)
count (step x i) = |}
        ^ value ^ "\n"
      in
      let twice = "node (node x)" and two = "suc (suc (count x))" in
      accepts ~options ~bare:true (count twice twice two);
      let reject = rejects ~options ~bare:true in
      reject (count twice twice "suc (count x)") "at the endpoint i0";
      reject (count twice "node x" two) "unsolved constraint";
      reject (count "node x" twice two) "unsolved constraint";
      reject (count twice twice "suc (suc zero)") "unsolved constraint";
      reject
        (count twice twice "suc (suc (count (step x i)))")
        "termination checking failed";
      reject (count twice twice "suc (suc _)") "unsolved metavariable");
  it "should infer a forward signature from a later clause of its mutual block"
    (fun () ->
      let declarations = "f : _ → Bool\ng : ℕ → Bool\n" in
      accepts (declarations ^ "f _ = true\ng n = f n\n");
      accepts
        (declarations ^ "h : ℕ → Bool\nf _ = true\nh _ = true\ng n = f n\n");
      rejects (declarations ^ "f _ = true\ng n = f (f n)\n") "Nat !=< Bool");
  it "should wait for the split that makes a projected argument neutral"
    (fun () ->
      let source target proof clauses =
        Printf.sprintf
          {|
open import Agda.Builtin.Nat using (Nat; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst)

subst : ∀ {x y : Nat} → (P : Nat → Set) → x ≡ y → P x → P y
subst P refl p = p
postulate R : Nat → Nat → Set

mutual
  go : Nat → Σ Nat (λ _ → Nat)
  f : (k n : Nat) → fst (go k) ≡ 0 → R n (fst (go k)) → R n %s
  f k n eq r = subst (λ x → R _ x) eq %s
  %s
|}
          target proof clauses
      in
      let split = "go 0 = 0 , 0\n  go (suc k) = go k" in
      accepts ~bare:true (source "0" "r" split);
      let reject = rejects ~bare:true in
      reject (source "0" "r" "go k = 0 , 0") "unsolved metavariable";
      reject (source "0" "_" split) "unsolved metavariable";
      reject (source "1" "r" split) "!=<";
      reject
        (source "0" "r" "go 0 = 0 , 0\n  go (suc k) = go (suc k)")
        "termination checking failed")
