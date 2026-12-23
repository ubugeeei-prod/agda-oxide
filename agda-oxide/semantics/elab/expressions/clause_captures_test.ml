let accepts, rejects = Source_cases.(accepts, rejects)

let shared =
  {|open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
|}

let register it =
  it "should transport the enclosing variable that a clause returns" (fun () ->
      accepts ~bare:true
        (shared
       ^ {|test : {A : Set} (P : A → Set) (x y : A) → x ≡ y → P x → P y
test P x y equation proof rewrite equation = proof
|}
        ));
  it "should transport the evidence that a clause passes on" (fun () ->
      accepts ~bare:true
        (shared
       ^ {|same : {A : Set} (P : A → Set) {x : A} → P x → P x
same P proof = proof
test : {A : Set} (P : A → Set) (x y : A) → x ≡ y → P x → P y
test P x y equation proof rewrite equation = same P proof
|}
        ));
  it "should not take a lambda's own variable for enclosing evidence" (fun () ->
      accepts ~bare:true
        (shared
       ^ {|apply : {A B : Set} → (A → B) → A → B
apply f x = f x
test : (x y : Nat) → x ≡ y → Nat → Nat
test x y equation proof rewrite equation = apply (λ proof → proof) y
|}
        ));
  it "should keep the original proof in scope while rewriting dependent types"
    (fun () ->
      let options = "{-# OPTIONS --without-K #-}\n" in
      accepts ~options
        {|
data Check : (n : ℕ) → n ≡ zero → Set where
  ok : Check zero refl

prove : (n : ℕ) (p : n ≡ zero) → Check n p
prove n p rewrite p = ok

lift : (n : ℕ) (p : n ≡ zero) → (ℕ → Check n p) → Check n p
lift n p f rewrite p = f 0

reuse : (n : ℕ) (p : n ≡ zero) → Check n p
reuse n p rewrite p = (λ (_ : Check n p) → ok) (prove n p)

result : prove zero refl ≡ ok
result = refl
|};
      rejects ~options
        {|
bad : (n : ℕ) → n ≡ zero → zero ≡ zero
bad n p rewrite p = p
|} "!=<")
