let accepts, rejects = Source_cases.(accepts, rejects)

let shared =
  {|open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
subst : {A : Set} (P : A → Set) {x y : A} → x ≡ y → P x → P y
subst P refl p = p
cong : {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl
|}

let register it =
  it "should learn a lambda motive's hidden parameters from the proof"
    (fun () ->
      accepts ~bare:true
        (shared
       ^ {|test : (f g : {n : Nat} → n ≡ n) →
       _≡_ {A = {n : Nat} → n ≡ n} f g → f {0} ≡ g {0}
test f g equation = cong (λ h → h {0}) equation
|}
        ));
  it "should transport along a proof that fixes both endpoints" (fun () ->
      accepts ~bare:true
        (shared
       ^ {|test : (m n : Nat) → m ≡ n → suc m ≡ suc m → suc m ≡ suc n
test m n equation proof = subst (λ k → suc m ≡ suc k) equation proof
|}
        ));
  it "should refuse a proof between other endpoints" (fun () ->
      rejects ~bare:true
        (shared
       ^ {|test : (m n : Nat) → n ≡ m → suc m ≡ suc m → suc m ≡ suc n
test m n equation proof = subst (λ k → suc m ≡ suc k) equation proof
|}
        )
        "suc m ≡ suc m !=< suc m ≡ suc n")
