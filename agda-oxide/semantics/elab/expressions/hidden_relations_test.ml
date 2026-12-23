let accepts, rejects = Source_cases.(accepts, rejects)

let shared =
  {|open import Agda.Primitive using (Level)
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Equality using (_≡_; refl)
sym : {ℓ : Level} {A : Set ℓ} {x y : A} → x ≡ y → y ≡ x
sym refl = refl
trans : {ℓ : Level} {A : Set ℓ} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q
flip : {A : Set} (R : A → A → Set) → ({x y : A} → R x y → R y x) →
  (x y : A) → R x y → R y x
flip R law x y = law
chain : {A : Set} {R : A → A → Set} → ({x y z : A} → R x y → R y z → R x z) →
  {x y z : A} → R x y → R y z → R x z
chain law = law
|}

let register it =
  it "should pass a polymorphic law of a known relation" (fun () ->
      accepts ~bare:true
        (shared
       ^ "test : (m n : Nat) → m ≡ n → n ≡ m\ntest m n = flip _≡_ sym m n\n"));
  it "should pass a polymorphic law with successive premises" (fun () ->
      accepts ~bare:true
        (shared
       ^ {|test : {x y z : Nat} → x ≡ y → y ≡ z → x ≡ z
test p q = chain {R = _≡_} trans p q
|}
        ));
  it "should refuse a law of another shape" (fun () ->
      rejects ~bare:true
        (shared
       ^ {|test : {x y z : Nat} → x ≡ y → y ≡ z → x ≡ z
test p q = chain {R = _≡_} sym p q
|}
        )
        "!=<")
