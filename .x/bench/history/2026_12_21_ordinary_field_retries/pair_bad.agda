{-# OPTIONS --safe --without-K --lossy-unification #-}
module pair_bad where
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; suc)
open import Agda.Builtin.Sigma using (Σ; _,_)
Law : (Nat → Nat) → Set
Law f = (n : Nat) → f n ≡ n

Data : Set
Data = Σ (Nat → Nat) Law

data Image (f : Nat → Nat) : Law f → Set where
  made : (p : Law f) → Image f p

recorded : (x : Data) → Set
recorded (f , p) = Image f p

create : {x : Data} → recorded x → Data
create {x} _ = x

proof : recorded ((λ n → suc n) , (λ n → refl))
proof = made (λ n → refl)

result : Data
result = create proof

identity : result ≡ ((λ n → n) , (λ n → refl))
identity = refl
