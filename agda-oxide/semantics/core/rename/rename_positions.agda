{-# OPTIONS --safe --without-K #-}

module rename_positions where

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)

cong : ∀ {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

-- The code of a path of binary projections, last projection first: a
-- leading one, then one bit for each projection from the receiver.
bit : Bool → Nat → Nat
bit false n = n
bit true n = suc n

double : Nat → Nat
double zero = zero
double (suc n) = suc (suc (double n))

code : List Bool → Nat
code [] = 1
code (side ∷ path) = bit side (double (code path))

-- Shifting a code right by one bit gives the preceding path.
half : Nat → Nat
half zero = zero
half (suc zero) = zero
half (suc (suc n)) = suc (half n)

half-bit : ∀ side n → half (bit side (double n)) ≡ n
half-bit false zero = refl
half-bit true zero = refl
half-bit false (suc n) = cong suc (half-bit false n)
half-bit true (suc n) = cong suc (half-bit true n)

parent : ∀ side path → half (code (side ∷ path)) ≡ code path
parent side path = half-bit side (code path)

-- Paths with a common prefix read the same component. An argument that is a
-- pair therefore overlaps both of its components, but the two components can
-- be given independently.
module _ {A B : Set} where
  rebuild : (p : Σ A (λ _ → B)) → (fst p , snd p) ≡ p
  rebuild p = refl

  independent : (x : A) (y : B) →
    Σ (Σ A (λ _ → B)) λ p → Σ (fst p ≡ x) λ _ → snd p ≡ y
  independent x y = (x , y) , (refl , refl)
