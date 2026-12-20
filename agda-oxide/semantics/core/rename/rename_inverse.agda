{-# OPTIONS --safe --without-K #-}

module rename_inverse where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)

-- The new value of the nested first field is copied from the earlier
-- field. Inversion reads the earlier field and the nested remainder.
module _ {a b} {A : Set a} {B : A → Set b} where
  refine : (x : A) → B x → Σ A (λ _ → Σ A B)
  refine x remainder = x , (x , remainder)

  earlier : ∀ x (remainder : B x) → fst (refine x remainder) ≡ x
  earlier x remainder = refl

  copied : ∀ x (remainder : B x) → fst (snd (refine x remainder)) ≡ x
  copied x remainder = refl

  suffix : ∀ x (remainder : B x) → snd (snd (refine x remainder)) ≡ remainder
  suffix x remainder = refl

-- The motive is inferred solely at the reconstructed pair. Reading a
-- field of q is independent of both occurrences of p in the inverse.
module Independent (p q : Σ Set (λ A → A))
                   (J : (P : Σ Set (λ A → A) → Set)
                      → P (fst p , snd p) → (a : Σ Set (λ A → A)) → P a)
                   (F : Set → Set) (k : F (fst q)) where
  example : _
  example = J (λ _ → F _) k

  result : (a : Σ Set (λ A → A)) → F (fst q)
  result = example

open import Agda.Builtin.Nat using (Nat; zero)

-- The hidden function must be inferred at a fresh record field.
-- Applying the inferred solution also checks the ordering of its arguments.
module Projected where
  record R : Set where
    field op : Nat → Nat

  pick : {f : Nat → (Nat → Nat) → Nat} (g : Nat → (Nat → Nat) → Nat)
       → ((r : R) (x : Nat) → f x (λ i → r .R.op i) ≡ g x (λ i → r .R.op i))
       → Nat
  pick {f} _ _ = f zero (λ i → i)

  result : (g : Nat → (Nat → Nat) → Nat) → Nat
  result g = pick g (λ r x → refl)

  computes : (g : Nat → (Nat → Nat) → Nat) → result g ≡ g zero (λ i → i)
  computes g = refl

-- The result hole can depend on the named argument. After matching
-- nested pairs, all three domains must still refer to that argument.
module Nested where
  T = Σ Set (λ A → Σ Set (λ B → Σ Set (λ C → A → B → C)))

  read : (p : T) → _
  read (A , B , C , f) = f

  check : (p : T) → fst p → fst (snd p) → fst (snd (snd p))
  check = read

  computes : (p : T) → check p ≡ snd (snd (snd p))
  computes p = refl

-- Inverse substitution can recover the fourth tail of a nested pair.
-- A different sibling would not be in scope for the inferred function.
module ProjectedTail where
  T = Σ Nat λ _ → Σ Nat λ _ → Σ Nat λ _ → Σ Nat λ _ → Nat

  pick : {f : Nat → Nat} →
         ((p : T) → f (snd (snd (snd (snd p)))) ≡ snd (snd (snd (snd p)))) →
         Nat → Nat
  pick {f} _ = f

  read : Nat → Nat
  read = pick (λ p → refl)

  computes : (n : Nat) → read n ≡ n
  computes n = refl
