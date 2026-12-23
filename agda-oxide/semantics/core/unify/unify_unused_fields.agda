{-# OPTIONS --safe --without-K #-}

module unify_unused_fields where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)

-- An unknown applied to a pair and to its second field. Eta gives the pair
-- as its two fields, so when the result uses only the first field the second
-- one, and with it the extra argument, can be dropped.
module _ {A B C : Set} (result : A → C) where
  solution : Σ A (λ _ → B) → B → C
  solution p _ = result (fst p)

  solves : (p : Σ A (λ _ → B)) → solution p (snd p) ≡ result (fst p)
  solves p = refl

  ignores : (p : Σ A (λ _ → B)) (x y : B) → solution p x ≡ solution p y
  ignores p x y = refl

-- The same holds one record deeper. A use of the whole inner pair mentions
-- both of its fields, so only a result reading a sibling allows the drop.
module _ {A B C D : Set} (result : A → B → D) where
  Outer : Set
  Outer = Σ A (λ _ → Σ B (λ _ → C))

  nested : Outer → C → D
  nested p _ = result (fst p) (fst (snd p))

  solves-nested : (p : Outer) →
                  nested p (snd (snd p)) ≡ result (fst p) (fst (snd p))
  solves-nested p = refl

-- The first field cannot come from its sibling, so the bare pair supplies it.
module Input where
  pick : {f : Σ Nat (λ _ → Nat) → Nat → Nat} →
         ((p : Σ Nat (λ _ → Nat)) → f p (snd p) ≡ fst p) →
         Σ Nat (λ _ → Nat) → Nat → Nat
  pick {f} _ = f

  first : (p : Σ Nat (λ _ → Nat)) (x : Nat) →
          pick {f = λ q _ → fst q} (λ q → refl) p x ≡ fst p
  first p x = refl
