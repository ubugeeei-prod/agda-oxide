{-# OPTIONS --safe --without-K #-}

module unify_rigid_pairs where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)

-- A call that splits a pair can depend on a local variable through the
-- second field alone when the first is already in scope. A second field that
-- ignores the variable leaves the result independent of it.
module Restricted {A Local Result : Set} {B : A → Set}
                  (read : Σ A B → Result) (first : A) where
  independent : (part : Local → B first) (kept : B first) →
    ((x : Local) → part x ≡ kept) →
    (x : Local) → read (first , part x) ≡ read (first , kept)
  independent part kept ignores x = step (ignores x)
    where
    step : ∀ {left right : B first} → left ≡ right →
           read (first , left) ≡ read (first , right)
    step refl = refl

-- Three projections cover a nested pair, so a function of the three can
-- rebuild the receiver of a constructor.
module Nested {A : Set} {B : A → Set} {C : (a : A) → B a → Set}
              {Wrapped : Set} (wrap : Σ A (λ a → Σ (B a) (C a)) → Wrapped) where
  rebuild : (a : A) (b : B a) → C a b → Wrapped
  rebuild a b c = wrap (a , (b , c))

  solves : (p : Σ A (λ a → Σ (B a) (C a))) →
           rebuild (fst p) (fst (snd p)) (snd (snd p)) ≡ wrap p
  solves p = refl

-- If one field of a pair is copied and the other extended by a constructor
-- over the original sibling, the pair is a function of the original one.
module Extended {A B : Set} (extend : B → A → A) where
  target : B → Σ A (λ _ → B) → Σ A (λ _ → B)
  target payload p = extend payload (fst p) , snd p

  first : ∀ payload p → fst (target payload p) ≡ extend payload (fst p)
  first payload p = refl

  second : ∀ payload p → snd (target payload p) ≡ snd p
  second payload p = refl
