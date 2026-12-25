{-# OPTIONS --safe --without-K #-}

module unify_pair_solutions where

open import Agda.Builtin.Nat using (zero; suc) renaming (Nat to ℕ)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_)

-- The law supplies the two projections of r. The inferred operation
-- must also compute when given the fields as separate arguments.
module WrappedPair where
  record Pair : Set where
    constructor pair
    field
      fst snd : ℕ
  open Pair using (fst; snd)

  -- Rebuilding an eta pair before observing a line preserves its value
  -- at every coordinate, including the two endpoints.
  replay : ∀ {I A : Set} (line : Pair → I → A) (x : Pair) (i : I) →
           line (pair (fst x) (snd x)) i ≡ line x i
  replay line x i = refl

  -- When both projected equations compare the same two pairs, eta
  -- determines the original value without a choice of new fields.
  projections : (p q : Pair) → fst p ≡ fst q → snd p ≡ snd q → p ≡ q
  projections (pair a b) (pair .a .b) refl refl = refl

  data Wrapped : Set where
    wrap : Pair → Wrapped

  pick : (F : ℕ → ℕ → Wrapped) → ((r : Pair) → F (fst r) (snd r) ≡ wrap r) → Wrapped
  pick F law = F 0 1

  result : Wrapped
  result = pick _ (λ r → refl)

  computes : result ≡ wrap (pair 0 1)
  computes = refl

  swapped : Wrapped
  swapped = flip _ (λ r → refl)
    where
      flip : (F : ℕ → ℕ → Wrapped) → ((r : Pair) → F (snd r) (fst r) ≡ wrap r) → Wrapped
      flip F law = F 0 1

  swapped-computes : swapped ≡ wrap (pair 1 0)
  swapped-computes = refl

  -- A second constructor can store the original pair in either field.
  data Tagged : Set where
    left : Σ Pair (λ _ → ℕ) → Tagged
    right : Σ ℕ (λ _ → Pair) → Tagged

  choose : (tag : Pair → Tagged) (F : ℕ → ℕ → Tagged) →
           ((r : Pair) → F (fst r) (snd r) ≡ tag r) → Tagged
  choose tag F law = F 1 2

  first last : Tagged
  first = choose (λ r → left (r , 0)) _ (λ r → refl)
  last = choose (λ r → right (0 , r)) _ (λ r → refl)

  first-computes : first ≡ left (pair 1 2 , 0)
  first-computes = refl

  last-computes : last ≡ right (0 , pair 1 2)
  last-computes = refl

  -- A rigid function can also observe the whole record. The inferred
  -- family must supply both fields in declaration order.
  apply : (g : Pair → ℕ) (F : ℕ → ℕ → ℕ) →
          ((r : Pair) → F (fst r) (snd r) ≡ g r) → ℕ
  apply g F law = F 2 3

  inferred : (g : Pair → ℕ) → ℕ
  inferred g = apply g _ (λ r → refl)

  inferred-computes : (g : Pair → ℕ) → inferred g ≡ g (pair 2 3)
  inferred-computes g = refl

  -- The split on fst p waits for a constructor. Inferring the family
  -- must preserve p itself as the second argument of the call.
  mix : ℕ → Pair → ℕ
  mix zero p = fst p
  mix (suc n) p = snd p

  blocked : ℕ
  blocked = apply (λ p → mix (fst p) p) _ (λ r → refl)

  blocked-computes : blocked ≡ 3
  blocked-computes = refl

  -- The trailing argument and the binder introduced by the function
  -- type remain independent of the two fields in the inverse.
  rebuild-family : (Pair → ℕ → ℕ → Set) → ℕ → ℕ → ℕ → Set
  rebuild-family Q x y k = (n : ℕ) → Q (pair x y) k n

  under-binder : (Q : Pair → ℕ → ℕ → Set) (r : Pair) (k : ℕ) →
                 rebuild-family Q (fst r) (snd r) k ≡ ((n : ℕ) → Q r k n)
  under-binder Q r k = refl

  -- Recover the pair itself, including through a projected call
  -- whose definition is still pending at the use site.
  rebuild : (F : ℕ → ℕ → Pair) → ((r : Pair) → F (fst r) (snd r) ≡ r) → Pair
  rebuild F law = F 3 5

  rebuilt : rebuild _ (λ r → refl) ≡ pair 3 5
  rebuilt = refl

  -- The two projections may arrive together under a different record.
  -- A left inverse inferred on these images computes at arbitrary inputs.
  Packed = Σ ℕ (λ _ → ℕ)

  recover : (to : Pair → Packed) (back : Packed → Pair) →
            ((r : Pair) → back (to r) ≡ r) → Packed → Pair
  recover to back law = back

  unpacked : (a b : ℕ) →
    recover (λ r → fst r , snd r) _ (λ r → refl) (a , b) ≡ pair a b
  unpacked a b = refl

  reversed : (a b : ℕ) →
    recover (λ r → snd r , fst r) _ (λ r → refl) (a , b) ≡ pair b a
  reversed a b = refl

  mutual
    observe : Pair → Pair

    through : (F : ℕ → ℕ → ℕ) →
              ((r : Pair) → F (snd r) (fst r) ≡ fst (observe r)) → ℕ
    through F law = F 3 5

    chosen : ℕ
    chosen = through _ (λ r → refl)

    observe r = r

  ordered : chosen ≡ 5
  ordered = refl

-- The projections of one finished call, given to unknown fields, rebuild
-- the value of the call. No other choice of the two fields does.
module NamedFields {A : Set} {B : A → Set} {I : Set} (call : I → Σ A B) where
  first : I → A
  first i = Σ.fst (call i)

  second : (i : I) → B (first i)
  second i = Σ.snd (call i)

  rebuilt : (i : I) → (first i , second i) ≡ call i
  rebuilt i = refl

  only : (i : I) (x : A) (y : B x) → (x , y) ≡ call i →
         (x , y) ≡ (first i , second i)
  only i x y law = law
