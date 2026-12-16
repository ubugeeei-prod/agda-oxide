{-# OPTIONS --safe --without-K #-}

module unify_calls where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat; zero; suc; _==_)

-- A retained call keeps the head and arguments of a definition beside its
-- unfolded value. The unfolded value is a function of the head and the
-- arguments. A read-only check that finds the same head and arguments
-- therefore proves the two unfolded values equal by congruence, without
-- comparing them. A failed check proves nothing; conversion then compares
-- the unfolded values. The model abstracts the argument check by a
-- boolean test that is sound for equality.
module Congruence
  (Argument Value : Set)
  (unfold : Nat → List Argument → Value)
  (same-argument : Argument → Argument → Bool)
  (sound : ∀ x y → same-argument x y ≡ true → x ≡ y)
  where

  same-spine : List Argument → List Argument → Bool
  same-spine [] [] = true
  same-spine (x ∷ xs) (y ∷ ys) with same-argument x y
  ... | true = same-spine xs ys
  ... | false = false
  same-spine [] (_ ∷ _) = false
  same-spine (_ ∷ _) [] = false

  same-call : Nat → List Argument → Nat → List Argument → Bool
  same-call f xs g ys with f == g
  ... | true = same-spine xs ys
  ... | false = false

  head-sound : ∀ f g → (f == g) ≡ true → f ≡ g
  head-sound zero zero _ = refl
  head-sound (suc f) (suc g) p with head-sound f g p
  ... | refl = refl
  head-sound zero (suc _) ()
  head-sound (suc _) zero ()

  cong-cons : ∀ {x y : Argument} {xs ys} → x ≡ y → xs ≡ ys →
              x ∷ xs ≡ y ∷ ys
  cong-cons refl refl = refl

  spine-sound : ∀ xs ys → same-spine xs ys ≡ true → xs ≡ ys
  spine-sound [] [] _ = refl
  spine-sound (x ∷ xs) (y ∷ ys) p with same-argument x y in check
  ... | true = cong-cons (sound x y check) (spine-sound xs ys p)
  spine-sound (x ∷ xs) (y ∷ ys) () | false
  spine-sound [] (_ ∷ _) ()
  spine-sound (_ ∷ _) [] ()

  -- The shortcut in conversion: equal heads and arguments give equal
  -- unfolded values.
  call-sound : ∀ f xs g ys → same-call f xs g ys ≡ true →
               unfold f xs ≡ unfold g ys
  call-sound f xs g ys p with f == g in heads
  call-sound f xs g ys p | true with head-sound f g heads | spine-sound xs ys p
  ... | refl | refl = refl
  call-sound f xs g ys () | false

-- A dependent pair whose second component itself expands to a record.
-- The model assumes the fields came from the same argument in order.
module RecordArgument
  (A : Set) (B : A → Set) (C : (a : A) → B a → Set) where

  record Fields (a : A) : Set where
    constructor fields
    field
      point : B a
      evidence : C a point

  record Object : Set where
    constructor object
    field
      carrier : A
      structure : Fields carrier

  expand : Object → Object
  expand x = object (Object.carrier x)
    (fields (Fields.point (Object.structure x))
            (Fields.evidence (Object.structure x)))

  contract : (x : Object) → expand x ≡ x
  contract x = refl

  under-call : {Y : Set} (f : Object → Y) (x : Object) → f (expand x) ≡ f x
  under-call f x = refl
