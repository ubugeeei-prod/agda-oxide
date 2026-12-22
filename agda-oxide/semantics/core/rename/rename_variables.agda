{-# OPTIONS --safe --without-K #-}

module rename_variables where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc; _==_)

-- Model the membership of each free slot in the growing accumulator.
Support : Set
Support = Nat → Bool

union : Bool → Bool → Bool
union true _ = true
union false b = b

_∪_ : Support → Support → Support
(left ∪ right) slot = union (left slot) (right slot)

-- A completed visit records every free slot of an application.
-- A later visit at the same depth sees the same support, even after
-- other applications have added slots to the accumulator.
skip-completed : ∀ (seen body later : Support) slot →
  (body ∪ (later ∪ (body ∪ seen))) slot ≡ (later ∪ (body ∪ seen)) slot
skip-completed seen body later slot with body slot | later slot
... | true  | true  = refl
... | true  | false = refl
... | false | true  = refl
... | false | false = refl

-- A variable below a new binder can cease to be free. The cache
-- key must include the depth even for physically identical syntax.
free : (depth index : Nat) → Support
free zero index slot = index == slot
free (suc depth) zero slot = false
free (suc depth) (suc index) slot = free depth index slot

free-at-root : free zero zero zero ≡ true
free-at-root = refl

bound-under-lambda : free (suc zero) zero zero ≡ false
bound-under-lambda = refl
