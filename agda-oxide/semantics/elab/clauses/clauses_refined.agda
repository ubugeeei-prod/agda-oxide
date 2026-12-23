{-# OPTIONS --safe --without-K #-}

module clauses_refined where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)

_or_ : Bool → Bool → Bool
true or _ = true
false or b = b

any : {A : Set} → (A → Bool) → List A → Bool
any p [] = false
any p (x ∷ xs) = p x or any p xs

or-swap : ∀ a b c d → ((a or b) or (c or d)) ≡ ((a or c) or (b or d))
or-swap true b c d = refl
or-swap false true true d = refl
or-swap false true false d = refl
or-swap false false true d = refl
or-swap false false false d = refl

cong-or : ∀ a {b c} → b ≡ c → (a or b) ≡ (a or c)
cong-or a refl = refl

trans : {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

-- Comparing a clause with every earlier one looks at the first argument and
-- at the rest of each. The tree asks all earlier clauses about the first
-- argument, then all of them about the rest.
module Split {Clause : Set} (first rest : Clause → Bool) where
  separate : ∀ earlier →
    any (λ c → first c or rest c) earlier ≡ (any first earlier or any rest earlier)
  separate [] = refl
  separate (c ∷ cs) =
    trans (cong-or (first c or rest c) (separate cs))
      (or-swap (first c) (rest c) (any first cs) (any rest cs))

-- A position remembers only whether some earlier clause splits it. That
-- answers for a later clause with a variable there.
module Position {Clause : Set} (splits : Clause → Bool) where
  remember : Bool → Clause → Bool
  remember seen c = seen or splits c

  or-assoc : ∀ a b c → ((a or b) or c) ≡ (a or (b or c))
  or-assoc true b c = refl
  or-assoc false b c = refl

  fold : Bool → List Clause → Bool
  fold seen [] = seen
  fold seen (c ∷ cs) = fold (remember seen c) cs

  or-false : ∀ a → (a or false) ≡ a
  or-false true = refl
  or-false false = refl

  sym : {x y : Bool} → x ≡ y → y ≡ x
  sym refl = refl

  complete : ∀ seen cs → fold seen cs ≡ (seen or any splits cs)
  complete seen [] = sym (or-false seen)
  complete seen (c ∷ cs) =
    trans (complete (remember seen c) cs)
      (or-assoc seen (splits c) (any splits cs))
