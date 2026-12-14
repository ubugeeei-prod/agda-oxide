{-# OPTIONS --safe --without-K #-}

module glue_centre where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import glue using (Outcome; spend)

-- The symbolic result of applying the right fibre proof. The transported
-- operand is opaque even if it happens to be a constructor. The other
-- fields can contain any value, including another occurrence of it.
data Shape : Set where
  moved unknown : Shape
  pair : Shape → Shape → Shape

data Value : Set where
  atom : Nat → Value
  fields : Value → Value → Value

data Tracks (input : Value) : Shape → Value → Set where
  here : Tracks input moved input
  ignored : ∀ {v} → Tracks input unknown v
  parts : ∀ {a b x y} → Tracks input a x → Tracks input b y →
    Tracks input (pair a b) (fields x y)

centre : Value → Value
centre (fields (fields x _) _) = x
centre other = other

-- The continuation can still report a blocker. The guard supplies the
-- shape relation, an effect-free charge and sufficient depth. The model
-- makes no assumption on the forward call that produced the input.
preserves-centre :
  ∀ {input result : Value} {a b : Shape} →
  Tracks input (pair (pair moved a) b) result →
  ∀ (work remaining : Nat) (k : Value → Nat → Outcome) →
  spend work (work + remaining) (k (centre result)) ≡ k input remaining
preserves-centre (parts (parts here _) _) zero n k = refl
preserves-centre evidence (suc w) n k =
  preserves-centre evidence w n k
