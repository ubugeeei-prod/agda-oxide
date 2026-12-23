{-# OPTIONS --safe --without-K #-}

module missing_signatures where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat; _==_)

_∨_ : Bool → Bool → Bool
true ∨ _ = true
false ∨ b = b

member : Nat → List Nat → Bool
member x [] = false
member x (y ∷ ys) = (x == y) ∨ member x ys

-- Whether the left-hand side of a clause mentions a declared part.
mentions : List Nat → List Nat → Bool
mentions declared [] = false
mentions declared (part ∷ parts) = member part declared ∨ mentions declared parts

∨-right : ∀ a {b} → b ≡ true → (a ∨ b) ≡ true
∨-right true _ = refl
∨-right false b = b

-- The search errs towards finding nothing: a clause that is given to a name
-- stays so when the file declares more names.
monotone : ∀ name declared clause →
  mentions declared clause ≡ true → mentions (name ∷ declared) clause ≡ true
monotone name declared (part ∷ parts) found
  with part == name | member part declared
... | true | _ = refl
... | false | true = refl
... | false | false = monotone name declared parts found
