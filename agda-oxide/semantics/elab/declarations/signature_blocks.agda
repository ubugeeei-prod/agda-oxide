{-# OPTIONS --safe --without-K #-}

module signature_blocks where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)

-- A postulate block holds signatures, possibly under the keywords
-- [instance] and [private]. Any other declaration is refused.

data Declaration (Name : Set) : Set where
  signature : Name → Declaration Name
  within-instance within-private :
    List (Declaration Name) → Declaration Name
  other : Declaration Name

record Postulated (Name : Set) : Set where
  constructor postulated
  field
    name : Name
    registers hidden : Bool

data Result (A : Set) : Set where
  accepted : List A → Result A
  refused : Result A

append : ∀ {A : Set} → List A → List A → List A
append [] later = later
append (x ∷ xs) later = x ∷ append xs later

both : ∀ {A} → Result A → Result A → Result A
both (accepted first) (accepted later) = accepted (append first later)
both _ _ = refused

module _ {Name : Set} where

  mutual
    postulates : (registers hidden : Bool) → List (Declaration Name) →
      Result (Postulated Name)
    postulates registers hidden [] = accepted []
    postulates registers hidden (declaration ∷ declarations) =
      both (postulates-of registers hidden declaration)
        (postulates registers hidden declarations)

    postulates-of : (registers hidden : Bool) → Declaration Name →
      Result (Postulated Name)
    postulates-of registers hidden (signature name) =
      accepted (postulated name registers hidden ∷ [])
    postulates-of registers hidden (within-instance members) =
      postulates true hidden members
    postulates-of registers hidden (within-private members) =
      postulates registers true members
    postulates-of registers hidden other = refused

  -- The two keywords commute.
  keywords-commute : ∀ registers hidden members →
    postulates-of registers hidden (within-instance (within-private members ∷ []))
      ≡ postulates-of registers hidden
          (within-private (within-instance members ∷ []))
  keywords-commute registers hidden members = refl

  both-refused : ∀ (result : Result (Postulated Name)) →
    both result refused ≡ refused
  both-refused (accepted _) = refl
  both-refused refused = refl

  -- One refused declaration refuses the block, wherever it stands.
  refuses-other : ∀ registers hidden before after →
    postulates registers hidden (append before (other ∷ after)) ≡ refused
  refuses-other registers hidden [] after = refl
  refuses-other registers hidden (declaration ∷ before) after
    rewrite refuses-other registers hidden before after =
      both-refused (postulates-of registers hidden declaration)

-- An instance keyword reaches the signatures inside it only.
_ : postulates false false
      (signature false ∷ within-instance (signature true ∷ []) ∷ signature false ∷ [])
      ≡ accepted
          (postulated false false false ∷ postulated true true false
            ∷ postulated false false false ∷ [])
_ = refl

-- Primitive types, builtin roles, and generalizable variables are covered by
-- the executable cases.
