{-# OPTIONS --safe --without-K #-}

module nat_erased_calls where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)

infixr 5 _++_

_++_ : ∀ {A : Set} → List A → List A → List A
[] ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

_or_ : Bool → Bool → Bool
true or _ = true
false or b = b

-- Code with calls of one definition, by their arguments, around other code.
data Code (A : Set) : Set where
  leaf : Code A
  call : A → Code A → Code A
  both : Code A → Code A → Code A

module _ {A : Set} where

  -- Every call in evaluation order, an outer call before its operands.
  arguments : Code A → List A
  arguments leaf = []
  arguments (call x e) = x ∷ arguments e
  arguments (both e f) = arguments e ++ arguments f

  mentions : Code A → Bool
  mentions leaf = false
  mentions (call _ _) = true
  mentions (both e f) = mentions e or mentions f

  nonempty : List A → Bool
  nonempty [] = false
  nonempty (_ ∷ _) = true

  joined : ∀ xs ys → nonempty (xs ++ ys) ≡ (nonempty xs or nonempty ys)
  joined [] ys = refl
  joined (_ ∷ _) ys = refl

  -- Code mentions the definition exactly when it has a first call, whose
  -- arguments fix the strides of a fold.
  agree : ∀ e → nonempty (arguments e) ≡ mentions e
  agree leaf = refl
  agree (call _ _) = refl
  agree (both e f)
    rewrite joined (arguments e) (arguments f) | agree e | agree f = refl
