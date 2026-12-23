{-# OPTIONS --safe --without-K #-}

module head_candidates where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)

-- An operand's type head, when it is known without checking the operand.
module Evidence (Head : Set) (same : Head → Head → Bool)
                (same-refl : ∀ h → same h h ≡ true) where
  agrees : Maybe Head → Maybe Head → Bool
  agrees (just actual) (just expected) = same actual expected
  agrees _ _ = true

  accepts : List (Maybe Head) → List (Maybe Head) → Bool
  accepts [] _ = true
  accepts (_ ∷ _) [] = false
  accepts (h ∷ hs) (t ∷ ts) with agrees h t
  ... | true = accepts hs ts
  ... | false = false

  -- What is known of an operand's true head: that head, or nothing.
  data Knows : Maybe Head → Head → Set where
    known : ∀ {h} → Knows (just h) h
    unknown : ∀ {h} → Knows nothing h

  data All₂ : List (Maybe Head) → List Head → Set where
    [] : All₂ [] []
    _∷_ : ∀ {k h ks hs} → Knows k h → All₂ ks hs → All₂ (k ∷ ks) (h ∷ hs)

  agrees-knows : ∀ {k l h} → Knows k h → Knows l h → agrees k l ≡ true
  agrees-knows {h = h} known known = same-refl h
  agrees-knows known unknown = refl
  agrees-knows unknown _ = refl

  -- The evidence never excludes the constructor whose fields the operands
  -- really have, however little is known on either side.
  keeps-the-right-one : ∀ {operands fields heads} →
    All₂ operands heads → All₂ fields heads → accepts operands fields ≡ true
  keeps-the-right-one [] [] = refl
  keeps-the-right-one (k ∷ ks) (l ∷ ls)
    rewrite agrees-knows k l = keeps-the-right-one ks ls

-- A candidate is chosen only when it is the one that is left.
module Choice {A : Set} (matches : A → Bool) where
  pick : Maybe A → List A → Maybe A
  pick selected [] = selected
  pick selected (x ∷ xs) with matches x | selected
  ... | false | _ = pick selected xs
  ... | true | nothing = pick (just x) xs
  ... | true | just _ = nothing

  two-matches : ∀ x y → matches x ≡ true → matches y ≡ true →
    pick nothing (x ∷ y ∷ []) ≡ nothing
  two-matches x y p q rewrite p | q = refl
