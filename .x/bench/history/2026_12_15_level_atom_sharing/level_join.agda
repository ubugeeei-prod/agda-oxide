{-# OPTIONS --safe --without-K #-}

module level_join where

open import Agda.Primitive using (Level; lsuc; _⊔_)
open import Agda.Builtin.Equality using (_≡_; refl)

dominated : (a b c d : Level) →
  ((lsuc a ⊔ lsuc b ⊔ lsuc c ⊔ lsuc d) ⊔ (a ⊔ b ⊔ c ⊔ d)) ≡
  (lsuc a ⊔ lsuc b ⊔ lsuc c ⊔ lsuc d)
dominated a b c d = refl

raised : (a b c : Level) →
  ((a ⊔ lsuc b ⊔ c) ⊔ lsuc (lsuc b)) ≡ (a ⊔ lsuc (lsuc b) ⊔ c)
raised a b c = refl
