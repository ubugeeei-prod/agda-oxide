{-# OPTIONS --safe --without-K #-}

module rename_refined where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Sigma using (Σ; _,_)

record Config : Set₁ where
  field
    Carrier : Set
    flag : Bool
    Rest : Set

data Value {A : Set} : A → Set where
  val : ∀ {x} → Value x

module _ (c : Config) where
  open Config c using (Carrier; flag)

  pick : (p : Bool) → (P : Bool → Set) → P p → P p
  pick p P v = v

  -- The hidden family ignores the repeated p and uses the earlier field.
  example : flag ≡ true → (p : Bool) (x : Carrier) → Value x
  example refl p x = pick p _ val

  -- A nested family consumes the same record argument under refinement.
  reuse : (F : Config → Set) → flag ≡ true → F c → Σ (F c) (λ _ → Bool)
  reuse F refl x = x , true

-- After a match fixes [flag], an equation whose right side is that constant
-- has two solutions. They agree wherever the match holds and differ
-- elsewhere, so neither may be chosen from the equation alone.
read constant : Config → Bool
read c = Config.flag c
constant _ = true

agree : (c : Config) → Config.flag c ≡ true → read c ≡ constant c
agree c fixed = fixed

data Empty : Set where

differ : ((c : Config) → read c ≡ constant c) → Empty
differ same with same (record { Carrier = Bool ; flag = false ; Rest = Bool })
... | ()
