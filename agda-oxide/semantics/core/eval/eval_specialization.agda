{-# OPTIONS --safe --without-K #-}

module eval_specialization where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (zero; suc) renaming (Nat to ℕ)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)

----------------------------------------------------------------------
-- Specializing the captures of a closure without touching its code.
--
-- A body reads its environment only through the slots of a mask. The
-- model replaces one variable by a point in exactly those slots.
-- Proves that running the untouched body on the specialized environment
-- equals specializing every slot, so skipping a dead slot is safe.

module Captures {V : Set} (specialize : V → V) where

  data Body : Set where
    slot : ℕ → Body
    apply : (V → V → V) → Body → Body → Body

  default : V → List V → ℕ → V
  default d [] _ = d
  default d (x ∷ xs) zero = x
  default d (x ∷ xs) (suc n) = default d xs n

  run : V → List V → Body → V
  run d env (slot n) = default d env n
  run d env (apply f a b) = f (run d env a) (run d env b)

  mask : List Bool → ℕ → Bool
  mask [] _ = false
  mask (b ∷ _) zero = b
  mask (_ ∷ bs) (suc n) = mask bs n

  data Live (m : List Bool) : Body → Set where
    slot : ∀ {n} → mask m n ≡ true → Live m (slot n)
    apply : ∀ {f a b} → Live m a → Live m b → Live m (apply f a b)

  selected : List Bool → List V → List V
  selected _ [] = []
  selected [] xs = xs
  selected (true ∷ bs) (x ∷ xs) = specialize x ∷ selected bs xs
  selected (false ∷ bs) (x ∷ xs) = x ∷ selected bs xs

  every : List V → List V
  every [] = []
  every (x ∷ xs) = specialize x ∷ every xs

  read : ∀ d m env n → mask m n ≡ true →
    default d (selected m env) n ≡ default d (every env) n
  read d m [] n live = refl
  read d [] (x ∷ env) n ()
  read d (true ∷ m) (x ∷ env) zero live = refl
  read d (false ∷ m) (x ∷ env) zero ()
  read d (true ∷ m) (x ∷ env) (suc n) live = read d m env n live
  read d (false ∷ m) (x ∷ env) (suc n) live = read d m env n live

  sound : ∀ d m env {body} → Live m body →
    run d (selected m env) body ≡ run d (every env) body
  sound d m env (slot live) = read d m env _ live
  sound d m env (apply {f} {a} {b} left right)
    rewrite sound d m env left | sound d m env right = refl
