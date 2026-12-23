{-# OPTIONS --safe --without-K #-}

module instances_bound_slots where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (zero; suc; _+_) renaming (Nat to ℕ)

-- The slots of a context, newest first. Those marked false were defined.
data Env (A : Set) : List Bool → Set where
  [] : Env A []
  bound : ∀ {bs} → A → Env A bs → Env A (true ∷ bs)
  defined : ∀ {bs} → A → Env A bs → Env A (false ∷ bs)

data Vec (A : Set) : ℕ → Set where
  [] : Vec A zero
  _∷_ : ∀ {n} → A → Vec A n → Vec A (suc n)

count : List Bool → ℕ
count [] = zero
count (true ∷ bs) = suc (count bs)
count (false ∷ bs) = count bs

data Slot : List Bool → Set where
  here : ∀ {bs} → Slot (true ∷ bs)
  there : ∀ {b bs} → Slot bs → Slot (b ∷ bs)

data Fin : ℕ → Set where
  zero : ∀ {n} → Fin (suc n)
  suc : ∀ {n} → Fin n → Fin (suc n)

-- A metavariable takes the bound slots only.
arguments : ∀ {A bs} → Env A bs → Vec A (count bs)
arguments [] = []
arguments (bound x env) = x ∷ arguments env
arguments (defined _ env) = arguments env

position : ∀ {bs} → Slot bs → Fin (count bs)
position here = zero
position (there {true} slot) = suc (position slot)
position (there {false} slot) = position slot

lookup : ∀ {A bs} → Env A bs → Slot bs → A
lookup (bound x _) here = x
lookup (bound _ env) (there slot) = lookup env slot
lookup (defined _ env) (there slot) = lookup env slot

at : ∀ {A n} → Vec A n → Fin n → A
at (x ∷ _) zero = x
at (_ ∷ xs) (suc i) = at xs i

-- The renamed variable stands for the value the slot had.
correct : ∀ {A bs} (env : Env A bs) (slot : Slot bs) →
          at (arguments env) (position slot) ≡ lookup env slot
correct (bound _ _) here = refl
correct (bound _ env) (there slot) = correct env slot
correct (defined _ env) (there slot) = correct env slot
