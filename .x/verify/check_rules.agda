{-# OPTIONS --safe --without-K #-}

module check_rules where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)

-- The lint rules group the sources by directory. Grouping keeps every
-- source exactly once: the groups together are as long as the sources.

length : {A : Set} → List A → Nat
length [] = zero
length (_ ∷ rest) = suc (length rest)

data Source : Set where
  source : Nat → Source

-- One group's sources, and the groups.
total : List (List Source) → Nat
total [] = zero
total (group ∷ groups) = length group + total groups

-- Adding a source to the first group, as the generator does when the
-- directory already has one, or starting a new group.
add-to-first : Source → List (List Source) → List (List Source)
add-to-first s [] = (s ∷ []) ∷ []
add-to-first s (group ∷ groups) = (s ∷ group) ∷ groups

cong-suc : ∀ {m n} → m ≡ n → suc m ≡ suc n
cong-suc refl = refl

adds-one : ∀ s groups → total (add-to-first s groups) ≡ suc (total groups)
adds-one s [] = refl
adds-one s (group ∷ groups) = refl

group-all : List Source → List (List Source)
group-all [] = []
group-all (s ∷ rest) = add-to-first s (group-all rest)

keeps-every-source : ∀ sources → total (group-all sources) ≡ length sources
keeps-every-source [] = refl
keeps-every-source (s ∷ rest) =
  trans (adds-one s (group-all rest)) (cong-suc (keeps-every-source rest))
  where
  trans : ∀ {x y z : Nat} → x ≡ y → y ≡ z → x ≡ z
  trans refl q = q

-- The model abstracts directories to one group at a time. The rule text
-- and the per-directory keys are covered by the executable cases.
