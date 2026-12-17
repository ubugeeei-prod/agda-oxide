{-# OPTIONS --safe --without-K #-}

module definition_ranges where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)

-- A deferred range is complete only if all of its holes are solved.
complete : List Bool → Bool
complete [] = true
complete (true ∷ rest) = complete rest
complete (false ∷ rest) = false

append : List Bool → List Bool → List Bool
append [] ys = ys
append (x ∷ xs) ys = x ∷ append xs ys

-- Transferring a range cannot hide an unresolved earlier obligation.
retain-open : ∀ xs ys → complete xs ≡ false →
              complete (append xs ys) ≡ false
retain-open [] ys ()
retain-open (false ∷ xs) ys open-hole = refl
retain-open (true ∷ xs) ys open-hole = retain-open xs ys open-hole

-- A discharged range leaves exactly the next owner's obligations.
retain-next : ∀ xs ys → complete xs ≡ true →
              complete (append xs ys) ≡ complete ys
retain-next [] ys solved = refl
retain-next (false ∷ xs) ys ()
retain-next (true ∷ xs) ys solved = retain-next xs ys solved
