{-# OPTIONS --safe --without-K #-}

module block_headers where

open import Agda.Builtin.Nat using (zero; suc; _+_) renaming (Nat to ℕ)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)

-- A mutual block may hold private and abstract blocks, whose signatures are
-- declared with those of the block itself.
data Declaration : Set where
  signature body : Declaration
  block : List Declaration → Declaration

-- What remains to be checked once the signatures are declared. A nested
-- block stays, so that its bodies keep its access and sealing.
rest : List Declaration → List Declaration
rest [] = []
rest (signature ∷ ds) = rest ds
rest (body ∷ ds) = body ∷ rest ds
rest (block inner ∷ ds) = block (rest inner) ∷ rest ds

signatures : List Declaration → ℕ
signatures [] = 0
signatures (signature ∷ ds) = suc (signatures ds)
signatures (body ∷ ds) = signatures ds
signatures (block inner ∷ ds) = signatures inner + signatures ds

bodies : List Declaration → ℕ
bodies [] = 0
bodies (signature ∷ ds) = bodies ds
bodies (body ∷ ds) = suc (bodies ds)
bodies (block inner ∷ ds) = bodies inner + bodies ds

-- No signature is declared twice, at any depth.
rest-has-no-signatures : ∀ ds → signatures (rest ds) ≡ 0
rest-has-no-signatures [] = refl
rest-has-no-signatures (signature ∷ ds) = rest-has-no-signatures ds
rest-has-no-signatures (body ∷ ds) = rest-has-no-signatures ds
rest-has-no-signatures (block inner ∷ ds)
  rewrite rest-has-no-signatures inner = rest-has-no-signatures ds

-- Every body is still checked.
rest-keeps-bodies : ∀ ds → bodies (rest ds) ≡ bodies ds
rest-keeps-bodies [] = refl
rest-keeps-bodies (signature ∷ ds) = rest-keeps-bodies ds
rest-keeps-bodies (body ∷ ds) rewrite rest-keeps-bodies ds = refl
rest-keeps-bodies (block inner ∷ ds)
  rewrite rest-keeps-bodies inner | rest-keeps-bodies ds = refl

-- Inferred signatures, datatype headers, and refused declarations are covered
-- by the executable cases.
