{-# OPTIONS --safe --without-K #-}

module context_pairs where

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Equality using (_≡_; refl)

-- After checking ownership, relevance and eta, only a chain of the
-- selected second field can stand for the surviving parameter tail.
data Step : Set where
  second other : Step

data Path : Set where
  root : Path
  project : Path → Path

select : Path → Nat → List Step → Maybe Path
select p zero [] = just p
select p (suc n) (second ∷ xs) = select (project p) n xs
select _ _ _ = nothing

chain : Nat → List Step
chain zero = []
chain (suc n) = second ∷ chain n

tail : Path → Nat → Path
tail p zero = p
tail p (suc n) = tail (project p) n

exact : ∀ p n → select p n (chain n) ≡ just (tail p n)
exact p zero = refl
exact p (suc n) = exact (project p) n

only-chain : ∀ p n xs q → select p n xs ≡ just q → xs ≡ chain n
only-chain p zero [] q eq = refl
only-chain p zero (_ ∷ xs) q ()
only-chain p (suc n) [] q ()
only-chain p (suc n) (other ∷ xs) q ()
only-chain p (suc n) (second ∷ xs) q eq
  with only-chain (project p) n xs q eq
... | refl = refl
