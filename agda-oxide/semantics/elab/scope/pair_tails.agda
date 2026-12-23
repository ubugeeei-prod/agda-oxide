{-# OPTIONS --safe --without-K #-}

module pair_tails where

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Equality using (_≡_; refl)

-- A nested pair is the list of its components.
take drop : {A : Set} → Nat → List A → List A
take zero xs = []
take (suc n) [] = []
take (suc n) (x ∷ xs) = x ∷ take n xs
drop zero xs = xs
drop (suc n) [] = []
drop (suc n) (x ∷ xs) = drop n xs

_++_ : {A : Set} → List A → List A → List A
[] ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

split : {A : Set} (n : Nat) (xs : List A) → take n xs ++ drop n xs ≡ xs
split zero xs = refl
split (suc n) [] = refl
split (suc n) (x ∷ xs) with take n xs ++ drop n xs | split n xs
... | _ | refl = refl

-- An earlier parameter that supplies the first heads of a pair leaves only
-- the tail after them to pass: the two determine the pair.
restore : {A : Set} (n : Nat) (source pair : List A) →
          take n source ≡ take n pair → take n source ++ drop n pair ≡ pair
restore n source pair same rewrite same = split n pair

-- The heads are read in order. Each names its own position in the source.
same : (m n : Nat) → Maybe (m ≡ n)
same zero zero = just refl
same zero (suc n) = nothing
same (suc m) zero = nothing
same (suc m) (suc n) with same m n
... | just refl = just refl
... | nothing = nothing

skip : Nat → List Nat → Maybe Nat
skip depth [] = just depth
skip depth (position ∷ rest) with same position depth
... | just _ = skip (suc depth) rest
... | nothing = nothing

data Copied : Nat → List Nat → Nat → Set where
  done : ∀ {depth} → Copied depth [] depth
  next : ∀ {depth rest end} →
         Copied (suc depth) rest end → Copied depth (depth ∷ rest) end

skip-copied : ∀ depth positions end →
              skip depth positions ≡ just end → Copied depth positions end
skip-copied depth [] .depth refl = done
skip-copied depth (position ∷ rest) end eq with same position depth
skip-copied depth (.depth ∷ rest) end eq | just refl =
  next (skip-copied (suc depth) rest end eq)
skip-copied depth (position ∷ rest) end () | nothing
