{-# OPTIONS --safe --without-K #-}

module sizes_views where

open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (zero; suc; _+_) renaming (Nat to ℕ)
open import Agda.Builtin.Equality using (_≡_; refl)

data _≤_ : ℕ → ℕ → Set where
  z≤n : ∀ {n} → zero ≤ n
  s≤s : ∀ {m n} → m ≤ n → suc m ≤ suc n

_⊔_ : ℕ → ℕ → ℕ
zero ⊔ n = n
suc m ⊔ zero = suc m
suc m ⊔ suc n = suc (m ⊔ n)

maximum : List ℕ → ℕ
maximum [] = zero
maximum (x ∷ xs) = x ⊔ maximum xs

-- A view below another one can be dropped from a maximum.
absorbs : ∀ {m n} → m ≤ n → m ⊔ n ≡ n
absorbs z≤n = refl
absorbs (s≤s m≤n) rewrite absorbs m≤n = refl

left-≤ : ∀ m n → m ≤ (m ⊔ n)
left-≤ zero n = z≤n
left-≤ (suc m) zero = reflexive (suc m)
  where
  reflexive : ∀ k → k ≤ k
  reflexive zero = z≤n
  reflexive (suc k) = s≤s (reflexive k)
left-≤ (suc m) (suc n) = s≤s (left-≤ m n)

⊔-assoc : ∀ l m n → (l ⊔ m) ⊔ n ≡ l ⊔ (m ⊔ n)
⊔-assoc zero m n = refl
⊔-assoc (suc l) zero n = refl
⊔-assoc (suc l) (suc m) zero = refl
⊔-assoc (suc l) (suc m) (suc n) rewrite ⊔-assoc l m n = refl

sym : {A : Set} {a b : A} → a ≡ b → b ≡ a
sym refl = refl

dropped : ∀ {x y} rest → x ≤ y → maximum (x ∷ y ∷ rest) ≡ maximum (y ∷ rest)
dropped {x} {y} rest x≤y
  rewrite sym (⊔-assoc x y (maximum rest)) | absorbs x≤y = refl

-- The successor of a maximum is the maximum of the successors.
successor : ∀ m n → suc (m ⊔ n) ≡ (suc m ⊔ suc n)
successor m n = refl
