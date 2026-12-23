{-# OPTIONS --safe --without-K #-}

module trial_holes where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Nat using (zero; suc; _+_; _==_) renaming (Nat to ℕ)
open import Agda.Builtin.Bool using (true; false)

cong : ∀ {A B : Set} (f : A → B) {x y} → x ≡ y → f x ≡ f y
cong f refl = refl

_++_ : List ℕ → List ℕ → List ℕ
[] ++ right = right
(meta ∷ left) ++ right = meta ∷ (left ++ right)

-- The counter after the metavariables [metas], if they are the next ones in
-- order.
advance : ℕ → List ℕ → Maybe ℕ
advance next [] = just next
advance next (meta ∷ metas) with meta == next
... | true = advance (suc next) metas
... | false = nothing

range : ℕ → ℕ → List ℕ
range first zero = []
range first (suc count) = first ∷ range (suc first) count

length : List ℕ → ℕ
length [] = zero
length (_ ∷ metas) = suc (length metas)

equal : ∀ m n → (m == n) ≡ true → m ≡ n
equal zero zero _ = refl
equal (suc m) (suc n) same rewrite equal m n same = refl

-- Accepted metavariables are consecutive, so none is missing or repeated.
consecutive : ∀ next metas {limit} → advance next metas ≡ just limit →
  metas ≡ range next (length metas)
consecutive next [] _ = refl
consecutive next (meta ∷ metas) accepted with meta == next in same
... | true with equal meta next same | consecutive (suc next) metas accepted
...   | refl | rest = cong (meta ∷_) rest

-- Reading the left side and then the right is reading them together.
both-sides : ∀ next left right {middle} → advance next left ≡ just middle →
  advance next (left ++ right) ≡ advance middle right
both-sides next [] right refl = refl
both-sides next (meta ∷ left) right accepted with meta == next
... | true = both-sides (suc next) left right accepted
