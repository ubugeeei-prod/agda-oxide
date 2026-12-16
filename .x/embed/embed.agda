{-# OPTIONS --safe --without-K #-}

module embed where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)

-- The generator keeps an entry exactly when no development rule skips
-- it. Filtering preserves the order of the walk, which visits names in
-- sorted order, so the embedded files stay in path order.
filter : ∀ {A : Set} → (A → Bool) → List A → List A
filter keep [] = []
filter keep (x ∷ xs) with keep x
... | true = x ∷ filter keep xs
... | false = filter keep xs

data Sublist {A : Set} : List A → List A → Set where
  done : Sublist [] []
  keep : ∀ {x xs ys} → Sublist xs ys → Sublist (x ∷ xs) (x ∷ ys)
  drop : ∀ {x xs ys} → Sublist xs ys → Sublist xs (x ∷ ys)

-- Every embedded list is a sublist of the walk, in the same order.
filter-sublist : ∀ {A : Set} (keep? : A → Bool) xs →
  Sublist (filter keep? xs) xs
filter-sublist keep? [] = done
filter-sublist keep? (x ∷ xs) with keep? x
... | true = keep (filter-sublist keep? xs)
... | false = drop (filter-sublist keep? xs)

cong : ∀ {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

-- A walk with nothing to skip embeds every file.
all-kept : ∀ {A : Set} (xs : List A) → filter (λ _ → true) xs ≡ xs
all-kept [] = refl
all-kept (x ∷ xs) = cong (λ ys → x ∷ ys) (all-kept xs)
