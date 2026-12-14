{-# OPTIONS --safe --without-K #-}

-- Facts about `take`, `drop`, `length` and the order of naturals that the
-- proofs of the rope and of the change algebra share.
module editor.list_facts where

open import Agda.Builtin.Equality using (_≡_; refl)
open import prelude.bool using (Bool; true; false)
open import prelude.equality using (sym; trans; cong; cong₂)
open import prelude.list using (List; []; _∷_; _++_; take; drop; length; ++-assoc; length-++)
open import prelude.logic using (⊥; ⊥-elim)
open import prelude.nat
  using (ℕ; zero; suc; _+_; _∸_; _≤_; z≤n; s≤s; _<ᵇ_; _≤ᵇ_; _==ℕ_; ≤-refl; ≤-trans; +-comm; +-assoc; +-suc; +-identityʳ)

private
  variable
    A : Set

----------------------------------------------------------------------
-- Naturals

∸-zero : ∀ n → zero ∸ n ≡ zero
∸-zero zero = refl
∸-zero (suc n) = refl

n∸n : ∀ n → n ∸ n ≡ 0
n∸n zero = refl
n∸n (suc n) = n∸n n

+-∸ : ∀ m n → (m + n) ∸ m ≡ n
+-∸ zero n = refl
+-∸ (suc m) n = +-∸ m n

∸-+ : ∀ {m n} → m ≤ n → m + (n ∸ m) ≡ n
∸-+ z≤n = refl
∸-+ (s≤s p) = cong suc (∸-+ p)

∸-+-assoc : ∀ m n k → m ∸ n ∸ k ≡ m ∸ (n + k)
∸-+-assoc m zero k = refl
∸-+-assoc zero (suc n) k = ∸-zero k
∸-+-assoc (suc m) (suc n) k = ∸-+-assoc m n k

+-∸-left : ∀ m n k → (m + n) ∸ (m + k) ≡ n ∸ k
+-∸-left zero n k = refl
+-∸-left (suc m) n k = +-∸-left m n k

≤-+ʳ : ∀ {m n} k → m ≤ n → m ≤ n + k
≤-+ʳ k z≤n = z≤n
≤-+ʳ k (s≤s p) = s≤s (≤-+ʳ k p)

+-mono-≤ˡ : ∀ k {m n} → m ≤ n → k + m ≤ k + n
+-mono-≤ˡ zero p = p
+-mono-≤ˡ (suc k) p = s≤s (+-mono-≤ˡ k p)

≤-+-left : ∀ {k m n} → k + m ≤ n → m ≤ n
≤-+-left {zero} p = p
≤-+-left {suc k} {m} {suc n} (s≤s p) = ≤-trans (≤-+-left {k} p) (≤-suc′ n)
  where
  ≤-suc′ : ∀ n → n ≤ suc n
  ≤-suc′ zero = z≤n
  ≤-suc′ (suc n) = s≤s (≤-suc′ n)

≤-+-right : ∀ {k m n} → k + m ≤ n → k ≤ n
≤-+-right {zero} p = z≤n
≤-+-right {suc k} (s≤s p) = s≤s (≤-+-right p)

∸-≤ : ∀ m n → m ∸ n ≤ m
∸-≤ zero n rewrite ∸-zero n = z≤n
∸-≤ (suc m) zero = ≤-refl
∸-≤ (suc m) (suc n) = ≤-trans (∸-≤ m n) (step m)
  where
  step : ∀ m → m ≤ suc m
  step zero = z≤n
  step (suc m) = s≤s (step m)

≤-antisym : ∀ {m n} → m ≤ n → n ≤ m → m ≡ n
≤-antisym z≤n z≤n = refl
≤-antisym (s≤s p) (s≤s q) = cong suc (≤-antisym p q)

-- o ∸ k, one step at a time.
∸-suc : ∀ {k o} → suc k ≤ o → o ∸ k ≡ suc (o ∸ suc k)
∸-suc {zero} (s≤s p) = refl
∸-suc {suc k} (s≤s p) = ∸-suc p

∸-suc′ : ∀ {o k} → o ≤ k → suc k ∸ o ≡ suc (k ∸ o)
∸-suc′ z≤n = refl
∸-suc′ (s≤s p) = ∸-suc′ p

subst-≤ : ∀ {m n k} → n ≡ k → m ≤ n → m ≤ k
subst-≤ refl p = p

infixr 4 _∙_
_∙_ : ∀ {a} {A : Set a} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
_∙_ = trans

-- The end of a slice within a list is within the dropped list.
fits : ∀ {A : Set} o e (xs : List A) → e ≤ length xs → e ≤ o + length (drop o xs)
fits zero e xs p = p
fits (suc o) zero [] p = z≤n
fits (suc o) (suc e) [] ()
fits (suc o) zero (x ∷ xs) p = z≤n
fits (suc o) (suc e) (x ∷ xs) (s≤s p) = s≤s (fits o e xs p)

-- The Boolean comparisons, read back.
<ᵇ-true : ∀ m n → (m <ᵇ n) ≡ true → suc m ≤ n
<ᵇ-true zero (suc n) p = s≤s z≤n
<ᵇ-true (suc m) (suc n) p = s≤s (<ᵇ-true m n p)
<ᵇ-true m zero ()

<ᵇ-false : ∀ m n → (m <ᵇ n) ≡ false → n ≤ m
<ᵇ-false m zero p = z≤n
<ᵇ-false zero (suc n) ()
<ᵇ-false (suc m) (suc n) p = s≤s (<ᵇ-false m n p)

≤ᵇ-true : ∀ m n → (m ≤ᵇ n) ≡ true → m ≤ n
≤ᵇ-true m n p with <ᵇ-true m (suc n) p
... | s≤s q = q

≤ᵇ-false : ∀ m n → (m ≤ᵇ n) ≡ false → suc n ≤ m
≤ᵇ-false m n p = <ᵇ-false m (suc n) p

==-true : ∀ m n → (m ==ℕ n) ≡ true → m ≡ n
==-true zero zero p = refl
==-true (suc m) (suc n) p = cong suc (==-true m n p)
==-true zero (suc n) ()
==-true (suc m) zero ()

----------------------------------------------------------------------
-- Lists

length-take : ∀ n (xs : List A) → n ≤ length xs → length (take n xs) ≡ n
length-take zero xs p = refl
length-take (suc n) (x ∷ xs) (s≤s p) = cong suc (length-take n xs p)

length-drop : ∀ n (xs : List A) → length (drop n xs) ≡ length xs ∸ n
length-drop zero xs = refl
length-drop (suc n) [] = refl
length-drop (suc n) (x ∷ xs) = length-drop n xs

take-all : ∀ n (xs : List A) → length xs ≤ n → take n xs ≡ xs
take-all zero [] p = refl
take-all (suc n) [] p = refl
take-all (suc n) (x ∷ xs) (s≤s p) = cong (x ∷_) (take-all n xs p)

drop-all : ∀ n (xs : List A) → length xs ≤ n → drop n xs ≡ []
drop-all zero [] p = refl
drop-all (suc n) [] p = refl
drop-all (suc n) (x ∷ xs) (s≤s p) = drop-all n xs p

take-++-drop : ∀ n (xs : List A) → take n xs ++ drop n xs ≡ xs
take-++-drop zero xs = refl
take-++-drop (suc n) [] = refl
take-++-drop (suc n) (x ∷ xs) = cong (x ∷_) (take-++-drop n xs)

take-take : ∀ m n (xs : List A) → m ≤ n → take m (take n xs) ≡ take m xs
take-take zero n xs p = refl
take-take (suc m) (suc n) [] p = refl
take-take (suc m) (suc n) (x ∷ xs) (s≤s p) = cong (x ∷_) (take-take m n xs p)

drop-take : ∀ m n (xs : List A) → drop m (take n xs) ≡ take (n ∸ m) (drop m xs)
drop-take zero n xs = refl
drop-take (suc m) zero xs rewrite ∸-zero (suc m) = refl
drop-take (suc m) (suc n) [] = take-nil (n ∸ m)
  where
  take-nil : ∀ k → [] ≡ take {A = A} k []
  take-nil zero = refl
  take-nil (suc k) = refl
drop-take (suc m) (suc n) (x ∷ xs) = drop-take m n xs

drop-drop : ∀ m n (xs : List A) → drop m (drop n xs) ≡ drop (n + m) xs
drop-drop m zero xs = refl
drop-drop zero (suc n) [] = refl
drop-drop (suc m) (suc n) [] = refl
drop-drop m (suc n) (x ∷ xs) = drop-drop m n xs

-- Taking from a concatenation within, and beyond, the first part.
take-++ˡ : ∀ n (xs ys : List A) → n ≤ length xs → take n (xs ++ ys) ≡ take n xs
take-++ˡ zero xs ys p = refl
take-++ˡ (suc n) (x ∷ xs) ys (s≤s p) = cong (x ∷_) (take-++ˡ n xs ys p)

drop-++ˡ : ∀ n (xs ys : List A) → n ≤ length xs → drop n (xs ++ ys) ≡ drop n xs ++ ys
drop-++ˡ zero xs ys p = refl
drop-++ˡ (suc n) (x ∷ xs) ys (s≤s p) = drop-++ˡ n xs ys p

take-++ʳ : ∀ n (xs ys : List A) → length xs ≤ n → take n (xs ++ ys) ≡ xs ++ take (n ∸ length xs) ys
take-++ʳ n [] ys p = refl
take-++ʳ (suc n) (x ∷ xs) ys (s≤s p) = cong (x ∷_) (take-++ʳ n xs ys p)

drop-++ʳ : ∀ n (xs ys : List A) → length xs ≤ n → drop n (xs ++ ys) ≡ drop (n ∸ length xs) ys
drop-++ʳ n [] ys p = refl
drop-++ʳ (suc n) (x ∷ xs) ys (s≤s p) = drop-++ʳ n xs ys p

-- A slice of a slice.
slice-split : ∀ o i n (xs : List A) → i ≤ n →
  take i (drop o xs) ++ take (n ∸ i) (drop (o + i) xs) ≡ take n (drop o xs)
slice-split o i n xs p =
  trans (cong₂ _++_ (sym (take-take i n (drop o xs) p))
                    (trans (cong (take (n ∸ i)) (sym (drop-drop i o xs)))
                           (sym (drop-take i n (drop o xs)))))
        (take-++-drop i (take n (drop o xs)))

length-slice : ∀ o n (xs : List A) → o + n ≤ length xs → length (take n (drop o xs)) ≡ n
length-slice o n xs p =
  length-take n (drop o xs)
    (subst′ (λ k → n ≤ k) (sym (length-drop o xs)) (le o n (length xs) p))
  where
  subst′ : ∀ (P : ℕ → Set) {a b} → a ≡ b → P a → P b
  subst′ P refl x = x
  le : ∀ o n m → o + n ≤ m → n ≤ m ∸ o
  le zero n m p = p
  le (suc o) n (suc m) (s≤s p) = le o n m p

++-[] : ∀ (xs : List A) → xs ++ [] ≡ xs
++-[] [] = refl
++-[] (x ∷ xs) = cong (x ∷_) (++-[] xs)

length-zero : ∀ (xs : List A) → length xs ≡ 0 → xs ≡ []
length-zero [] p = refl
length-zero (x ∷ xs) ()
