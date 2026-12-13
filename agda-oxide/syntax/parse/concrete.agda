{-# OPTIONS --safe --without-K #-}

module concrete where

open import Agda.Builtin.Nat using (zero; suc) renaming (Nat to ℕ)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; nothing; just)

-- Every syntax node covers an inclusive interval of tokens in its owner. A
-- node built from two others covers the smallest interval containing both.

infix 4 _≤_

data _≤_ : ℕ → ℕ → Set where
  z≤n : ∀ {n} → zero ≤ n
  s≤s : ∀ {m n} → m ≤ n → suc m ≤ suc n

infixl 7 _⊓_
infixl 6 _⊔_

_⊓_ : ℕ → ℕ → ℕ
zero ⊓ n = zero
suc m ⊓ zero = zero
suc m ⊓ suc n = suc (m ⊓ n)

_⊔_ : ℕ → ℕ → ℕ
zero ⊔ n = n
suc m ⊔ zero = suc m
suc m ⊔ suc n = suc (m ⊔ n)

record Interval : Set where
  constructor ⟦_,_⟧
  field
    first last : ℕ

open Interval using (first; last)

span : Interval → Interval → Interval
span i j = ⟦ first i ⊓ first j , last i ⊔ last j ⟧

-- i ⊑ j: the interval i lies inside j.
record _⊑_ (i j : Interval) : Set where
  constructor inside
  field
    from : first j ≤ first i
    upto : last i ≤ last j

≤-refl : ∀ n → n ≤ n
≤-refl zero = z≤n
≤-refl (suc n) = s≤s (≤-refl n)

⊓-lowerˡ : ∀ m n → m ⊓ n ≤ m
⊓-lowerˡ zero n = z≤n
⊓-lowerˡ (suc m) zero = z≤n
⊓-lowerˡ (suc m) (suc n) = s≤s (⊓-lowerˡ m n)

⊓-lowerʳ : ∀ m n → m ⊓ n ≤ n
⊓-lowerʳ zero n = z≤n
⊓-lowerʳ (suc m) zero = z≤n
⊓-lowerʳ (suc m) (suc n) = s≤s (⊓-lowerʳ m n)

⊔-upperˡ : ∀ m n → m ≤ m ⊔ n
⊔-upperˡ zero n = z≤n
⊔-upperˡ (suc m) zero = ≤-refl (suc m)
⊔-upperˡ (suc m) (suc n) = s≤s (⊔-upperˡ m n)

⊔-upperʳ : ∀ m n → n ≤ m ⊔ n
⊔-upperʳ zero n = ≤-refl n
⊔-upperʳ (suc m) zero = z≤n
⊔-upperʳ (suc m) (suc n) = s≤s (⊔-upperʳ m n)

-- A compound node keeps the origin of both parts: no token of either is lost.
span-leftˡ : ∀ i j → i ⊑ span i j
span-leftˡ i j = inside (⊓-lowerˡ (first i) (first j)) (⊔-upperˡ (last i) (last j))

span-rightʳ : ∀ i j → j ⊑ span i j
span-rightʳ i j = inside (⊓-lowerʳ (first i) (first j)) (⊔-upperʳ (last i) (last j))

⊓-idem : ∀ n → n ⊓ n ≡ n
⊓-idem zero = refl
⊓-idem (suc n) rewrite ⊓-idem n = refl

⊔-idem : ∀ n → n ⊔ n ≡ n
⊔-idem zero = refl
⊔-idem (suc n) rewrite ⊔-idem n = refl

-- Spanning a node with itself changes nothing.
span-idem : ∀ i → span i i ≡ i
span-idem ⟦ a , b ⟧ rewrite ⊓-idem a | ⊔-idem b = refl

-- The native nodes store token indices and are built by the parser in source
-- order; that they are well-formed intervals is checked by executable cases.

-- Erasure annotations are recorded in token order. A checker without
-- quantity rules may proceed only when the marker stays empty.
record-erasure : Maybe ℕ → ℕ → Maybe ℕ
record-erasure nothing token = just token
record-erasure (just first-token) token = just first-token

scan-erasures : Maybe ℕ → List (Maybe ℕ) → Maybe ℕ
scan-erasures marker [] = marker
scan-erasures marker (nothing ∷ rest) = scan-erasures marker rest
scan-erasures marker (just token ∷ rest) =
  scan-erasures (record-erasure marker token) rest

keeps-first : ∀ token annotations →
  scan-erasures (just token) annotations ≡ just token
keeps-first token [] = refl
keeps-first token (nothing ∷ rest) = keeps-first token rest
keeps-first token (just _ ∷ rest) = keeps-first token rest

data Unannotated : List (Maybe ℕ) → Set where
  empty : Unannotated []
  plain : ∀ {rest} → Unannotated rest → Unannotated (nothing ∷ rest)

replace-left : ∀ {left middle right : Maybe ℕ} →
  middle ≡ left → middle ≡ right → left ≡ right
replace-left refl proof = proof

contradict-erasure : ∀ {A : Set} {token : ℕ} → just token ≡ nothing → A
contradict-erasure ()

no-erasure : ∀ annotations →
  scan-erasures nothing annotations ≡ nothing → Unannotated annotations
no-erasure [] proof = empty
no-erasure (nothing ∷ rest) proof = plain (no-erasure rest proof)
no-erasure (just token ∷ rest) proof =
  contradict-erasure (replace-left (keeps-first token rest) proof)
