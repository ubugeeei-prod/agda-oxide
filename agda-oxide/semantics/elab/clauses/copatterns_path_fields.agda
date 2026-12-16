{-# OPTIONS --safe --without-K #-}

module copatterns_path_fields where

open import Agda.Builtin.Nat using () renaming (Nat to ℕ)
open import Agda.Builtin.Equality using (_≡_; refl)

module FieldBoundaries where
  record Stream : Set where
    coinductive
    constructor cons
    field
      hd : ℕ
      tl : Stream
  open Stream using (hd; tl)

  -- Check both observations of the constructor endpoint. The tail
  -- remains a whole stream and no equality of streams by eta is used.
  head-boundary : ∀ s → hd (cons (hd s) (tl s)) ≡ hd s
  head-boundary s = refl

  tail-boundary : ∀ s → tl (cons (hd s) (tl s)) ≡ tl s
  tail-boundary s = refl

-- Each successful successor split adds one concrete case. The last
-- branch is a function of an arbitrary predecessor, even at the limit.
module NaturalBoundaries where
  open import Agda.Builtin.Nat using (zero; suc)

  record Pair (A B : Set) : Set where
    field
      here : A
      later : B

  Cases : ℕ → (ℕ → Set) → Set
  Cases zero P = (n : ℕ) → P n
  Cases (suc k) P = Pair (P zero) (Cases k (λ n → P (suc n)))

  cover : ∀ k P → Cases k P → (n : ℕ) → P n
  cover zero P all n = all n
  cover (suc k) P cases zero = Pair.here cases
  cover (suc k) P cases (suc n) =
    cover k (λ m → P (suc m)) (Pair.later cases) n

-- A boundary compares a field whose clauses split its input one
-- constructor at a time. Agreement on every constructor gives
-- agreement on every input by the same split. Upstream establishes
-- this by checking each clause; it is not an equality of functions.
module ConstructorBoundaries where
  data Two : Set where
    yes no : Two

  by-constructors : {A : Set} (f g : Two → A)
    → f yes ≡ g yes → f no ≡ g no → ∀ x → f x ≡ g x
  by-constructors f g at-yes at-no yes = at-yes
  by-constructors f g at-yes at-no no = at-no
