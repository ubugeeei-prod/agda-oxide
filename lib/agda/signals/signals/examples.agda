{-# OPTIONS --safe --without-K #-}

-- A counter graph run through the executable model. Each check reduces by
-- evaluation alone, so both checkers execute the sweep to accept it.
module signals.examples where

open import prelude.bool using (Bool; true; false)
open import prelude.decidable using (Dec; yes; no; DecEq)
open import prelude.equality using (_≡_; refl)
open import prelude.list using (List; []; _∷_)
open import prelude.logic using (tt; _,_)
open import prelude.maybe using (nothing; just)
open import prelude.nat using (ℕ; zero; suc; _+_; _≟ℕ_)
open import signals.lazy using (Lazy; sweep; log; stale; values; read)
open import signals.graph using
  ( Env; Graph; ∅; signal; computed; here; there; []; _∷_; Patch; unchanged
  ; Mask; none; Source; write; this; past-computed; propagate; eval; values; changed; log
  )

_≟ᵇ_ : DecEq Bool
true ≟ᵇ true = yes refl
true ≟ᵇ false = no (λ ())
false ≟ᵇ true = no (λ ())
false ≟ᵇ false = yes refl

even : ℕ → Bool
even zero = true
even (suc zero) = false
even (suc (suc n)) = even n

-- count (position 0), parity = even count (1), shown = if parity (2).
counter : Graph (ℕ ∷ Bool ∷ ℕ ∷ [])
counter =
  computed
    (computed (signal ∅ _≟ℕ_) _≟ᵇ_ (here ∷ []) (λ { (n , tt) → even n }))
    _≟ℕ_ (here ∷ there here ∷ [])
    (λ { (p , n , tt) → shown p n })
  where
  shown : Bool → ℕ → ℕ
  shown true n = n
  shown false n = 0

-- The handle on the count. Its type fixes the graph that writes target.
count : Source counter ℕ
count = past-computed (past-computed this)

start : Env (ℕ ∷ Bool ∷ ℕ ∷ [])
start = eval counter (2 , tt)

start-values : start ≡ (2 , true , 2 , tt)
start-values = refl

-- Writing 4 keeps the parity, so `shown` is recomputed only because the
-- count itself is one of its dependencies.
to-four : Patch counter
to-four = write count 4 (unchanged counter)

to-four-values : values (propagate counter to-four start) ≡ (4 , true , 4 , tt)
to-four-values = refl

to-four-log : log (propagate counter to-four start) ≡ 2 ∷ 1 ∷ []
to-four-log = refl

to-four-changed :
  changed (propagate counter to-four start) ≡ (true , false , true , tt)
to-four-changed = refl

-- Writing the same value changes nothing and recomputes nothing.
same : Patch counter
same = write count 2 (unchanged counter)

same-log : log (propagate counter same start) ≡ []
same-log = refl

same-changed : changed (propagate counter same start) ≡ (false , false , false , tt)
same-changed = refl

------------------------------------------------------------------------
-- The same graph with only the parity observed

-- Masks list the nodes newest first: shown, parity, count.
observed : Mask (ℕ ∷ Bool ∷ ℕ ∷ [])
observed = false , true , true , tt

lazily : Lazy (ℕ ∷ Bool ∷ ℕ ∷ [])
lazily = sweep counter observed (write count 3 (unchanged counter)) start
  (none {ℕ ∷ Bool ∷ ℕ ∷ []})

-- Only the parity recomputes; `shown` goes stale and keeps its old value.
lazy-log : log lazily ≡ 1 ∷ []
lazy-log = refl

lazy-stale : stale lazily ≡ (true , false , false , tt)
lazy-stale = refl

-- A read refreshes it: parity of 3 is odd, so `shown` is 0.
lazy-read : read counter (values lazily) (stale lazily) here ≡ 0
lazy-read = refl
