{-# OPTIONS --safe --without-K #-}

module waiting_instances where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Nat using (zero; suc) renaming (Nat to ℕ)

module _ {Value : Set} where

  -- A tactic that can quote an instance. Its other operations are not
  -- replayed.
  data Tactic : Set where
    quote-instance : Value → Tactic
    bind : Tactic → (Value → Tactic) → Tactic
    other : Maybe Value → Tactic

  _then_ : Maybe Value → (Value → Maybe Value) → Maybe Value
  just value then next = next value
  nothing then next = nothing

  run : Tactic → Maybe Value
  run (quote-instance value) = just value
  run (bind first next) = run first then λ value → run (next value)
  run (other result) = result

  Continuations : Set
  Continuations = List (Value → Tactic)

  proceed : Value → Continuations → Maybe Value
  proceed value [] = just value
  proceed value (next ∷ rest) = run (next value) then λ value → proceed value rest

  record Resumed : Set where
    constructor resumed
    field
      value : Value
      rest : Continuations

  -- Follow a bounded number of binds to the instance that starts the tactic.
  prefix : ℕ → Tactic → Continuations → Maybe Resumed
  prefix _ (quote-instance value) rest = just (resumed value rest)
  prefix (suc fuel) (bind first next) rest = prefix fuel first (next ∷ rest)
  prefix zero (bind _ _) _ = nothing
  prefix _ (other _) _ = nothing

  associative : ∀ result (f g : Value → Maybe Value) →
    ((result then f) then g) ≡ (result then λ value → f value then g)
  associative (just _) f g = refl
  associative nothing f g = refl

  -- Resuming after the instance gives what the whole tactic gives.
  same-result : ∀ fuel tactic-term rest {value after} →
    prefix fuel tactic-term rest ≡ just (resumed value after) →
    (run tactic-term then λ value → proceed value rest) ≡ proceed value after
  same-result zero (quote-instance _) rest refl = refl
  same-result (suc _) (quote-instance _) rest refl = refl
  same-result (suc fuel) (bind first next) rest found
    rewrite associative (run first) (λ value → run (next value))
              (λ value → proceed value rest) =
    same-result fuel first (next ∷ rest) found
