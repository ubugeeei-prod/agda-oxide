{-# OPTIONS --safe --without-K #-}

module path_calls where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)

-- Fuel and depth headroom are independent. The observation records
-- the rise above the call's entry depth, even in a nested observation.
consume : Nat → Nat → Maybe Nat
consume zero n = just n
consume (suc _) zero = nothing
consume (suc n) (suc m) = consume n m

fits : ∀ n rest → consume n (n + rest) ≡ just rest
fits zero rest = refl
fits (suc n) rest = fits n rest

module Opening (Input Value : Set) where
  record Completed : Set where
    constructor returned
    field
      value : Value
      ticks rise : Nat

  data Outcome : Set where
    stop : Outcome
    done : Value → Nat → Nat → Outcome

  run : Completed → Nat → Nat → Nat → Outcome
  run (returned v ticks rise) fuel depth room
    with consume ticks fuel | consume rise room
  ... | just left | just _ = done v left (depth + rise)
  ... | _ | _ = stop

  -- A single opening fixes definitions, solutions and evaluation mode.
  -- Input equality includes the exact leaf, demand context and environment.
  -- Only completed, effect-free reductions provide an entry.
  module Active (reduce : Input → Completed) where
    record Entry : Set where
      constructor save
      field
        source : Input
        result : Completed
        valid : reduce source ≡ result

    -- The guard supplies the current call and both budget witnesses.
    -- No callee hint, slot index or sampling decision proves equality.
    replay : ∀ {x depth left spare} (e : Entry) → Entry.source e ≡ x →
      let r = Entry.result e
          ticks = Completed.ticks r
          rise = Completed.rise r
      in run (reduce x) (ticks + left) depth (rise + spare)
         ≡ done (Completed.value r) left (depth + rise)
    replay {left = left} {spare = spare}
           (save key (returned v ticks rise) proof) refl
      rewrite proof | fits ticks left | fits rise spare = refl
