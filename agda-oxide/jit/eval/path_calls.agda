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

  -- A child can start with a fresh mark even though the outer prefix
  -- has lost permission to save. A successful return joins the marks.
  -- A veto is absorbing, independent of the child's completion status.
  data Observation : Set where
    watching vetoed : Nat → Observation

  maximum : Nat → Nat → Nat
  maximum zero y = y
  maximum (suc x) zero = suc x
  maximum (suc x) (suc y) = suc (maximum x y)

  data Return : Set where
    failed : Return
    resume : Value → Nat → Observation → Return

  finish : Observation → Outcome → Return
  finish _ stop = failed
  finish (watching old) (done v left peak) =
    resume v left (watching (maximum old peak))
  finish (vetoed old) (done v left peak) =
    resume v left (vetoed (maximum old peak))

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

    -- Only the vetoed case enables nested path replay in the driver.
    -- The child's translated peak cannot reactivate the parent.
    under-veto : ∀ {x depth left spare} (old : Nat)
      (e : Entry) → Entry.source e ≡ x →
      let r = Entry.result e
          ticks = Completed.ticks r
          rise = Completed.rise r
      in finish (vetoed old) (run (reduce x) (ticks + left) depth (rise + spare))
         ≡ resume (Completed.value r) left (vetoed (maximum old (depth + rise)))
    under-veto {depth = d} {left = l} {spare = s} old e same
      rewrite replay {depth = d} {left = l} {spare = s} e same = refl
