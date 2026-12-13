{-# OPTIONS --safe --without-K #-}

module cranelift where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)

-- The command buffer reserves space before publishing an instruction. The
-- model records remaining capacity rather than assuming allocation succeeds.
reserve : Nat → Nat → Maybe Nat
reserve remaining zero = just remaining
reserve zero (suc requested) = nothing
reserve (suc remaining) (suc requested) = reserve remaining requested

exact-capacity : ∀ n → reserve n n ≡ just zero
exact-capacity zero = refl
exact-capacity (suc n) = exact-capacity n

over-capacity : ∀ n → reserve n (suc n) ≡ nothing
over-capacity zero = refl
over-capacity (suc n) = over-capacity n

choose : ∀ {A : Set} → Bool → A → A → A
choose true yes no = yes
choose false yes no = no

branch-true : ∀ {A : Set} (yes no : A) → choose true yes no ≡ yes
branch-true yes no = refl

branch-false : ∀ {A : Set} (yes no : A) → choose false yes no ≡ no
branch-false yes no = refl

-- A verified function can contribute a fragment while the byte budget lasts.
-- Successful publication requires a completed write.
snapshot : Bool → Nat → Nat → Maybe Nat
snapshot false remaining requested = nothing
snapshot true remaining requested = reserve remaining requested

snapshot-verified : ∀ verified remaining requested rest →
  snapshot verified remaining requested ≡ just rest → verified ≡ true
snapshot-verified false remaining requested rest ()
snapshot-verified true remaining requested rest accepted = refl

snapshot-exact-limit : ∀ size → snapshot true size size ≡ just zero
snapshot-exact-limit size = exact-capacity size

snapshot-over-limit : ∀ size → snapshot true size (suc size) ≡ nothing
snapshot-over-limit size = over-capacity size

continue : Maybe Nat → Nat → Maybe Nat
continue nothing _ = nothing
continue (just remaining) requested = reserve remaining requested

-- Batching fragments and writing them separately spend the same budget.
snapshot-fragments : ∀ remaining first second →
  snapshot true remaining (first + second) ≡
  continue (snapshot true remaining first) second
snapshot-fragments remaining zero second = refl
snapshot-fragments zero (suc first) second = refl
snapshot-fragments (suc remaining) (suc first) second =
  snapshot-fragments remaining first second

-- Forget the state carried beside the fuel. A header can always stop,
-- even on the first visit, but only a positive fuel can enter the body.
-- The indices are initial fuel, body executions and fuel at the exit.
data Loop : Nat → Nat → Nat → Set where
  stop : ∀ fuel → Loop fuel zero fuel
  backedge : ∀ fuel count left →
    Loop fuel count left → Loop (suc fuel) (suc count) left

loop-accounting : ∀ fuel count left →
  Loop fuel count left → reserve fuel count ≡ just left
loop-accounting fuel zero fuel (stop .fuel) = refl
loop-accounting (suc fuel) (suc count) left (backedge .fuel .count .left loop) =
  loop-accounting fuel count left loop

-- The laws describe reservation, branching, fuel and snapshot publication.
-- Executable tests exercise the builder, verifier, linked object and snapshot
-- output, and domain ownership at the implementation boundary.
