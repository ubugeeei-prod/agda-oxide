{-# OPTIONS --safe --without-K #-}

module unify_clause_heads where

open import Agda.Builtin.Nat using () renaming (Nat to ℕ)
open import Agda.Builtin.Equality using (_≡_; refl)

------------------------------------------------------------------------
-- Comparing a stuck application spine by spine

-- `unify.ml` meets `f ā ?m`, waiting for ?m, against `f ā w`, stuck for
-- good on a neutral w. Comparing the spines solves ?m := w. That is the
-- only solution when no clause of f, with the fixed arguments ā
-- substituted, can return an application of f itself (`use_injectivity`,
-- as upstream's `canReduceToSelf`). Otherwise another
-- argument can reduce to the same stuck application, and committing to w
-- loses that solution.
--
-- The model has one function f on natural numbers with a clause for zero
-- and one for suc. `Val` holds normal forms: numerals, variables, and
-- stuck calls of f on a neutral argument. The fixed arguments are folded
-- into the clause bodies `on-zero` and `on-suc`. `forced-iff` proves that
-- every solution of `apply ?m ≡ call w` is w exactly when neither body can
-- be `call w`. `spine-solves` shows that w is a solution. `Recursive`
-- gives the counterexample `g zero = zero`, `g (suc n) = g n`: g (suc x)
-- and g x are the same stuck call, though suc x and x differ.
--
-- The model omits further arguments that are not fixed, other heads,
-- clauses that match deeper, and how definitional equality is decided. It
-- is a specification proof, not a proof about `unify.ml`.
module StuckSpines where
  data Empty : Set where

  absurd : {A : Set} → Empty → A
  absurd ()

  record _×_ (A B : Set) : Set where
    constructor _,_
    field
      fst : A
      snd : B

  data Val : Set where
    zero′ : Val
    suc′ : Val → Val
    var : ℕ → Val
    call : Val → Val

  data Neutral : Val → Set where
    var : ∀ n → Neutral (var n)
    call : ∀ {v} → Neutral v → Neutral (call v)

  -- A numeral is never neutral.
  zero-neutral : ∀ {w} → zero′ ≡ w → Neutral w → Empty
  zero-neutral refl ()

  suc-neutral : ∀ {v w} → suc′ v ≡ w → Neutral w → Empty
  suc-neutral refl ()

  module Clauses (on-zero : Val) (on-suc : Val → Val) where
    apply : Val → Val
    apply zero′ = on-zero
    apply (suc′ v) = on-suc v
    apply (var n) = call (var n)
    apply (call v) = call (call v)

    -- No clause body is the stuck call `call w`.
    Avoids : Val → Set
    Avoids w = ((on-zero ≡ call w) → Empty) × (∀ v → on-suc v ≡ call w → Empty)

    spine-solves : ∀ {w} → Neutral w → apply w ≡ call w
    spine-solves (var n) = refl
    spine-solves (call n) = refl

    spine-forced : ∀ {w} → Avoids w → ∀ v → apply v ≡ call w → v ≡ w
    spine-forced (z , s) zero′ e = absurd (z e)
    spine-forced (z , s) (suc′ v) e = absurd (s v e)
    spine-forced _ (var n) refl = refl
    spine-forced _ (call v) refl = refl

    -- When a body can be the stuck call, that clause gives a second
    -- solution.
    forced-avoids : ∀ {w} → Neutral w → (∀ v → apply v ≡ call w → v ≡ w) → Avoids w
    forced-avoids n forced =
      (λ e → zero-neutral (forced zero′ e) n) , (λ v e → suc-neutral (forced (suc′ v) e) n)

    forced-iff : ∀ {w} → Neutral w →
      ((∀ v → apply v ≡ call w → v ≡ w) → Avoids w) × (Avoids w → ∀ v → apply v ≡ call w → v ≡ w)
    forced-iff n = forced-avoids n , spine-forced

  -- A constructor-headed f avoids every stuck call.
  module Headed where
    open Clauses zero′ suc′ using (Avoids)

    headed : ∀ w → Avoids w
    headed w = (λ ()) , (λ v ())

  -- `g zero = zero` and `g (suc n) = g n`: the suc clause returns a call
  -- of g, so ?m := x loses the solution suc x of `g ?m ≡ g x`.
  module Recursive where
    g : Val → Val
    g zero′ = zero′
    g (suc′ v) = g v
    g (var n) = call (var n)
    g (call v) = call (call v)

    open Clauses zero′ g using (apply)

    same-call : apply (suc′ (var 0)) ≡ apply (var 0)
    same-call = refl

    distinct : suc′ (var 0) ≡ var 0 → Empty
    distinct ()

    not-forced : (∀ v → apply v ≡ call (var 0) → v ≡ var 0) → Empty
    not-forced forced = distinct (forced (suc′ (var 0)) refl)
