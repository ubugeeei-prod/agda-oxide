{-# OPTIONS --safe --without-K #-}
module check_checkpoints where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat; zero; suc)

------------------------------------------------------------------------
-- The checkpoint store of editor checks (`Check_checkpoints`)
--
-- These are specification proofs about a model of the store, not
-- refinement proofs of the OCaml code.

------------------------------------------------------------------------
-- Choosing a checkpoint
--
-- A check resumes from a checkpoint only when the text admits it and the
-- modules it loaded are unchanged; [elab_checkpoints] shows that such a
-- resumption ends where a check from the start ends. The store may hold
-- any checkpoints, chosen by any policy and evicted in any order: the
-- result is the same, so the policy decides only how much work is saved.

module Choice {Text Point Result : Set}
  (check : Text → Result)
  (admits : Point → Text → Bool)
  (resume : Point → Text → Result)
  (sound : ∀ p t → admits p t ≡ true → resume p t ≡ check t) where

  -- The first admitted checkpoint, or a check from the start.
  first : List Point → Text → Result
  first [] t = check t
  first (p ∷ ps) t with admits p t
  ... | true = resume p t
  ... | false = first ps t

  any-store : ∀ store t → first store t ≡ check t
  any-store [] t = refl
  any-store (p ∷ ps) t with admits p t in admitted
  ... | true = sound p t admitted
  ... | false = any-store ps t

------------------------------------------------------------------------
-- Bounds
--
-- Keeping a checkpoint adds it and then evicts until the store is within
-- its bound, so the store never holds more than the bound.

module Bound {Point : Set} (bound : Nat) where
  length : List Point → Nat
  length [] = zero
  length (_ ∷ ps) = suc (length ps)

  data _≤_ : Nat → Nat → Set where
    z≤n : ∀ {n} → zero ≤ n
    s≤s : ∀ {m n} → m ≤ n → suc m ≤ suc n

  -- The newest [n] checkpoints: eviction of the least recently used.
  keep-newest : Nat → List Point → List Point
  keep-newest zero ps = []
  keep-newest (suc n) [] = []
  keep-newest (suc n) (p ∷ ps) = p ∷ keep-newest n ps

  newest-bounded : ∀ n ps → length (keep-newest n ps) ≤ n
  newest-bounded zero ps = z≤n
  newest-bounded (suc n) [] = z≤n
  newest-bounded (suc n) (p ∷ ps) = s≤s (newest-bounded n ps)

  keep : Point → List Point → List Point
  keep p store = keep-newest bound (p ∷ store)

  keep-bounded : ∀ p store → length (keep p store) ≤ bound
  keep-bounded p store = newest-bounded bound (p ∷ store)

------------------------------------------------------------------------
-- Interrupted checks
--
-- A check tests its interrupt at each boundary of the root's top level.
-- It either completes with the result of a check from the start or stops
-- without a result. Only a completed check is reported, so whatever is
-- reported is the result of a complete check of its text. Checkpoints a
-- stopped check took describe the declarations before them, which it
-- checked completely.

module Interrupted {Decl State : Set}
  (step : State → Decl → State) where

  run : State → List Decl → State
  run s [] = s
  run s (d ∷ ds) = run (step s d) ds

  data Outcome : Set where
    completed : State → Outcome
    stopped : Outcome

  -- [stop] is what the interrupt says at each boundary.
  interruptible : List Bool → State → List Decl → Outcome
  interruptible stop s [] = completed s
  interruptible [] s (d ∷ ds) = interruptible [] (step s d) ds
  interruptible (true ∷ _) s (d ∷ ds) = stopped
  interruptible (false ∷ stop) s (d ∷ ds) = interruptible stop (step s d) ds

  data Reported : Outcome → State → Set where
    reported : ∀ s → Reported (completed s) s

  -- A reported result is that of the uninterrupted check.
  only-complete : ∀ stop s ds r →
    Reported (interruptible stop s ds) r → r ≡ run s ds
  only-complete stop s [] r (reported .s) = refl
  only-complete [] s (d ∷ ds) r report = only-complete [] (step s d) ds r report
  only-complete (true ∷ stop) s (d ∷ ds) r ()
  only-complete (false ∷ stop) s (d ∷ ds) r report =
    only-complete stop (step s d) ds r report
