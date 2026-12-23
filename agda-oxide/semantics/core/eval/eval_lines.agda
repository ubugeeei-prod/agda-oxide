{-# OPTIONS --safe --without-K #-}

module eval_lines where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (suc) renaming (Nat to ℕ)
open import Agda.Builtin.List using (List)
open import Agda.Builtin.Maybe using (Maybe)
open import eval_bounds using (_≤_; ≤-trans)
open import eval_limits using (module TransportScope)
open import eval_faces using (module FaceSystems)

-- Constructing a field line may keep a subtree that does not read
-- the fresh coordinate. Model the live-slot bound and rebuilding the
-- surrounding applications pointwise, including at interior points.
module FieldLine (V : Set) (size : ℕ) where
  open FaceSystems using (Position; inside)
  open TransportScope using (Live; bound; fresh)

  Env = ℕ → V
  Line = Position → V

  module _ (env : Position → Env)
           (fixed : ∀ p i → suc i ≤ size → env p i ≡ env inside i) where
    data Closes : Line → Line → Set where
      keep : (slots : List (Maybe ℕ)) (read : Env → V) →
        bound slots ≤ size →
        (∀ ρ σ → (∀ i → Live i slots → ρ i ≡ σ i) → read ρ ≡ read σ) →
        Closes (λ p → read (env p)) (λ _ → read (env inside))
      point : (coordinate : Line) → Closes coordinate coordinate
      apply : (app : V → V → V) → ∀ {f g x y} → Closes f g → Closes x y →
        Closes (λ p → app (f p) (x p)) (λ p → app (g p) (y p))

    reopen : ∀ {before after} → Closes before after → ∀ p → before p ≡ after p
    reopen (keep slots read below reads) p =
      reads (env p) (env inside) (λ i live → fixed p i (≤-trans (fresh live) below))
    reopen (point coordinate) p = refl
    reopen (apply app head arg) p rewrite reopen head p | reopen arg p = refl

    -- The filler can depend on the point. Reopen the result closure
    -- at that point before substituting its argument. This covers both
    -- a function result and a second field indexed by the first.
    along : ∀ {before after fill moved : Line} (app : V → V → V) →
      Closes before after → (∀ i → fill i ≡ moved i) →
      ∀ i → app (before i) (fill i) ≡ app (after i) (moved i)
    along app family same i rewrite reopen family i | same i = refl

-- Captures are consed newest first. The environment reverses them
-- and adds the point at index zero. Newer captures can be added
-- before or after a hit without changing the index of the match.
module CaptureSlot (V : Set) where
  open import Agda.Builtin.Nat using (zero)
  open import Agda.Builtin.List using ([]; _∷_)
  open import Agda.Builtin.Maybe using (nothing; just)

  read : List V → ℕ → Maybe V
  read [] _ = nothing
  read (x ∷ _) zero = just x
  read (_ ∷ xs) (suc i) = read xs i

  reverseOnto : List V → List V → List V
  reverseOnto [] ys = ys
  reverseOnto (x ∷ xs) ys = reverseOnto xs (x ∷ ys)

  offset : List V → ℕ → ℕ
  offset [] i = i
  offset (_ ∷ xs) i = offset xs (suc i)

  after : ∀ xs ys i → read (reverseOnto xs ys) (offset xs i) ≡ read ys i
  after [] ys i = refl
  after (x ∷ xs) ys i = after xs (x ∷ ys) (suc i)

  reuse : ∀ older newer x point →
    read (point ∷ reverseOnto (x ∷ older) newer) (suc (offset older zero)) ≡ just x
  reuse older newer x point = after older (x ∷ newer) zero

  -- The filler body only reads the captures after the outer variables.
  -- Drop that prefix and adjust the slot under any number of binders.
  trim : ∀ binders outer captures i →
    read (reverseOnto binders (reverseOnto outer captures))
         (offset binders (offset outer i)) ≡
    read (reverseOnto binders captures) (offset binders i)
  trim binders outer captures i
    rewrite after binders (reverseOnto outer captures) (offset outer i)
          | after outer captures i
          | after binders captures i = refl

  -- Given a sound exclusion of slot zero, the body cannot distinguish
  -- the real filler from the erased argument. The rest can include i.
  omit : (body : List V → V) →
    (∀ ρ σ → (∀ i → read ρ (suc i) ≡ read σ (suc i)) → body ρ ≡ body σ) →
    ∀ env filler erased → body (filler ∷ env) ≡ body (erased ∷ env)
  omit body independent env filler erased = independent _ _ (λ i → refl)

-- A Pi reads both universe levels outside its binder. The body reads
-- the outer slots after discounting the newly bound argument. Under
-- these three bounds, an unchanged prefix suffices for all three reads.
module PiPrefix (V : Set) where
  open TransportScope using (larger; first; second)

  Env = ℕ → V

  Agree : ℕ → Env → Env → Set
  Agree n ρ σ = ∀ i → suc i ≤ n → ρ i ≡ σ i

  Reads : ℕ → (Env → V) → Set
  Reads n f = ∀ ρ σ → Agree n ρ σ → f ρ ≡ f σ

  prefix : ∀ {d k b} {domain codomain : Env → V} {body : V → Env → V} →
    Reads d domain → Reads k codomain → (∀ x → Reads b (body x)) →
    (pi : V → V → V → V) (x : V) →
    Reads (larger b (larger d k))
          (λ ρ → pi (domain ρ) (codomain ρ) (body x ρ))
  prefix {d} {k} {b} rd rk rb pi x ρ σ agree
    rewrite rd ρ σ (λ i p → agree i (≤-trans p (≤-trans (first d k) (second b (larger d k)))))
          | rk ρ σ (λ i p → agree i (≤-trans p (≤-trans (second d k) (second b (larger d k)))))
          | rb x ρ σ (λ i p → agree i (≤-trans p (first b (larger d k))))
    = refl
