{-# OPTIONS --safe --without-K #-}

module unify_variance where

open import Agda.Builtin.Nat using (zero; suc; _+_) renaming (Nat to ℕ)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)

-- A stuck application is compared argument by argument, skipping an
-- argument that no clause uses (upstream polarity: Nonvariant). So
-- unused n x and unused n y agree, and the implicit argument of H in
-- .x/fixtures/owned/rejected/metas/nonvariant_argument.agda stays open.
module NonvariantArguments where
  unused : ℕ → ℕ → ℕ
  unused zero m = zero
  unused (suc n) m = n

  data R : ℕ → Set where

  same-unused : ∀ n x y → R (unused n x) → (R (unused n y) → Set) → Set
  same-unused n x y r k = k r

  through-let : ℕ → ℕ → ℕ
  through-let a zero = zero
  through-let a (suc n) = let m = n in m

  -- Lifting m captures a, but its body never uses that parameter.
  same-capture : ∀ x y n → through-let x n ≡ through-let y n
  same-capture x y n = refl

  choose : Bool → (Bool → ℕ) → ℕ
  choose b f = f b

  through-branch : ℕ → Bool → ℕ → ℕ
  through-branch k b = go
    where
    go : ℕ → ℕ
    go zero = zero
    go (suc n) = choose b λ where
      false → go n
      true → suc (go n)

  -- The pattern lambda captures k only to pass it back to go.
  same-branch : ∀ x y b n → through-branch x b n ≡ through-branch y b n
  same-branch x y b n = refl

  Endo : Set → Set
  Endo A = A → A

  -- Abbreviating the last arrow leaves the same argument unused.
  -- The implicit version in rejected/metas/nonvariant_alias.agda
  -- must therefore leave the missing argument open.
  abbreviated : ℕ → Endo ℕ
  abbreviated zero m = zero
  abbreviated (suc n) m = n

  same-abbreviated : ∀ n x y → R (abbreviated n x) → R (abbreviated n y)
  same-abbreviated n x y r = r

-- Each remaining branch can only shorten the eligible prefix and
-- add argument uses. Model one bit of the masks at a time. A clause
-- contributes an eligibility bit and a use bit for the selected slot.
module PolaritySaturation where
  record Bits : Set where
    constructor bits
    field eligible used : Bool

  narrow : Bool → Bool → Bool
  narrow false _ = false
  narrow true b = b

  grow : Bool → Bool → Bool
  grow false b = b
  grow true _ = true

  combine : Bits → Bits → Bits
  combine (bits e u) (bits f v) = bits (narrow e f) (grow u v)

  unused : Bits → Bool
  unused (bits true false) = true
  unused _ = false

  scan : Bits → List Bits → Bits
  scan b [] = b
  scan b (c ∷ cs) = scan (combine b c) cs

  stable : ∀ b c → unused b ≡ false → unused (combine b c) ≡ false
  stable (bits false _) (bits _ _) _ = refl
  stable (bits true false) _ ()
  stable (bits true true) (bits false _) _ = refl
  stable (bits true true) (bits true _) _ = refl

  stop : ∀ b cs → unused b ≡ false → unused (scan b cs) ≡ false
  stop b [] none = none
  stop b (c ∷ cs) none = stop (combine b c) cs (stable b c none)

-- Fix the visible definitions and the alias policy of a top-level
-- analysis. Each solve adds one to the counter. Rollback restores an
-- earlier history together with its counter. Only the initial state
-- may publish, so two different speculative histories cannot share.
module PolarityScope {Solutions Head Mask : Set}
  (analyse : Solutions → Head → Mask) where
  data Changes (s : Solutions) : ℕ → Solutions → Set where
    initial : Changes s zero s
    solve : ∀ {n t u} → Changes s n t → Changes s (suc n) u

  cancel : ∀ {n m} → suc n ≡ suc m → n ≡ m
  cancel refl = refl

  no-extra : ∀ n k → n + k ≡ n → k ≡ zero
  no-extra zero k eq = eq
  no-extra (suc n) k eq = no-extra n k (cancel eq)

  reuse : ∀ {s t k} (n : ℕ) (f : Head) → Changes s k t → n + k ≡ n →
          analyse s f ≡ analyse t f
  reuse {k = k} n f changes eq with no-extra n k eq
  ... | refl with changes
  ...   | initial = refl

-- A generalized variable is a fixed unknown once its signature is
-- generalized: m + _ against m + n is stuck on it for good and compared
-- argument by argument.
module FrozenGeneralization where
  data Vec (A : Set) : ℕ → Set where
    [] : Vec A zero
    _∷_ : ∀ {n} → A → Vec A n → Vec A (suc n)

  take : ∀ {A} m {n} → Vec A (m + n) → Vec A m
  take zero xs = []
  take (suc m) (x ∷ xs) = x ∷ take m xs

  private
    variable
      A : Set
      m : ℕ

  take-self : ∀ {n} (xs : Vec A (m + n)) → take m xs ≡ take m xs
  take-self xs = refl

-- A call to the empty eliminator stays neutral. Infer the map by
-- comparing arguments of calls with the same head.
module EmptyElimination where
  data Empty : Set where

  rec : {A : Set} → Empty → A
  rec ()

  data Image : (Empty → Empty) → Set where
    image : (f : Empty → Empty) → Image (λ x → rec (f x))

  recover : (f : Empty → Empty) → Image (λ x → rec (f x))
  recover f = image _

-- Each recursive field calls the other through the owning pair.
-- Neither field inspects the Boolean captured by the local definition.
module RecursiveFields where
  open import Agda.Builtin.Sigma using (Σ; fst; snd)

  observe : Bool → ℕ → Bool
  observe b n = fst (pair n)
    where
    pair : ℕ → Σ Bool (λ _ → Bool)
    fst (pair zero) = true
    fst (pair (suc k)) = snd (pair k)
    snd (pair zero) = false
    snd (pair (suc k)) = fst (pair k)

  same : (n : ℕ) → observe true n ≡ observe false n
  same n = refl

-- The diagram has no eta rule. Its three fields, including the
-- dependent law, ignore the first argument of the diagram.
module UnusedDiagramParameter where
  record D : Set where
    no-eta-equality
    field
      object : ℕ
      arrow : ℕ → ℕ
      law : arrow object ≡ object
  open D using (object; arrow; law)

  diagram : Bool → ℕ → D
  object (diagram t x) = x
  arrow (diagram t x) y = y
  law (diagram t x) = refl

  same : (x : ℕ) → diagram true x ≡ diagram false x
  same x = refl
