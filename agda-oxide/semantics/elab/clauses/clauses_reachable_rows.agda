{-# OPTIONS --safe --without-K #-}

module clauses_reachable_rows where

open import Agda.Builtin.Nat using (zero; suc; _+_; _*_) renaming (Nat to ℕ)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Equality using (_≡_; refl)
open import clauses_refinement using (_++_; size; _⟨_⟩; fields-first; earlier-shifted; size-++; no-fields)

-- The owner of a clause takes its free prefix followed by the arguments
-- introduced by the clause compiler. Both exposed slots and the environment
-- are newest first. A split extends the environment with constructor fields
-- without introducing owner arguments.
module NestedOwner (V : Set) where
  open import Agda.Builtin.Nat using (_-_; _<_)
  open import Agda.Builtin.Bool using (false; true)

  -- Slots count from the oldest binding. Read them as de Bruijn indices.
  read : List V → ℕ → Maybe V
  read ρ i with i < size ρ
  ... | true = ρ ⟨ size ρ - suc i ⟩
  ... | false = nothing

  self : ∀ i → (i < suc i) ≡ true
  self zero = refl
  self (suc i) = self i

  difference : ∀ i → (i - i) ≡ 0
  difference zero = refl
  difference (suc i) = difference i

  latest : ∀ x ρ → read (x ∷ ρ) (size ρ) ≡ just x
  latest x ρ rewrite self (size ρ) | difference (size ρ) = refl

  older : ∀ i n → (i < n) ≡ true → (i < suc n) ≡ true
  older zero (suc n) lt = refl
  older (suc i) (suc n) lt = older i n lt

  shift : ∀ i n → (i < n) ≡ true → (suc n - suc i) ≡ suc (n - suc i)
  shift zero (suc n) lt = refl
  shift (suc i) (suc n) lt = shift i n lt

  stable : ∀ x ρ i → (i < size ρ) ≡ true → read (x ∷ ρ) i ≡ read ρ i
  stable x ρ i lt rewrite older i (size ρ) lt | lt | shift i (size ρ) lt = refl

  -- Gather newest first, prepending to the result to restore call order.
  prefix : ℕ → List ℕ
  prefix zero = []
  prefix (suc n) = n ∷ prefix n

  gather : List V → List ℕ → List V → Maybe (List V)
  gather ρ [] args = just args
  gather ρ (i ∷ slots) args with read ρ i
  ... | nothing = nothing
  ... | just x = gather ρ slots (x ∷ args)

  owner : List V → ℕ → List ℕ → Maybe (List V)
  owner ρ free exposed = gather ρ (exposed ++ prefix free) []

  data Selects (ρ : List V) : List ℕ → List V → Set where
    done : Selects ρ [] []
    keep : ∀ {i slots x xs} → (i < size ρ) ≡ true → read ρ i ≡ just x →
      Selects ρ slots xs → Selects ρ (i ∷ slots) (x ∷ xs)

  extend : ∀ x {ρ slots xs} → Selects ρ slots xs → Selects (x ∷ ρ) slots xs
  extend x done = done
  extend x {ρ} (keep {i} lt ok rest) =
    keep (older i (size ρ) lt) (same ok) (extend x rest)
    where
      same : ∀ {y} → read ρ i ≡ just y → read (x ∷ ρ) i ≡ just y
      same eq rewrite stable x ρ i lt = eq

  expose : ∀ x {ρ slots xs} → Selects ρ slots xs →
    Selects (x ∷ ρ) (size ρ ∷ slots) (x ∷ xs)
  expose x {ρ} rest = keep (self (size ρ)) (latest x ρ) (extend x rest)

  free-prefix : ∀ ρ → Selects ρ (prefix (size ρ)) ρ
  free-prefix [] = done
  free-prefix (x ∷ ρ) = expose x (free-prefix ρ)

  skip : ∀ fs {ρ slots xs} → Selects ρ slots xs → Selects (fs ++ ρ) slots xs
  skip [] rest = rest
  skip (x ∷ fs) rest = extend x (skip fs rest)

  reverse-onto : List V → List V → List V
  reverse-onto [] ys = ys
  reverse-onto (x ∷ xs) ys = reverse-onto xs (x ∷ ys)

  correct : ∀ {ρ slots xs} → Selects ρ slots xs → ∀ args →
    gather ρ slots args ≡ just (reverse-onto xs args)
  correct done args = refl
  correct (keep {x = x} lt ok rest) args rewrite ok = correct rest (x ∷ args)

  -- The path split is on the newest exposed argument. Substitute its
  -- endpoint before entering the point branch. The branch may itself
  -- bind more fields. A recursive field endpoint binds none.
  substitute : V → List V → List V
  substitute end [] = []
  substitute end (_ ∷ ρ) = end ∷ ρ

  endpoint : ∀ {ρ free exposed xs} → Selects ρ (exposed ++ prefix free) xs →
    ∀ path end fields →
    owner (fields ++ substitute end (path ∷ ρ)) free (size ρ ∷ exposed) ≡
      just (reverse-onto xs (end ∷ []))
  endpoint selected path end fields = correct (skip fields (expose end selected)) []

  -- A point split precedes a recursive split, as in the second clause
  -- of propositional truncation's rec2. Keep the refined point argument
  -- itself, skip all its fields, and use either endpoint for the path.
  nested : ∀ {ρ free exposed xs} → Selects ρ (exposed ++ prefix free) xs →
    ∀ point fs path end fields →
    owner (fields ++ substitute end (path ∷ (fs ++ point ∷ ρ))) free
      (size (fs ++ point ∷ ρ) ∷ size ρ ∷ exposed) ≡
      just (reverse-onto xs (point ∷ end ∷ []))
  nested {free = free} {exposed} selected point fs path end fields =
    endpoint {free = free} {exposed = _ ∷ exposed}
      (skip fs (expose point selected)) path end fields

  -- A free prefix and two ordinary arguments precede the two splits.
  -- The earlier constructor field must never displace the endpoint.
  rec2 : ∀ context prop f point x path end →
    owner (substitute end (path ∷ x ∷ point ∷ f ∷ prop ∷ context ∷ []))
      1 (5 ∷ 3 ∷ 2 ∷ 1 ∷ []) ≡
      just (context ∷ prop ∷ f ∷ point ∷ end ∷ [])
  rec2 context prop f point x path end =
    nested {free = 1} {exposed = 2 ∷ 1 ∷ []}
      (expose f (expose prop (free-prefix (context ∷ []))))
      point (x ∷ []) path end []

  -- Even if the point field x and the endpoint happen to coincide,
  -- reversing the entire environment supplies one argument too many.
  data Empty : Set where

  extra-argument : ∀ context prop f point x path end →
    reverse-onto (substitute end (path ∷ x ∷ point ∷ f ∷ prop ∷ context ∷ [])) []
      ≡ (context ∷ prop ∷ f ∷ point ∷ end ∷ []) → Empty
  extra-argument context prop f point x path end ()
