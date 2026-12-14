{-# OPTIONS --safe --without-K #-}

-- Keyed reconciliation of a list view. Each item of a rendered list has a
-- key and the identity of the DOM node rendered for it. When the list
-- changes, `reconcile` gives an item whose key was shown before that key's
-- node, and a new key the next fresh node. `keeps-nodes` proves that every
-- key present in both the old and the new list keeps its node.
module ui.keyed where

open import prelude.decidable using (yes; no; DecEq)
open import prelude.equality using (_≡_; refl; sym)
open import prelude.list using (List; []; _∷_; here; there; _∈_)
open import prelude.logic using (¬_; ⊥-elim)
open import prelude.maybe using (Maybe; just; nothing)
open import prelude.nat using (ℕ; suc)

-- One rendered item: its key and its node.
record Entry (K : Set) : Set where
  constructor _↦_
  field
    key : K
    node : ℕ

module _ {K : Set} (_≟_ : DecEq K) where

  -- The node shown for a key, from the first entry with that key.
  lookup : K → List (Entry K) → Maybe ℕ
  lookup k [] = nothing
  lookup k ((k′ ↦ n) ∷ es) with k′ ≟ k
  ... | yes _ = just n
  ... | no _ = lookup k es

  -- The entries for the new keys, in their order. `fresh` is the next
  -- unused node.
  reconcile : List (Entry K) → List K → ℕ → List (Entry K)
  reconcile old [] fresh = []
  reconcile old (k ∷ ks) fresh with lookup k old
  ... | just n = (k ↦ n) ∷ reconcile old ks fresh
  ... | nothing = (k ↦ fresh) ∷ reconcile old ks (suc fresh)

  lookup-here : ∀ k n es → lookup k ((k ↦ n) ∷ es) ≡ just n
  lookup-here k n es with k ≟ k
  ... | yes _ = refl
  ... | no k≢k = ⊥-elim (k≢k refl)

  lookup-there : ∀ {k k′} n es → ¬ (k′ ≡ k) → lookup k ((k′ ↦ n) ∷ es) ≡ lookup k es
  lookup-there {k} {k′} n es k′≢k with k′ ≟ k
  ... | yes k′≡k = ⊥-elim (k′≢k k′≡k)
  ... | no _ = refl

  -- A key that the old list shows and the new list keeps has the same
  -- node afterwards, wherever it moved and whatever was inserted.
  keeps-nodes : ∀ old ks fresh {k n} → lookup k old ≡ just n → k ∈ ks →
    lookup k (reconcile old ks fresh) ≡ just n
  keeps-nodes old (k′ ∷ ks) fresh {k} {n} shown kept with k′ ≟ k
  keeps-nodes old (k′ ∷ ks) fresh {k} {n} shown kept | yes refl rewrite shown =
    lookup-here k n (reconcile old ks fresh)
  keeps-nodes old (k′ ∷ ks) fresh {k} {n} shown kept | no k′≢k with kept
  ... | here k≡k′ = ⊥-elim (k′≢k (sym k≡k′))
  ... | there later with lookup k′ old
  ...   | just m =
    trans′ (lookup-there m (reconcile old ks fresh) k′≢k)
      (keeps-nodes old ks fresh shown later)
    where
    trans′ : ∀ {a b c : Maybe ℕ} → a ≡ b → b ≡ c → a ≡ c
    trans′ refl q = q
  ...   | nothing =
    trans′ (lookup-there fresh (reconcile old ks (suc fresh)) k′≢k)
      (keeps-nodes old ks (suc fresh) shown later)
    where
    trans′ : ∀ {a b c : Maybe ℕ} → a ≡ b → b ≡ c → a ≡ c
    trans′ refl q = q

-- Moving key 3 to the front, dropping 2, and inserting 4: keys 3 and 1
-- keep nodes 2 and 0, and 4 takes the fresh node 3.
private
  open import prelude.nat using (_≟ℕ_)

  example : reconcile _≟ℕ_ ((1 ↦ 0) ∷ (2 ↦ 1) ∷ (3 ↦ 2) ∷ []) (3 ∷ 4 ∷ 1 ∷ []) 3
    ≡ (3 ↦ 2) ∷ (4 ↦ 3) ∷ (1 ↦ 0) ∷ []
  example = refl
