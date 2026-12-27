{-# OPTIONS --safe --without-K #-}

module metas_closed where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (zero; suc; _+_) renaming (Nat to ℕ)

-- A finite dependency tree represents the code and captures inspected
-- at one instant. Reuse within this model refers to the same subtree.
-- A cycle or a missing body has no certificate.
data Dependency : Set where
  inert unknown pending : Dependency
  named : Dependency → Dependency
  both : Dependency → Dependency → Dependency

data Reaches : Dependency → Set where
  here : Reaches pending
  through : ∀ {x} → Reaches x → Reaches (named x)
  left : ∀ {x y} → Reaches x → Reaches (both x y)
  right : ∀ {x y} → Reaches y → Reaches (both x y)

_∧_ : Bool → Bool → Bool
true ∧ y = y
false ∧ _ = false

closed : ℕ → Dependency → Bool
closed zero _ = false
closed (suc _) inert = true
closed (suc _) unknown = false
closed (suc _) pending = false
closed (suc n) (named x) = closed n x
closed (suc n) (both x y) = closed n x ∧ closed n y

-- Regardless of the depth bound, no pending dependency is certified.
retain : ∀ {x} → Reaches x → ∀ n → closed n x ≡ false
retain _ zero = refl
retain here (suc n) = refl
retain (through reach) (suc n) = retain reach n
retain (left reach) (suc n) rewrite retain reach n = refl
retain (right {x} reach) (suc n) with closed n x
... | true = retain reach n
... | false = refl

shared : ∀ x n → closed n x ≡ true → closed (suc n) (both x x) ≡ true
shared x n eq rewrite eq = refl

-- Enlarging the depth allowance preserves every completed certificate.
extend : ∀ n extra x → closed n x ≡ true → closed (n + extra) x ≡ true
extend zero _ _ ()
extend (suc _) _ inert _ = refl
extend (suc _) _ unknown ()
extend (suc _) _ pending ()
extend (suc n) extra (named x) ok = extend n extra x ok
extend (suc n) extra (both x y) ok with closed n x in eq
... | true rewrite extend n extra x eq = extend n extra y ok
... | false with ok
...   | ()

-- A store check uses a completed prefix and a freshly scanned suffix.
-- Only the prefix may contain a frozen parameter still kept by the
-- declaration. The classification belongs to the current inquiry.
module Store where
  data Slot : Set where
    solved kept waiting : Slot

  data Contains (x : Slot) : List Slot → Set where
    first : ∀ {xs} → Contains x (x ∷ xs)
    later : ∀ {y xs} → Contains x xs → Contains x (y ∷ xs)

  scan : Bool → List Slot → Bool
  scan allow [] = true
  scan allow (solved ∷ xs) = scan allow xs
  scan true (kept ∷ xs) = scan true xs
  scan false (kept ∷ _) = false
  scan allow (waiting ∷ _) = false

  _++_ : List Slot → List Slot → List Slot
  [] ++ ys = ys
  (x ∷ xs) ++ ys = x ∷ (xs ++ ys)

  -- A later scan continues behind the prefix that an earlier one accepted.
  continue : ∀ allow xs {ys} → scan allow xs ≡ true →
             scan allow (xs ++ ys) ≡ scan allow ys
  continue allow [] ok = refl
  continue allow (solved ∷ xs) ok = continue allow xs ok
  continue true (kept ∷ xs) ok = continue true xs ok
  continue false (kept ∷ _) ()
  continue allow (waiting ∷ _) ()

  settled : List Slot → List Slot → Bool
  settled prefix recent = scan false recent ∧ scan true prefix

  reject : ∀ allow {xs} → Contains waiting xs → scan allow xs ≡ false
  reject allow first = refl
  reject allow (later {solved} p) = reject allow p
  reject true (later {kept} p) = reject true p
  reject false (later {kept} p) = refl
  reject allow (later {waiting} p) = refl

  prefix-pending : ∀ {xs} ys → Contains waiting xs → settled xs ys ≡ false
  prefix-pending ys p with scan false ys
  ... | true = reject true p
  ... | false = refl

  local-pending : ∀ xs {ys} → Contains waiting ys → settled xs ys ≡ false
  local-pending xs p rewrite reject false p = refl

  local-kept : ∀ xs {ys} → Contains kept ys → settled xs ys ≡ false
  local-kept xs first = refl
  local-kept xs (later {solved} p) = local-kept xs p
  local-kept xs (later {kept} p) = refl
  local-kept xs (later {waiting} p) = refl

  -- A record can use the same parameter in several methods. The order,
  -- multiplicity and number of reads need not match the store layout.
  data Reads (xs ys : List Slot) : List Slot → Set where
    end : Reads xs ys []
    old : ∀ {x rest} → Contains x xs → Reads xs ys rest → Reads xs ys (x ∷ rest)
    new : ∀ {x rest} → Contains x ys → Reads xs ys rest → Reads xs ys (x ∷ rest)

  readback : ∀ {xs ys fields} → Reads xs ys fields →
             settled xs ys ≡ true → scan true fields ≡ true
  readback end ok = refl
  readback (old {solved} _ rest) ok = readback rest ok
  readback (old {kept} _ rest) ok = readback rest ok
  readback {ys = ys} (old {waiting} p _) ok rewrite prefix-pending ys p with ok
  ... | ()
  readback (new {solved} _ rest) ok = readback rest ok
  readback {xs} (new {kept} p _) ok rewrite local-kept xs p with ok
  ... | ()
  readback {xs} (new {waiting} p _) ok rewrite local-pending xs p with ok
  ... | ()
