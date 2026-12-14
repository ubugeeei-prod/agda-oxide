{-# OPTIONS --safe --without-K #-}

module resolutions where

open import Agda.Builtin.Nat using (Nat; zero; suc; _<_; _==_)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)

-- A model of the occurrence table that elaboration fills for editor
-- navigation. Occurrences are keyed by their start byte. A later
-- resolution of a recorded occurrence replaces its target; a new
-- occurrence is kept only while the table holds fewer than [max] entries,
-- and otherwise the table is marked truncated. The native table is a
-- hash table; resolutions_test.ml checks the recorded index on sources.
-- This model does not prove that implementation.

private
  variable
    A : Set

record Entry (A : Set) : Set where
  constructor _↦_
  field
    key : Nat
    value : A

record Table (A : Set) : Set where
  constructor table
  field
    entries : List (Entry A)
    truncated : Bool

open Table using (entries; truncated)

length : List (Entry A) → Nat
length [] = zero
length (_ ∷ es) = suc (length es)

member : Nat → List (Entry A) → Bool
member k [] = false
member k ((k′ ↦ _) ∷ es) with k == k′
... | true = true
... | false = member k es

find : Nat → List (Entry A) → Maybe A
find k [] = nothing
find k ((k′ ↦ v) ∷ es) with k == k′
... | true = just v
... | false = find k es

replace : Nat → A → List (Entry A) → List (Entry A)
replace k v [] = []
replace k v ((k′ ↦ w) ∷ es) with k == k′
... | true = (k′ ↦ v) ∷ es
... | false = (k′ ↦ w) ∷ replace k v es

-- Record that the occurrence at [k] resolved to [v].
use : Nat → Nat → A → Table A → Table A
use max k v (table es dropped) with member k es
... | true = table (replace k v es) dropped
... | false with length es < max
...   | true = table ((k ↦ v) ∷ es) dropped
...   | false = table es true

==-refl : ∀ n → (n == n) ≡ true
==-refl zero = refl
==-refl (suc n) = ==-refl n

replace-length : ∀ k (v : A) es → length (replace k v es) ≡ length es
replace-length k v [] = refl
replace-length k v ((k′ ↦ w) ∷ es) with k == k′
... | true = refl
... | false rewrite replace-length k v es = refl

below-suc : ∀ a b → (a < b) ≡ true → (b < suc a) ≡ false
below-suc a zero ()
below-suc zero (suc b) _ = refl
below-suc (suc a) (suc b) p = below-suc a b p

-- The table never holds more than [max] occurrences.
bounded :
  ∀ max k (v : A) t → (max < length (entries t)) ≡ false →
  (max < length (entries (use max k v t))) ≡ false
bounded max k v (table es dropped) fits with member k es
... | true rewrite replace-length k v es = fits
... | false with length es < max in room
...   | true = below-suc (length es) max room
...   | false = fits

find-replace :
  ∀ k (v : A) es → member k es ≡ true → find k (replace k v es) ≡ just v
find-replace k v ((k′ ↦ w) ∷ es) m with k == k′ in same
... | true rewrite same = refl
... | false rewrite same = find-replace k v es m

impossible : false ≡ true → A
impossible ()

-- A recorded occurrence, or a new one while there is room, is found with
-- its latest target.
latest :
  ∀ max k (v : A) t →
  (member k (entries t) ≡ true) →
  find k (entries (use max k v t)) ≡ just v
latest max k v (table es dropped) m with member k es in recorded
... | true = find-replace k v es recorded
... | false = impossible m

room :
  ∀ max k (v : A) t →
  (member k (entries t) ≡ false) →
  (length (entries t) < max) ≡ true →
  find k (entries (use max k v t)) ≡ just v
room max k v (table es dropped) absent fits with member k es
... | true = impossible (sym absent)
  where
    sym : ∀ {x y : Bool} → x ≡ y → y ≡ x
    sym refl = refl
... | false with length es < max
...   | true rewrite ==-refl k = refl
...   | false = impossible fits

-- Once an occurrence was dropped, the index says so.
stays-truncated :
  ∀ max k (v : A) t → truncated t ≡ true → truncated (use max k v t) ≡ true
stays-truncated max k v (table es dropped) d with member k es
... | true = d
... | false with length es < max
...   | true = d
...   | false = refl
