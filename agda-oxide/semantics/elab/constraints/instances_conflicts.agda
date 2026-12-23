{-# OPTIONS --safe --without-K #-}

module instances_conflicts where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)

-- In this fragment a registered instance is indexed by its rigid
-- carrier key. An explicit witness can ignore this index by irrelevance.
module CarrierLookup where
  data Key : Set where
    sort arrow : Key

  carrier : Key → Set₁
  carrier sort  = Set
  carrier arrow = Set → Set

  record Class .(A : Set₁) : Set where
    field tag : Bool

  explicit : ∀ {a b} → Class (carrier a) → Class (carrier b)
  explicit evidence = evidence

  record Selected (a b : Key) : Set where
    field
      key : a ≡ b
      witness : Class (carrier a)

  supply : ∀ {a b} → Selected a b → Class (carrier b)
  supply {a} {b} selection = explicit {a} {b} (Selected.witness selection)

  data Empty : Set where

  no-sort : Selected sort arrow → Empty
  no-sort selection with Selected.key selection
  ... | ()

  no-arrow : Selected arrow sort → Empty
  no-arrow selection with Selected.key selection
  ... | ()
