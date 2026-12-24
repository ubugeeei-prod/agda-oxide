{-# OPTIONS --safe --without-K #-}

module applied_arguments where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Nat using () renaming (Nat to ℕ)

-- The arguments that the members of an applied module can share. A
-- definition applied to variables keeps its name in their signatures.
data Term : Set where
  var def : ℕ → Term
  app : Term → Term → Term
  other : ℕ → Term

builder : Term → Maybe Term
builder (def id) = just (def id)
builder (app fn (var index)) with builder fn
... | just fn = just (app fn (var index))
... | nothing = nothing
builder _ = nothing

data Builder : Term → Set where
  name : ∀ id → Builder (def id)
  apply : ∀ {fn} → Builder fn → ∀ index → Builder (app fn (var index))

-- Whatever is kept is the argument as written, and it has the shape.
builder-same : ∀ term {kept} → builder term ≡ just kept → kept ≡ term
builder-same (def id) refl = refl
builder-same (app fn (var index)) accepted with builder fn in head
builder-same (app fn (var index)) refl | just kept
  rewrite builder-same fn head = refl

builder-shape : ∀ term {kept} → builder term ≡ just kept → Builder term
builder-shape (def id) _ = name id
builder-shape (app fn (var index)) accepted with builder fn in head
... | just _ = apply (builder-shape fn head) index

builder-complete : ∀ {term} → Builder term → builder term ≡ just term
builder-complete (name id) = refl
builder-complete (apply fn index) rewrite builder-complete fn = refl

-- A member type is written with its calls named. An attempt that runs out
-- of its share of the budget is dropped for the next one, and the last
-- attempt has the whole budget. Each form reads back to the same value, so
-- the choice never changes the meaning of the type.
choose : {A : Set} → Maybe A → Maybe A → A → A
choose (just named) _ _ = named
choose nothing (just unfolded) _ = unfolded
choose nothing nothing last = last

module _ {A V : Set} (value : A → V) (v : V) where
  Reads : Maybe A → Set
  Reads attempt = ∀ {term} → attempt ≡ just term → value term ≡ v

  choose-reads : ∀ named unfolded {last} → Reads named → Reads unfolded →
    value last ≡ v → value (choose named unfolded last) ≡ v
  choose-reads (just _) _ named _ _ = named refl
  choose-reads nothing (just _) _ unfolded _ = unfolded refl
  choose-reads nothing nothing _ _ last = last
