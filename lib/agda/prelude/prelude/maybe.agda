{-# OPTIONS --safe --without-K #-}

-- Optional values.
module prelude.maybe where

open import Agda.Builtin.Maybe public using (Maybe; just; nothing)

maybe : ∀ {a b} {A : Set a} {B : Set b} → (A → B) → B → Maybe A → B
maybe f d (just x) = f x
maybe f d nothing = d

map : ∀ {a b} {A : Set a} {B : Set b} → (A → B) → Maybe A → Maybe B
map f (just x) = just (f x)
map f nothing = nothing

infixl 1 _>>=_

_>>=_ : ∀ {a b} {A : Set a} {B : Set b} → Maybe A → (A → Maybe B) → Maybe B
just x >>= f = f x
nothing >>= f = nothing

from-maybe : ∀ {a} {A : Set a} → A → Maybe A → A
from-maybe d (just x) = x
from-maybe d nothing = d
