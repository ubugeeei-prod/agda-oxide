{-# OPTIONS --safe --without-K #-}

module options_flags where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)

------------------------------------------------------------------------
-- Library flags come before the module's OPTIONS

-- The `flags:` field of the library file that owns a module is applied as
-- one more pragma, before the module's own OPTIONS pragmas. Options are
-- numbered, and a pragma is the list of values it writes, in order.

open import Agda.Builtin.Nat using (zero; suc; _==_) renaming (Nat to ℕ)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)

Options : Set
Options = ℕ → Bool

data Write : Set where
  set : ℕ → Bool → Write

Pragma : Set
Pragma = List Write

if_then_else_ : {A : Set} → Bool → A → A → A
if true then x else y = x
if false then x else y = y

write : Write → Options → Options
write (set k b) o j = if k == j then b else o j

apply : Pragma → Options → Options
apply [] o = o
apply (w ∷ ws) o = apply ws (write w o)

_++_ : {A : Set} → List A → List A → List A
[] ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

concat : List Pragma → Pragma
concat [] = []
concat (p ∷ ps) = p ++ concat ps

-- The module's options: its library's flags, then its pragmas in order.
module-options : (flags : Pragma) → List Pragma → Options → Options
module-options flags pragmas = apply (flags ++ concat pragmas)

-- The last value a pragma writes to an option, if it writes one.
last : ℕ → Pragma → Maybe Bool
last j [] = nothing
last j (set k b ∷ ws) with last j ws | k == j
... | just c | _ = just c
... | nothing | true = just b
... | nothing | false = nothing

-- An option holds the last value written to it, or its previous value.
from : Maybe Bool → Bool → Bool
from (just b) _ = b
from nothing b = b

apply-last : ∀ ws o j → apply ws o j ≡ from (last j ws) (o j)
apply-last [] o j = refl
apply-last (set k b ∷ ws) o j
  rewrite apply-last ws (write (set k b) o) j
  with last j ws | k == j
... | just c | _ = refl
... | nothing | true = refl
... | nothing | false = refl

apply-++ : ∀ xs ys o → apply (xs ++ ys) o ≡ apply ys (apply xs o)
apply-++ [] ys o = refl
apply-++ (x ∷ xs) ys o = apply-++ xs ys (write x o)

-- A pragma decides every option it writes: what the library's flags said
-- about it no longer matters.
pragma-wins : ∀ flags pragmas o j {b} → last j (concat pragmas) ≡ just b →
  module-options flags pragmas o j ≡ b
pragma-wins flags pragmas o j eq
  rewrite apply-++ flags (concat pragmas) o
        | apply-last (concat pragmas) (apply flags o) j
        | eq = refl

-- An option the pragmas leave alone keeps the value the flags gave it.
flag-stands : ∀ flags pragmas o j → last j (concat pragmas) ≡ nothing →
  module-options flags pragmas o j ≡ apply flags o j
flag-stands flags pragmas o j eq
  rewrite apply-++ flags (concat pragmas) o
        | apply-last (concat pragmas) (apply flags o) j
        | eq = refl
