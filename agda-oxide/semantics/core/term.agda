{-# OPTIONS --safe --without-K #-}

module term where

open import Agda.Builtin.Nat using (zero; suc; _+_) renaming (Nat to ℕ)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Equality using (_≡_; refl)

private
  variable
    A : Set

-- Globals and metavariables live in append-only stores. An identifier is the
-- position at which its entry was added.

infixl 5 _▷_

-- Add an entry at the end.
_▷_ : List A → A → List A
[] ▷ x = x ∷ []
(y ∷ ys) ▷ x = y ∷ (ys ▷ x)

size : List A → ℕ
size [] = 0
size (_ ∷ xs) = suc (size xs)

infix 5 _⟨_⟩

_⟨_⟩ : List A → ℕ → Maybe A
[] ⟨ i ⟩ = nothing
(x ∷ xs) ⟨ zero ⟩ = just x
(x ∷ xs) ⟨ suc i ⟩ = xs ⟨ i ⟩

-- Adding an entry grows the store by one, so identifiers are dense.
size-▷ : ∀ (s : List A) x → size (s ▷ x) ≡ suc (size s)
size-▷ [] x = refl
size-▷ (y ∷ ys) x rewrite size-▷ ys x = refl

-- The new entry is found at the identifier the store returned for it.
fresh : ∀ (s : List A) x → (s ▷ x) ⟨ size s ⟩ ≡ just x
fresh [] x = refl
fresh (y ∷ ys) x = fresh ys x

-- Entries never move: an identifier that was valid keeps its entry.
stable : ∀ (s : List A) x i v → s ⟨ i ⟩ ≡ just v → (s ▷ x) ⟨ i ⟩ ≡ just v
stable (y ∷ ys) x zero v p = p
stable (y ∷ ys) x (suc i) v p = stable ys x i v p

-- Nothing is stored at or beyond the size: there are no dangling identifiers.
beyond : ∀ (s : List A) → s ⟨ size s ⟩ ≡ nothing
beyond [] = refl
beyond (y ∷ ys) = beyond ys

-- The native stores are growable arrays with a capacity limit; resizing and
-- the limit are covered by the executable cases.

-- Publishing a private branch table preserves every ordinal, including
-- missing branches and lookups beyond the end.
publish : List A → List A
publish [] = []
publish (x ∷ xs) = x ∷ publish xs

published-branch : ∀ (branches : List A) ordinal →
  publish branches ⟨ ordinal ⟩ ≡ branches ⟨ ordinal ⟩
published-branch [] ordinal = refl
published-branch (x ∷ xs) zero = refl
published-branch (x ∷ xs) (suc ordinal) = published-branch xs ordinal

-- A checkpoint keeps a checked payload and a table of writable entries.
-- A root edits its own table and keeps the payload shared.
record Checkpoint (Payload Entry : Set) : Set where
  constructor checkpoint
  field
    payload : Payload
    entries : List Entry

replace : List A → ℕ → A → List A
replace [] i value = []
replace (x ∷ xs) zero value = value ∷ xs
replace (x ∷ xs) (suc i) value = x ∷ replace xs i value

write-entry : ∀ {Payload Entry : Set} →
  Checkpoint Payload Entry → ℕ → Entry → Checkpoint Payload Entry
write-entry (checkpoint payload entries) i value =
  checkpoint payload (replace entries i value)

write-keeps-payload : ∀ {Payload Entry : Set}
  (saved : Checkpoint Payload Entry) i value →
  Checkpoint.payload (write-entry saved i value) ≡ Checkpoint.payload saved
write-keeps-payload (checkpoint payload entries) i value = refl

write-keeps-size : ∀ (entries : List A) i value →
  size (replace entries i value) ≡ size entries
write-keeps-size [] i value = refl
write-keeps-size (x ∷ xs) zero value = refl
write-keeps-size (x ∷ xs) (suc i) value rewrite write-keeps-size xs i value = refl

-- Moving the offset in an immutable string and detaching a shorter backing
-- range describe the same tail. Bytes stand for the UTF-8 storage here.
drop : ℕ → List A → List A
drop zero bytes = bytes
drop (suc count) [] = []
drop (suc count) (_ ∷ bytes) = drop count bytes

drop-empty : ∀ count → drop {A = A} count [] ≡ []
drop-empty zero = refl
drop-empty (suc count) = refl

drop-offset : ∀ {B : Set} first second (bytes : List B) →
  drop (first + second) bytes ≡ drop second (drop first bytes)
drop-offset zero second bytes = refl
drop-offset {B = B} (suc first) second [] rewrite drop-empty {A = B} second = refl
drop-offset (suc first) second (_ ∷ bytes) = drop-offset first second bytes

-- Adding one rule to its head's bucket preserves the search order of a
-- table rebuilt by filtering the full newest-first list.
module RewriteBucket where
  open import Agda.Builtin.Bool using (true; false)
  open import Agda.Builtin.Nat using (_==_)

  record Rule : Set where
    constructor rule
    field
      head : ℕ
      body : ℕ

  for-head : ℕ → List Rule → List Rule
  for-head h [] = []
  for-head h (r ∷ rest) with h == Rule.head r
  ... | true = r ∷ for-head h rest
  ... | false = for-head h rest

  same-head : ∀ h → (h == h) ≡ true
  same-head zero = refl
  same-head (suc h) = same-head h

  prepend-equivalent : ∀ h body rest →
    for-head h (rule h body ∷ rest) ≡ rule h body ∷ for-head h rest
  prepend-equivalent h body rest rewrite same-head h = refl

-- The binder-free fragment recognized in a solved family. A capture at
-- slot i has index suc i in the environment extended by the operand.
module IndependentFamily (V : Set) (apply : V → V → V) (project : ℕ → V → V) where
  data Body : Set where
    fixed : V → Body
    capture : ℕ → Body
    app : Body → Body → Body
    proj : ℕ → Body → Body

  extend : V → (ℕ → V) → ℕ → V
  extend x env zero = x
  extend x env (suc i) = env i

  interpret : Body → (ℕ → V) → V
  interpret (fixed value) env = value
  interpret (capture i) env = env (suc i)
  interpret (app f a) env = apply (interpret f env) (interpret a env)
  interpret (proj i r) env = project i (interpret r env)

  independent : ∀ body env x y →
    interpret body (extend x env) ≡ interpret body (extend y env)
  independent (fixed _) env x y = refl
  independent (capture _) env x y = refl
  independent (app f a) env x y
    rewrite independent f env x y | independent a env x y = refl
  independent (proj i r) env x y rewrite independent r env x y = refl
