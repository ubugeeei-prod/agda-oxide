{-# OPTIONS --safe --without-K #-}
module check where
open import Agda.Builtin.Equality using (_≡_; refl)

data Outcome : Set where
  checked lexical syntax-failed typing resource import-refused : Outcome
data Accepted : Outcome → Set where success : Accepted checked
data Empty : Set where

resource-never-accepted : Accepted resource → Empty
resource-never-accepted ()
typing-never-accepted : Accepted typing → Empty
typing-never-accepted ()
lexical-never-accepted : Accepted lexical → Empty
lexical-never-accepted ()

import-refusal-never-accepted : Accepted import-refused → Empty
import-refusal-never-accepted ()

data ImportReply : Set where missing loaded refused : ImportReply

resolve : ImportReply → ImportReply → ImportReply
resolve missing embedded = embedded
resolve loaded _ = loaded
resolve refused _ = refused

refusal-prevents-fallback : ∀ embedded → resolve refused embedded ≡ refused
refusal-prevents-fallback embedded = refl

module SerialAdmission where
  open import Agda.Builtin.List using (List; []; _∷_)
  open import Agda.Builtin.Nat using (Nat; zero; suc)

  data Entry : Set where
    seen saved : Nat → Entry

  data Finalized : List Entry → Set where
    empty : Finalized []
    saved-head : ∀ {key entries} → Finalized entries → Finalized (saved key ∷ entries)

  data Retires : List Entry → List Entry → Set where
    oldest : ∀ {key rest} → Finalized rest → Retires (seen key ∷ rest) rest
    below : ∀ {before after} (entry : Entry) →
      Retires before after → Retires (entry ∷ before) (entry ∷ after)

  data Retirement (before : List Entry) : Set where
    no-candidate : Finalized before → Retirement before
    removed : (after : List Entry) → Retires before after → Retirement before

  retire : (entries : List Entry) → Retirement entries
  retire [] = no-candidate empty
  retire (entry ∷ rest) with retire rest
  ... | removed kept proof = removed (entry ∷ kept) (below entry proof)
  ... | no-candidate finalized with entry
  ...   | seen key = removed rest (oldest finalized)
  ...   | saved key = no-candidate (saved-head finalized)

  saved-keys : List Entry → List Nat
  saved-keys [] = []
  saved-keys (seen _ ∷ rest) = saved-keys rest
  saved-keys (saved key ∷ rest) = key ∷ saved-keys rest

  with-key : ∀ key {xs ys : List Nat} → xs ≡ ys → (key ∷ xs) ≡ (key ∷ ys)
  with-key key refl = refl

  preserves-saved : ∀ {before after} → Retires before after →
    saved-keys after ≡ saved-keys before
  preserves-saved (oldest _) = refl
  preserves-saved (below (seen _) proof) = preserves-saved proof
  preserves-saved (below (saved key) proof) = with-key key (preserves-saved proof)

  size : List Entry → Nat
  size [] = zero
  size (_ ∷ rest) = suc (size rest)

  same-successor : ∀ {m n} → m ≡ n → suc m ≡ suc n
  same-successor refl = refl

  admits-within-capacity : ∀ {before after} → Retires before after →
    suc (size after) ≡ size before
  admits-within-capacity (oldest _) = refl
  admits-within-capacity (below _ proof) = same-successor (admits-within-capacity proof)

-- Checked imports kept across editor rechecks (`from_syntax_editor`).
--
-- A prefix is reused only when every module it loaded resolves again to the
-- identity it had: the same path, library, and bytes, modelled as one
-- number. The cache lists its prefixes from the most to the least recently
-- used. Admitting a prefix of weight `w` under the limit `limit` keeps the
-- longest run of recent prefixes that fits beside it, which is what
-- evicting the least recently used one at a time until it fits leaves. A
-- prefix heavier than the limit leaves the cache as it was. The
-- implementation applies one such weight per bound: the count (weight 1),
-- steps, kernel entries, and source bytes.
module EditorImports where
  open import Agda.Builtin.List using (List; []; _∷_)
  open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _-_)
  open import Agda.Builtin.Bool using (Bool; true; false)

  data Decision (A : Set) : Set where
    yes : A → Decision A
    no : Decision A

  same-successor : ∀ {m n : Nat} → m ≡ n → suc m ≡ suc n
  same-successor refl = refl

  decide : (m n : Nat) → Decision (m ≡ n)
  decide zero zero = yes refl
  decide zero (suc n) = no
  decide (suc m) zero = no
  decide (suc m) (suc n) with decide m n
  ... | yes equal = yes (same-successor equal)
  ... | no = no

  record Input : Set where
    field
      name identity : Nat

  data All {A : Set} (P : A → Set) : List A → Set where
    [] : All P []
    _∷_ : ∀ {x xs} → P x → All P xs → All P (x ∷ xs)

  -- Resolve each recorded name in order and compare the identities.
  validate : (Nat → Nat) → List Input → Bool
  validate resolve [] = true
  validate resolve (input ∷ inputs) with decide (resolve (Input.name input)) (Input.identity input)
  ... | yes _ = validate resolve inputs
  ... | no = false

  unchanged : (Nat → Nat) → Input → Set
  unchanged resolve input = resolve (Input.name input) ≡ Input.identity input

  -- A validated prefix read nothing that has changed since it was recorded.
  validated-unchanged : ∀ resolve inputs → validate resolve inputs ≡ true →
    All (unchanged resolve) inputs
  validated-unchanged resolve [] _ = []
  validated-unchanged resolve (input ∷ inputs) valid
    with decide (resolve (Input.name input)) (Input.identity input)
  ... | yes equal = equal ∷ validated-unchanged resolve inputs valid

  data _≤_ : Nat → Nat → Set where
    z≤n : ∀ {n} → zero ≤ n
    s≤s : ∀ {m n} → m ≤ n → suc m ≤ suc n

  _≤?_ : (m n : Nat) → Decision (m ≤ n)
  zero ≤? n = yes z≤n
  suc m ≤? zero = no
  suc m ≤? suc n with m ≤? n
  ... | yes below = yes (s≤s below)
  ... | no = no

  plus-monotone : ∀ k {m n} → m ≤ n → (k + m) ≤ (k + n)
  plus-monotone zero below = below
  plus-monotone (suc k) below = s≤s (plus-monotone k below)

  give-back : ∀ {m n} → m ≤ n → m + (n - m) ≡ n
  give-back z≤n = refl
  give-back (s≤s below) = same-successor (give-back below)

  transport : ∀ {a b c} → a ≡ b → c ≤ a → c ≤ b
  transport refl below = below

  module Admission (Entry : Set) (weight : Entry → Nat) where
    total : List Entry → Nat
    total [] = zero
    total (entry ∷ entries) = weight entry + total entries

    -- The most recent entries that fit within the budget, in order.
    keep : Nat → List Entry → List Entry
    keep budget [] = []
    keep budget (entry ∷ entries) with weight entry ≤? budget
    ... | yes _ = entry ∷ keep (budget - weight entry) entries
    ... | no = []

    admit : Nat → Entry → List Entry → List Entry
    admit limit entry entries with weight entry ≤? limit
    ... | yes _ = entry ∷ keep (limit - weight entry) entries
    ... | no = entries

    kept-within : ∀ budget entries → total (keep budget entries) ≤ budget
    kept-within budget [] = z≤n
    kept-within budget (entry ∷ entries) with weight entry ≤? budget
    ... | yes fits =
      transport (give-back fits)
        (plus-monotone (weight entry) (kept-within (budget - weight entry) entries))
    ... | no = z≤n

    -- The cache never retains more than its limit.
    admitted-within : ∀ limit entry entries → total entries ≤ limit →
      total (admit limit entry entries) ≤ limit
    admitted-within limit entry entries within with weight entry ≤? limit
    ... | yes fits =
      transport (give-back fits)
        (plus-monotone (weight entry) (kept-within (limit - weight entry) entries))
    ... | no = within

    -- Eviction removes only the least recently used entries.
    data Prefix : List Entry → List Entry → Set where
      empty : ∀ {entries} → Prefix [] entries
      next : ∀ {entry kept entries} → Prefix kept entries →
        Prefix (entry ∷ kept) (entry ∷ entries)

    kept-recent : ∀ budget entries → Prefix (keep budget entries) entries
    kept-recent budget [] = empty
    kept-recent budget (entry ∷ entries) with weight entry ≤? budget
    ... | yes _ = next (kept-recent (budget - weight entry) entries)
    ... | no = empty
