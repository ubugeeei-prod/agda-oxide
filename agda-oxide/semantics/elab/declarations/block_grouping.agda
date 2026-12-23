{-# OPTIONS --safe --without-K #-}

module block_grouping where

open import Agda.Builtin.Nat using (zero; suc; _+_; _==_) renaming (Nat to ℕ)
open import Agda.Builtin.Bool using (true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)

-- An entry belongs to the function or datatype that a number names. A group
-- holds the entries of one name.

record Entry (Body : Set) : Set where
  constructor _∶_
  field
    name : ℕ
    body : Body

record Group (Body : Set) : Set where
  constructor group
  field
    name : ℕ
    bodies : List Body

module _ {Body : Set} where

  size : List Body → ℕ
  size [] = 0
  size (_ ∷ bodies) = suc (size bodies)

  snoc : List Body → Body → List Body
  snoc [] body = body ∷ []
  snoc (first ∷ bodies) body = first ∷ snoc bodies body

  -- Add an entry to the group of its name, or open a group after all others.
  add : Entry Body → List (Group Body) → List (Group Body)
  add (name ∶ body) [] = group name (body ∷ []) ∷ []
  add (name ∶ body) (group other bodies ∷ groups) with name == other
  ... | true = group other (snoc bodies body) ∷ groups
  ... | false = group other bodies ∷ add (name ∶ body) groups

  interleave : List (Group Body) → List (Entry Body) → List (Group Body)
  interleave groups [] = groups
  interleave groups (entry ∷ entries) = interleave (add entry groups) entries

  total : List (Group Body) → ℕ
  total [] = 0
  total (group _ bodies ∷ groups) = size bodies + total groups

  count : List (Entry Body) → ℕ
  count [] = 0
  count (_ ∷ entries) = suc (count entries)

  +-suc : ∀ m n → m + suc n ≡ suc (m + n)
  +-suc zero n = refl
  +-suc (suc m) n rewrite +-suc m n = refl

  snoc-size : ∀ bodies body → size (snoc bodies body) ≡ suc (size bodies)
  snoc-size [] body = refl
  snoc-size (_ ∷ bodies) body rewrite snoc-size bodies body = refl

  add-total : ∀ entry groups → total (add entry groups) ≡ suc (total groups)
  add-total entry [] = refl
  add-total (name ∶ body) (group other bodies ∷ groups) with name == other
  ... | true rewrite snoc-size bodies body = refl
  ... | false
    rewrite add-total (name ∶ body) groups
          | +-suc (size bodies) (total groups) = refl

  -- Grouping keeps every entry exactly once.
  interleave-total : ∀ groups entries →
    total (interleave groups entries) ≡ count entries + total groups
  interleave-total groups [] = refl
  interleave-total groups (entry ∷ entries)
    rewrite interleave-total (add entry groups) entries
          | add-total entry groups
          | +-suc (count entries) (total groups) = refl

-- A group stands where its first entry was, and keeps the written order.
_ : interleave [] ((0 ∶ 10) ∷ (1 ∶ 20) ∷ (0 ∶ 11) ∷ (1 ∶ 21) ∷ [])
      ≡ group 0 (10 ∷ 11 ∷ []) ∷ group 1 (20 ∷ 21 ∷ []) ∷ []
_ = refl

-- Signatures, ellipses, and anonymous constructors are covered by the
-- executable cases.
