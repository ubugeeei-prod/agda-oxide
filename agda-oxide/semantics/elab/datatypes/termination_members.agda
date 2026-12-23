{-# OPTIONS --safe --without-K #-}

module termination_members where

open import Agda.Builtin.Nat using (zero; suc) renaming (Nat to ℕ)
open import Agda.Builtin.Equality using (_≡_; refl)

-- Project the set of mentioned mutual members onto one fixed name.
-- A lookup window may miss any number of opportunities for reuse.
-- A hit needs a completed visit to the same subtree and evidence
-- that the current set still contains everything found then.
module MemberVisits where
  data Mark : Set where
    absent present : Mark

  data Tree : Set where
    other member : Tree
    app : Tree → Tree → Tree

  scan : Tree → Mark → Mark
  scan other s = s
  scan member s = present
  scan (app f x) s = scan x (scan f s)

  preserved : ∀ t → scan t present ≡ present
  preserved other = refl
  preserved member = refl
  preserved (app f x) rewrite preserved f = preserved x

  data Includes : Mark → Mark → Set where
    empty : ∀ {s} → Includes s absent
    kept : Includes present present

  data Visit : Tree → Mark → Mark → Set where
    ignore : ∀ {s} → Visit other s s
    record-member : ∀ {s} → Visit member s present
    descend : ∀ {f x a b c} →
      Visit f a b → Visit x b c → Visit (app f x) a c
    reuse : ∀ {t a b c} → Visit t a b → Includes c b → Visit t c c

  stable : ∀ t {a b c} → scan t a ≡ b → Includes c b → scan t c ≡ c
  stable t {absent} {absent} {absent} eq empty = eq
  stable t {present} {absent} {absent} eq empty
    with scan t present | preserved t
  ... | .present | refl with eq
  ... | ()
  stable t {c = present} _ _ = preserved t

  agrees : ∀ {t a b} → Visit t a b → scan t a ≡ b
  agrees ignore = refl
  agrees record-member = refl
  agrees (descend left right) rewrite agrees left = agrees right
  agrees (reuse {t} earlier included) = stable t (agrees earlier) included

  -- A call into a completed component cannot be a call back into
  -- the active component. Its arguments still contribute their marks.
  data Target : Set where
    completed active : Target

  head : Target → Tree
  head completed = other
  head active = member

  inspect : Target → Tree → Mark → Mark
  inspect completed args s = scan args s
  inspect active args s = present

  inspect-agrees : ∀ h args s →
    inspect h args s ≡ scan (app (head h) args) s
  inspect-agrees completed args s = refl
  inspect-agrees active args s rewrite preserved args = refl

  -- Each argument is a variable. A completed scan must establish
  -- absence for the solution applied to these variables. The lemma
  -- only licenses keeping the call for this member query.
  variables : ℕ → Tree
  variables zero = other
  variables (suc n) = app (variables n) other

  unchanged : ∀ n s → scan (variables n) s ≡ s
  unchanged zero s = refl
  unchanged (suc n) s = unchanged n s

  keep-call : ∀ n image s → scan image absent ≡ absent →
    scan (variables n) s ≡ scan image s
  keep-call n image s complete
    rewrite unchanged n s | stable image {c = s} complete empty = refl
