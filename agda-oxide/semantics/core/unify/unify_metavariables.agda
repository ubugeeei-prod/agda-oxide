{-# OPTIONS --safe --without-K #-}

module unify_metavariables where

open import Agda.Builtin.Nat using (zero; suc) renaming (Nat to ℕ)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Equality using (_≡_; refl)

-- The payloads are abstract. Each write records the previous cell, and
-- undo visits the writes newest first, including repeated writes.
read : ℕ → List ℕ → ℕ
read i [] = 0
read zero (x ∷ xs) = x
read (suc i) (x ∷ xs) = read i xs

write : ℕ → ℕ → List ℕ → List ℕ
write i value [] = []
write zero value (x ∷ xs) = value ∷ xs
write (suc i) value (x ∷ xs) = x ∷ write i value xs

undo-write : ∀ i value cells →
  write i (read i cells) (write i value cells) ≡ cells
undo-write i value [] = refl
undo-write zero value (x ∷ xs) = refl
undo-write (suc i) value (x ∷ xs) rewrite undo-write i value xs = refl

data Edit : Set where
  set-at : ℕ → ℕ → Edit

apply-edits : List Edit → List ℕ → List ℕ
apply-edits [] cells = cells
apply-edits (set-at i value ∷ edits) cells =
  apply-edits edits (write i value cells)

undo-edits : List Edit → List ℕ → List ℕ → List ℕ
undo-edits [] original final = final
undo-edits (set-at i value ∷ edits) original final =
  write i (read i original) (undo-edits edits (write i value original) final)

rollback-restores-cells : ∀ edits cells →
  undo-edits edits cells (apply-edits edits cells) ≡ cells
rollback-restores-cells [] cells = refl
rollback-restores-cells (set-at i value ∷ edits) cells
  rewrite rollback-restores-cells edits (write i value cells) =
  undo-write i value cells

-- A local opaque signature may refer to an index that the enclosing
-- definition will solve. Its own hole must be solved at the signature.
-- Model the two assignment attempts for distinct flexible heads. A failed
-- attempt leaves the other direction available. The result names the
-- surviving head, or nothing when control passes to the pruning rules.
module SealedIndices where
  open import Agda.Builtin.Nat using (_<_)

  not : Bool → Bool
  not true = false
  not false = true

  _∧_ _∨_ : Bool → Bool → Bool
  true ∧ b = b
  false ∧ _ = false
  true ∨ _ = true
  false ∨ b = b

  data Meta : Set where
    meta : (birth : ℕ) (kept : Bool) → Meta

  right-first : ℕ → Meta → Meta → Bool
  right-first mark (meta x k) (meta y l) =
    (k ∧ (not l ∨ (x < y))) ∨
    ((x < mark) ∧ (not (y < mark) ∧ not l))

  attempt : (try-right : Bool) (x y : ℕ) (can-assign-x can-assign-y : Bool) →
            Maybe ℕ
  attempt true  x y _     true  = just x
  attempt true  x y true  false = just y
  attempt true  x y false false = nothing
  attempt false x y true  _     = just y
  attempt false x y false true  = just x
  attempt false x y false false = nothing

  survivor : ℕ → Meta → Meta → Bool → Bool → Maybe ℕ
  survivor mark (meta x k) (meta y l) =
    attempt (right-first mark (meta x k) (meta y l)) x y

  -- If the signature's unkept hole can be assigned, the enclosing unknown
  -- survives in both orientations, whether or not that unknown is kept.
  outer-left : ∀ mark x y k ok → (x < mark) ≡ true → (y < mark) ≡ false →
    survivor mark (meta x k) (meta y false) ok true ≡ just x
  outer-left mark x y true ok before after = refl
  outer-left mark x y false ok before after rewrite before | after = refl

  outer-right : ∀ mark x y k ok → (x < mark) ≡ true → (y < mark) ≡ false →
    survivor mark (meta y false) (meta x k) true ok ≡ just x
  outer-right mark x y k ok before after rewrite after = refl

  never-right : ∀ a b → (a ∧ (not b ∧ false)) ≡ false
  never-right false b = refl
  never-right true true = refl
  never-right true false = refl

  -- A kept local head takes priority even across the signature boundary.
  keep-left : ∀ mark x y ok →
    survivor mark (meta x true) (meta y false) ok true ≡ just x
  keep-left mark x y ok = refl

  keep-right : ∀ mark x y ok →
    survivor mark (meta x false) (meta y true) true ok ≡ just y
  keep-right mark x y ok rewrite never-right (x < mark) (y < mark) = refl

  -- When both are kept, the older head wins.
  older-left : ∀ mark x y ok → (x < y) ≡ true →
    survivor mark (meta x true) (meta y true) ok true ≡ just x
  older-left mark x y ok older rewrite older = refl

  older-right : ∀ mark x y ok → (x < y) ≡ false →
    survivor mark (meta x true) (meta y true) true ok ≡ just y
  older-right mark x y ok newer
    rewrite newer | never-right (x < mark) (y < mark) = refl

  at-zero : ∀ x → (x < 0) ≡ false
  at-zero zero = refl
  at-zero (suc n) = refl

  -- Inside either scope, orientation agrees with a check without a mark.
  same-scope : ∀ mark x y k l → (x < mark) ≡ (y < mark) →
    right-first mark (meta x k) (meta y l) ≡ right-first 0 (meta x k) (meta y l)
  same-scope mark x y k l same rewrite same | at-zero x with y < mark
  ... | true = refl
  ... | false = refl

  -- No preference can change the outcome when at most one direction
  -- passes the scope and assignment checks.
  only-left : ∀ first x y → attempt first x y true false ≡ just y
  only-left true x y = refl
  only-left false x y = refl

  only-right : ∀ first x y → attempt first x y false true ≡ just x
  only-right true x y = refl
  only-right false x y = refl

  neither : ∀ first x y → attempt first x y false false ≡ nothing
  neither true x y = refl
  neither false x y = refl

-- Here c's implicit index is unknown while the opaque type is checked.
-- Checking the enclosing result eventually fixes it to the chosen index.
module OpaqueIndex (F : ℕ → Set) (make : {n : ℕ} → ℕ → F n)
                   (T : (n : ℕ) → F n → Set)
                   (witness : {n : ℕ} (x : F n) → T n x)
                   (use : {n : ℕ} (x : F n) → T n x → F n) where
  through-signature : (n : ℕ) → F n
  through-signature n = use c f
    where
    c = make 1
    opaque
      f : T _ c
      f = witness c

-- A solution can keep the name of a completed call when its image takes too
-- long to write out. A definition fills the holes of its body with its
-- argument, and a pattern renames the variables of the solution.
module NamedCalls where
  data Body : Set where
    hole : Body
    node : Body → Body → Body

  data Image : Set where
    var  : ℕ → Image
    node : Image → Image → Image

  data Term : Set where
    var  : ℕ → Term
    node : Term → Term → Term
    call : Body → Term → Term

  fill : Body → Image → Image
  fill hole x = x
  fill (node a b) x = node (fill a x) (fill b x)

  value : Term → Image
  value (var i) = var i
  value (node a b) = node (value a) (value b)
  value (call body a) = fill body (value a)

  rename-image : (ℕ → ℕ) → Image → Image
  rename-image ρ (var i) = var (ρ i)
  rename-image ρ (node a b) = node (rename-image ρ a) (rename-image ρ b)

  rename : (ℕ → ℕ) → Term → Term
  rename ρ (var i) = var (ρ i)
  rename ρ (node a b) = node (rename ρ a) (rename ρ b)
  rename ρ (call body a) = call body (rename ρ a)

  fill-rename : ∀ ρ body x →
    fill body (rename-image ρ x) ≡ rename-image ρ (fill body x)
  fill-rename ρ hole x = refl
  fill-rename ρ (node a b) x
    rewrite fill-rename ρ a x | fill-rename ρ b x = refl

  value-rename : ∀ ρ t → value (rename ρ t) ≡ rename-image ρ (value t)
  value-rename ρ (var i) = refl
  value-rename ρ (node a b) rewrite value-rename ρ a | value-rename ρ b = refl
  value-rename ρ (call body a) rewrite value-rename ρ a =
    fill-rename ρ body (value a)

  -- The written image if the bounded attempt finished, otherwise the name.
  solution : Maybe Term → Term → Term
  solution (just written) name = written
  solution nothing name = name

  -- Either way the solution reads as the renamed image of the call.
  same-image : ∀ ρ t attempt →
    (∀ {written} → attempt ≡ just written →
      value written ≡ rename-image ρ (value t)) →
    value (solution attempt (rename ρ t)) ≡ rename-image ρ (value t)
  same-image ρ t (just written) correct = correct refl
  same-image ρ t nothing correct = value-rename ρ t

-- The index n occurs in the partial application (map n f), but applying
-- it to x reveals that its image depends only on f and x.
module MapImage where
  cong : ∀ {x y : ℕ} (f : ℕ → ℕ) → x ≡ y → f x ≡ f y
  cong f refl = refl

  block : ℕ → ℕ → ℕ
  block zero n = n
  block (suc x) n = block x n

  act : ℕ → (ℕ → ℕ) → ℕ
  act zero f = f zero
  act (suc n) f = act n f

  lift : (ℕ → ℕ) → ℕ → ℕ
  lift f zero = zero
  lift f (suc x) = f x

  map : ℕ → (ℕ → ℕ) → ℕ → ℕ
  map n f x = block (f x) (f x)

  infer : (n t : ℕ) (f : ℕ → ℕ) →
    block (act t (lift (map n f))) (block n (f n)) ≡
    block (act t (lift (map n f))) (block n (f n))
  infer n t f = cong (λ z → block (act t (lift _)) z) refl
