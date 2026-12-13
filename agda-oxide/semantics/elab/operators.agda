{-# OPTIONS --safe --without-K #-}

module operators where

open import Agda.Builtin.Nat using (zero; suc; _+_; _*_) renaming (Nat to ℕ)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)

private
  variable
    A B : Set

-- A non-associative neighbour rules out the competing level-4 parse.
module InfixChoice where
  module High where
    infix 4 _⇔_
    _⇔_ : ℕ → ℕ → ℕ
    x ⇔ y = y

  module Low where
    infix 4 _⇔_
    _⇔_ : ℕ → ℕ → ℕ
    x ⇔ y = x

  infix 4 _≈_
  _≈_ : ℕ → ℕ → ℕ
  x ≈ y = y

  open High using (_⇔_)
  open Low using () renaming (_⇔_ to infix 3 _⇔_)

  selected : (0 ≈ 1 ⇔ (2 ≈ 3)) ≡ 1
  selected = refl

-- Set₁₂ spells a universe level in subscript digits. Reading the digits left
-- to right is a left fold: each digit multiplies what was read by ten.

foldl : (B → A → B) → B → List A → B
foldl f z [] = z
foldl f z (x ∷ xs) = foldl f (f z x) xs

infixl 5 _∷ʳ_

_∷ʳ_ : List A → A → List A
[] ∷ʳ x = x ∷ []
(y ∷ ys) ∷ʳ x = y ∷ (ys ∷ʳ x)

step : ℕ → ℕ → ℕ
step n d = 10 * n + d

value : List ℕ → ℕ
value = foldl step 0

-- Reading one more digit on the right is one more step.
foldl-∷ʳ : ∀ (f : B → A → B) z xs x → foldl f z (xs ∷ʳ x) ≡ f (foldl f z xs) x
foldl-∷ʳ f z [] x = refl
foldl-∷ʳ f z (y ∷ ys) x = foldl-∷ʳ f (f z y) ys x

value-∷ʳ : ∀ ds d → value (ds ∷ʳ d) ≡ 10 * value ds + d
value-∷ʳ ds d = foldl-∷ʳ step 0 ds d

_ : value (1 ∷ 2 ∷ []) ≡ 12
_ = refl

_ : value (0 ∷ 0 ∷ 7 ∷ []) ≡ 7
_ = refl

-- No digits spell level zero: Set is Set₀.
_ : value [] ≡ 0
_ = refl

-- The qualifier selects the operator and fixity before elaboration. The
-- right- and left-associated expressions below have different normal forms.
module Arithmetic where
  module Left where
    infixl 6 _⋄_
    _⋄_ : ℕ → ℕ → ℕ
    x ⋄ y = x + x + y

  module Right where
    infixr 6 _⋄_
    _⋄_ : ℕ → ℕ → ℕ
    x ⋄ y = x + x + y

module Alias = Arithmetic

qualified-left-section : (Alias.Left._⋄ 2) 1 ≡ 4
qualified-left-section = refl

qualified-right-section : (1 Alias.Right.⋄_) 2 ≡ 4
qualified-right-section = refl

-- The joined closing parts leave operands open without losing the
-- receiver supplied by the module. No property of the operation is needed.
record Ternary : Set where
  field hom[_][_,_] : ℕ → ℕ → ℕ → ℕ

module _ (r : Ternary) where
  open Ternary using (hom[_][_,_])
  module Bound = Ternary r

  qualified-two-holes : ∀ x y z → (Bound.hom[ x ][_,_]) y z ≡ hom[_][_,_] r x y z
  qualified-two-holes x y z = refl

  qualified-one-hole : ∀ x y z → (Bound.hom[ x ][ y ,_]) z ≡ hom[_][_,_] r x y z
  qualified-one-hole x y z = refl

module _ (_⋄_ : ℕ → ℕ → ℕ) where
  qualified-left : (1 Alias.Left.⋄ 2 Alias.Left.⋄ 3) ≡ 11
  qualified-left = refl

  qualified-right : (1 Alias.Right.⋄ 2 Alias.Right.⋄ 3) ≡ 9
  qualified-right = refl

record Ops : Set where
  infixl 1 _∘_
  field _∘_ : ℕ → ℕ → ℕ

module _ (o : Ops) where
  module A = Ops o
  qualified-record-operator : (1 A.∘ 2) ≡ A._∘_ 1 2
  qualified-record-operator = refl

-- The first [more] is the start of a nested operator. Only the second
-- one closes the middle operand of [stepAt].
infixr 2 _stepAt_more_
_stepAt_more_ : ℕ → ℕ → ℕ → ℕ
a stepAt p more q = (a + p) + q

infix 5 _more_ok_
_more_ok_ : ℕ → (ℕ → ℕ → ℕ) → ℕ → ℕ
a more f ok b = f a b

nested-delimiters : (1 stepAt 2 more _+_ ok 3 more 4) ≡ 10
nested-delimiters = refl

module Index where
  infixl 5 _[_]=_
  _[_]=_ : ℕ → ℕ → ℕ → ℕ
  x [ i ]= y = x + i + y

module QualifiedIndex = Index

-- The namespace chosen at the first part supplies the unqualified delimiter.
qualified-index : (1 QualifiedIndex.[ (2 Index.[ 3 ]= 4) ]= 5) ≡ 15
qualified-index = refl

_∙[_]_ : ℕ → ℕ → ℕ → ℕ
x ∙[ i ] y = x + i + y

apply : (ℕ → ℕ → ℕ) → ℕ
apply f = f 3 4

checked-ends : apply _∙[ 2 ]_ ≡ 9
checked-ends = refl

inferred-ends : (_∙[ 2 ]_) 3 4 ≡ 9
inferred-ends = refl

-- A token can join three or more parts and leave every hole between them
-- open. [x ⟪_,_⟫] binds the two inner operands from left to right.
infixl 5 _⟪_,_⟫
_⟪_,_⟫ : ℕ → ℕ → ℕ → ℕ
x ⟪ i , j ⟫ = x * 100 + i * 10 + j

inner-holes : (1 ⟪_,_⟫) 2 3 ≡ 123
inner-holes = refl

apply₂ : (ℕ → ℕ → ℕ) → ℕ
apply₂ f = f 4 5

checked-inner-holes : apply₂ (6 ⟪_,_⟫) ≡ 645
checked-inner-holes = refl

-- The written operand is a whole operand at the operator's level.
applied-inner-holes : (suc 1 ⟪_,_⟫) 0 7 ≡ 207
applied-inner-holes = refl

-- Without a leading hole, the parts leave the holes between them open and
-- the operand after the last part fills the trailing hole.
if_then_else_ : {X : Set} → ℕ → X → X → X
if zero then x else y = y
if suc _ then x else y = x

choose : ℕ → ℕ → ℕ
choose = if_then_else 1

chosen : choose 2 3 ≡ 3
chosen = refl

-- An underscore at an end of such a token leaves that outer hole open too.
infixr 2 _∼⟨_⟩_
_∼⟨_⟩_ : ℕ → ℕ → ℕ → ℕ
x ∼⟨ p ⟩ q = x * 100 + p * 10 + q

trailing-hole : (1 ∼⟨_⟩_) 2 3 ≡ 123
trailing-hole = refl

leading-hole : (_∼⟨_⟩ 3) 1 2 ≡ 123
leading-hole = refl

checked-trailing-hole : apply₂ (5 ∼⟨_⟩_) ≡ 545
checked-trailing-hole = refl
