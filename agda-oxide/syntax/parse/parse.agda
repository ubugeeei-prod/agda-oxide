{-# OPTIONS --safe --without-K #-}

module parse where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)

private
  variable
    A : Set

infixr 5 _++_

_++_ : List A → List A → List A
[] ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

concat : List (List A) → List A
concat [] = []
concat (xs ∷ xss) = xs ++ concat xss

-- The lines of a block, each marked true when it starts an item (it sits on
-- the block column) and false when it continues the item before it.
Lines : Set
Lines = List Bool

-- Put a line in front of the items that follow it: it joins the next item
-- when that item's first line is a continuation.
join : Bool → List Lines → List Lines
join l [] = (l ∷ []) ∷ []
join l ([] ∷ items) = (l ∷ []) ∷ items
join l ((false ∷ item) ∷ items) = (l ∷ false ∷ item) ∷ items
join l ((true ∷ item) ∷ items) = (l ∷ []) ∷ (true ∷ item) ∷ items

items : Lines → List Lines
items [] = []
items (l ∷ ls) = join l (items ls)

-- Joining a line keeps every line.
concat-join : ∀ l is → concat (join l is) ≡ l ∷ concat is
concat-join l [] = refl
concat-join l ([] ∷ is) = refl
concat-join l ((false ∷ i) ∷ is) = refl
concat-join l ((true ∷ i) ∷ is) = refl

-- Splitting a block into items loses no line and reorders none.
items-lossless : ∀ ls → concat (items ls) ≡ ls
items-lossless [] = refl
items-lossless (l ∷ ls) rewrite concat-join l (items ls) | items-lossless ls = refl

-- Consecutive rewrite keywords rewrite in order, like one list.
items-lossless′ : ∀ ls → concat (items ls) ≡ ls
items-lossless′ [] = refl
items-lossless′ (l ∷ ls)
  rewrite concat-join l (items ls)
  rewrite items-lossless′ ls
  = refl

-- Two declarations on the block column are two items; a deeper line belongs
-- to the declaration before it.
_ : items (true ∷ false ∷ true ∷ []) ≡ (true ∷ false ∷ []) ∷ (true ∷ []) ∷ []
_ = refl

_ : items (true ∷ true ∷ []) ≡ (true ∷ []) ∷ (true ∷ []) ∷ []
_ = refl

-- The native parser decides items from token columns while it parses; this
-- model takes the classification of each line as given.

module Constant (b : Bool) where
  value : Bool
  value = b

-- A let opening in a module telescope opens the module for the rest of the
-- telescope and for the body.
module Opening (b : Bool) (let open Constant b using (value)) (same : value ≡ b) where
  again : value ≡ b
  again = same

------------------------------------------------------------------------
-- Items are the unique layout split

-- `items-lossless` says that splitting loses no line. The lemmas below
-- complete the specification: in the split, every item has one first line
-- followed only by continuation lines, and every item after the first
-- starts on the block column. Conversely, any lossless split with that
-- shape is `items`, so the shape determines the split. The model still
-- takes the classification of each line as given, as above; it does not
-- cover how the native parser reads columns or tokens.

data AllContinue : Lines → Set where
  none : AllContinue []
  more : ∀ {ls} → AllContinue ls → AllContinue (false ∷ ls)

data Item : Lines → Set where
  item : ∀ l {rest} → AllContinue rest → Item (l ∷ rest)

-- Items after the first start on the block column.
data Later : List Lines → Set where
  [] : Later []
  _∷_ : ∀ {rest is} → AllContinue rest → Later is → Later ((true ∷ rest) ∷ is)

data Shaped : List Lines → Set where
  [] : Shaped []
  _∷_ : ∀ {i is} → Item i → Later is → Shaped (i ∷ is)

join-shaped : ∀ l {is} → Shaped is → Shaped (join l is)
join-shaped l [] = item l none ∷ []
join-shaped l (item false rest ∷ later) = item l (more rest) ∷ later
join-shaped l (item true rest ∷ later) = item l none ∷ (rest ∷ later)

items-shaped : ∀ ls → Shaped (items ls)
items-shaped [] = []
items-shaped (l ∷ ls) = join-shaped l (items-shaped ls)

later-shaped : ∀ {is} → Later is → Shaped is
later-shaped [] = []
later-shaped (rest ∷ later) = item true rest ∷ later

∷-injective : ∀ {x y : Bool} {xs ys} → x ∷ xs ≡ y ∷ ys → xs ≡ ys
∷-injective refl = refl

head-equal : ∀ {x y : Bool} {xs ys} → x ∷ xs ≡ y ∷ ys → x ≡ y
head-equal refl = refl

cong-join : ∀ l {xs ys} → xs ≡ ys → join l xs ≡ join l ys
cong-join l refl = refl

-- Any lossless split into shaped items is the one `items` computes.
items-unique : ∀ ls {is} → Shaped is → concat is ≡ ls → is ≡ items ls
items-unique [] [] same = refl
items-unique [] (item l rest ∷ later) ()
items-unique (l ∷ ls) [] ()
items-unique (l ∷ ls) (item l′ none ∷ later) same
  with head-equal same | items-unique ls (later-shaped later) (∷-injective same)
items-unique (l ∷ ls) (item l none ∷ []) same | refl | equal = cong-join l equal
items-unique (l ∷ ls) (item l none ∷ (rest ∷ later)) same | refl | equal = cong-join l equal
items-unique (l ∷ ls) (item l′ (more rest) ∷ later) same
  with head-equal same | items-unique ls (item false rest ∷ later) (∷-injective same)
... | refl | equal = cong-join l equal

-- A module argument named as remains in scope through a local open.
module Contextual (T : Set) where
  module Pick (A : Set) (x : A) where
    chosen : A
    chosen = x

  select : T → T
  select as = let open Pick _ as using (chosen) in chosen

  unchanged : ∀ x → select x ≡ x
  unchanged x = refl
