module list_zippers where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Nat using (Nat)

-- The cursor is between elements. Its left list starts with the element
-- immediately before the cursor, so moving either way inspects one cell.
data Cursor (A : Set) : Set where
  cursor : List A → List A → Cursor A

start : {A : Set} → List A → Cursor A
start xs = cursor [] xs

left : {A : Set} → Cursor A → Maybe (Cursor A)
left (cursor [] after) = nothing
left (cursor (x ∷ before) after) = just (cursor before (x ∷ after))

right : {A : Set} → Cursor A → Maybe (Cursor A)
right (cursor before []) = nothing
right (cursor before (x ∷ after)) = just (cursor (x ∷ before) after)

insert : {A : Set} → A → Cursor A → Cursor A
insert x (cursor before after) = cursor (x ∷ before) after

restore : {A : Set} → List A → List A → List A
restore [] after = after
restore (x ∷ before) after = restore before (x ∷ after)

toList : {A : Set} → Cursor A → List A
toList (cursor before after) = restore before after

-- A successful step keeps the full list and can be undone.
right-keeps-list : {A : Set} {p q : Cursor A} → right p ≡ just q → toList p ≡ toList q
right-keeps-list {p = cursor before []} ()
right-keeps-list {p = cursor before (x ∷ after)} refl = refl

left-undoes-right : {A : Set} {p q : Cursor A} → right p ≡ just q → left q ≡ just p
left-undoes-right {p = cursor before []} ()
left-undoes-right {p = cursor before (x ∷ after)} refl = refl

after-insert : List Nat
after-insert = toList (insert 2 (cursor (1 ∷ []) (3 ∷ [])))

insert-in-middle : after-insert ≡ (1 ∷ 2 ∷ 3 ∷ [])
insert-in-middle = refl

second-or-zero : List Nat → Nat
second-or-zero (_ ∷ x ∷ _) = x
second-or-zero _ = 0

inserted-element : Nat
inserted-element = second-or-zero after-insert

read-insertion : inserted-element ≡ 2
read-insertion = refl

at-start : left (start (1 ∷ [])) ≡ nothing
at-start = refl

at-end : right (cursor (1 ∷ []) []) ≡ nothing
at-end = refl
