{-# OPTIONS --safe --without-K #-}

module inline_vec where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Nat using (zero; suc; _+_; _<_) renaming (Nat to ℕ)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Sigma using (Σ; _,_)

-- Model both the inline vector and the immutable array using their sequences
-- of captured elements. The wide representation begins at three elements.

data Vector (A : Set) : Set where
  empty : Vector A
  one : A → Vector A
  two : A → A → Vector A
  wide : A → A → A → List A → Vector A

pack : ∀ {A : Set} → List A → Vector A
pack [] = empty
pack (x ∷ []) = one x
pack (x ∷ y ∷ []) = two x y
pack (x ∷ y ∷ z ∷ xs) = wide x y z xs

elements : ∀ {A : Set} → Vector A → List A
elements empty = []
elements (one x) = x ∷ []
elements (two x y) = x ∷ y ∷ []
elements (wide x y z xs) = x ∷ y ∷ z ∷ xs

pack-order : ∀ {A : Set} (xs : List A) → elements (pack xs) ≡ xs
pack-order [] = refl
pack-order (x ∷ []) = refl
pack-order (x ∷ y ∷ []) = refl
pack-order (x ∷ y ∷ z ∷ xs) = refl

length : ∀ {A : Set} → List A → ℕ
length [] = zero
length (_ ∷ xs) = suc (length xs)

size : ∀ {A : Set} → Vector A → ℕ
size empty = zero
size (one x) = 1
size (two x y) = 2
size (wide x y z xs) = suc (suc (suc (length xs)))

size-pack : ∀ {A : Set} (xs : List A) → size (pack xs) ≡ length xs
size-pack [] = refl
size-pack (x ∷ []) = refl
size-pack (x ∷ y ∷ []) = refl
size-pack (x ∷ y ∷ z ∷ xs) = refl

at : ∀ {A : Set} → List A → ℕ → Maybe A
at [] index = nothing
at (x ∷ xs) zero = just x
at (x ∷ xs) (suc i) = at xs i

get : ∀ {A : Set} → Vector A → ℕ → Maybe A
get empty index = nothing
get (one x) zero = just x
get (one x) (suc i) = nothing
get (two x y) zero = just x
get (two x y) (suc zero) = just y
get (two x y) (suc (suc i)) = nothing
get (wide x y z xs) index = at (x ∷ y ∷ z ∷ xs) index

get-pack : ∀ {A : Set} (xs : List A) index → get (pack xs) index ≡ at xs index
get-pack [] index = refl
get-pack (x ∷ []) zero = refl
get-pack (x ∷ []) (suc i) = refl
get-pack (x ∷ y ∷ []) zero = refl
get-pack (x ∷ y ∷ []) (suc zero) = refl
get-pack (x ∷ y ∷ []) (suc (suc i)) = refl
get-pack (x ∷ y ∷ z ∷ xs) index = refl

past-end-is-absent : ∀ {A : Set} (xs : List A) extra →
  at xs (length xs + extra) ≡ nothing
past-end-is-absent [] extra = refl
past-end-is-absent (x ∷ xs) extra = past-end-is-absent xs extra

packed-past-end-is-absent : ∀ {A : Set} (xs : List A) extra →
  get (pack xs) (size (pack xs) + extra) ≡ nothing
packed-past-end-is-absent xs extra
  rewrite size-pack xs | get-pack xs (length xs + extra) =
  past-end-is-absent xs extra

data Index : Set where
  negative nonnegative : ℕ → Index

lookup : ∀ {A : Set} → Vector A → Index → Maybe A
lookup vector (negative i) = nothing
lookup vector (nonnegative i) = get vector i

negative-is-absent : ∀ {A : Set} (vector : Vector A) i →
  lookup vector (negative i) ≡ nothing
negative-is-absent vector i = refl

------------------------------------------------------------------------
-- The unboxed representation

-- Inline_vec.t is the record #{ first; second; many } of three nullable
-- fields. [Null] is [nothing]; an immutable array is its list of elements.
record Repr (A : Set) : Set where
  constructor ⟨_,_,_⟩
  field
    first second : Maybe A
    many : Maybe (List A)

-- The constructors of inline_vec.ml.
empty-repr : ∀ {A : Set} → Repr A
empty-repr = ⟨ nothing , nothing , nothing ⟩

singleton : ∀ {A : Set} → A → Repr A
singleton x = ⟨ just x , nothing , nothing ⟩

pair : ∀ {A : Set} → A → A → Repr A
pair x y = ⟨ just x , just y , nothing ⟩

-- of_array dispatches on the length and copies three or more elements.
of-array : ∀ {A : Set} → List A → Repr A
of-array [] = empty-repr
of-array (x ∷ []) = singleton x
of-array (x ∷ y ∷ []) = pair x y
of-array (x ∷ y ∷ z ∷ xs) = ⟨ nothing , nothing , just (x ∷ y ∷ z ∷ xs) ⟩

-- [length] reads [many] first, then [second], then [first].
repr-length : ∀ {A : Set} → Repr A → ℕ
repr-length ⟨ first , second , just xs ⟩ = length xs
repr-length ⟨ first , just y , nothing ⟩ = 2
repr-length ⟨ just x , nothing , nothing ⟩ = 1
repr-length ⟨ nothing , nothing , nothing ⟩ = zero

if_then_else_ : ∀ {A : Set} → Bool → A → A → A
if true then x else y = x
if false then x else y = y

-- [get] refuses a negative index, compares a wide index with the array
-- length before Iarray.unsafe_get, and otherwise selects a field.
repr-get : ∀ {A : Set} → Repr A → Index → Maybe A
repr-get vector (negative i) = nothing
repr-get ⟨ first , second , just xs ⟩ (nonnegative i) =
  if i < length xs then at xs i else nothing
repr-get ⟨ first , second , nothing ⟩ (nonnegative zero) = first
repr-get ⟨ first , second , nothing ⟩ (nonnegative (suc zero)) = second
repr-get ⟨ first , second , nothing ⟩ (nonnegative (suc (suc i))) = nothing

-- The bound check is exactly what Iarray.unsafe_get needs: below the
-- length an element is present, so the unchecked read stays in bounds.
in-bounds : ∀ {A : Set} (xs : List A) i → (i < length xs) ≡ true →
  Σ A (λ x → at xs i ≡ just x)
in-bounds (x ∷ xs) zero p = x , refl
in-bounds (x ∷ xs) (suc i) p = in-bounds xs i p

-- And the check loses nothing: the guarded read is the plain lookup.
checked-at : ∀ {A : Set} (xs : List A) i →
  (if i < length xs then at xs i else nothing) ≡ at xs i
checked-at [] i = refl
checked-at (x ∷ xs) zero = refl
checked-at (x ∷ xs) (suc i) = checked-at xs i

-- Every vector the interface can build satisfies one invariant: a wide
-- vector holds three or more elements and nothing inline, and an inline
-- vector fills its fields from the first.
data Valid {A : Set} : Repr A → Set where
  valid-empty : Valid ⟨ nothing , nothing , nothing ⟩
  valid-one : ∀ x → Valid ⟨ just x , nothing , nothing ⟩
  valid-two : ∀ x y → Valid ⟨ just x , just y , nothing ⟩
  valid-wide : ∀ x y z xs → Valid ⟨ nothing , nothing , just (x ∷ y ∷ z ∷ xs) ⟩

of-array-valid : ∀ {A : Set} (xs : List A) → Valid (of-array xs)
of-array-valid [] = valid-empty
of-array-valid (x ∷ []) = valid-one x
of-array-valid (x ∷ y ∷ []) = valid-two x y
of-array-valid (x ∷ y ∷ z ∷ xs) = valid-wide x y z xs

-- The elements a representation stands for.
repr-elements : ∀ {A : Set} → Repr A → List A
repr-elements ⟨ first , second , just xs ⟩ = xs
repr-elements ⟨ just x , just y , nothing ⟩ = x ∷ y ∷ []
repr-elements ⟨ just x , nothing , nothing ⟩ = x ∷ []
repr-elements ⟨ nothing , second , nothing ⟩ = []

-- of_array keeps the elements in order.
of-array-elements : ∀ {A : Set} (xs : List A) →
  repr-elements (of-array xs) ≡ xs
of-array-elements [] = refl
of-array-elements (x ∷ []) = refl
of-array-elements (x ∷ y ∷ []) = refl
of-array-elements (x ∷ y ∷ z ∷ xs) = refl

-- The representation is canonical: a valid vector is the one of_array
-- builds from its elements, so equal sequences have equal vectors.
canonical : ∀ {A : Set} {vector : Repr A} → Valid vector →
  of-array (repr-elements vector) ≡ vector
canonical valid-empty = refl
canonical (valid-one x) = refl
canonical (valid-two x y) = refl
canonical (valid-wide x y z xs) = refl

-- On a valid vector, length and get agree with the sequence.
valid-length : ∀ {A : Set} {vector : Repr A} → Valid vector →
  repr-length vector ≡ length (repr-elements vector)
valid-length valid-empty = refl
valid-length (valid-one x) = refl
valid-length (valid-two x y) = refl
valid-length (valid-wide x y z xs) = refl

valid-get : ∀ {A : Set} {vector : Repr A} → Valid vector → ∀ i →
  repr-get vector (nonnegative i) ≡ at (repr-elements vector) i
valid-get valid-empty zero = refl
valid-get valid-empty (suc zero) = refl
valid-get valid-empty (suc (suc i)) = refl
valid-get (valid-one x) zero = refl
valid-get (valid-one x) (suc zero) = refl
valid-get (valid-one x) (suc (suc i)) = refl
valid-get (valid-two x y) zero = refl
valid-get (valid-two x y) (suc zero) = refl
valid-get (valid-two x y) (suc (suc i)) = refl
valid-get (valid-wide x y z xs) i = checked-at (x ∷ y ∷ z ∷ xs) i

-- The three constructors build the vectors of their sequences.
empty-elements : ∀ {A : Set} → of-array {A} [] ≡ empty-repr
empty-elements = refl

singleton-elements : ∀ {A : Set} (x : A) → of-array (x ∷ []) ≡ singleton x
singleton-elements x = refl

pair-elements : ∀ {A : Set} (x y : A) → of-array (x ∷ y ∷ []) ≡ pair x y
pair-elements x y = refl

-- The interface contracts for every vector built by of_array: the length
-- is the input length, get is the lookup of the input, and positions past
-- the end or below zero are absent.
of-array-length : ∀ {A : Set} (xs : List A) →
  repr-length (of-array xs) ≡ length xs
of-array-length xs =
  trans (valid-length (of-array-valid xs))
    (cong length (of-array-elements xs))
  where
  trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
  trans refl q = q
  cong : ∀ {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
  cong f refl = refl

of-array-get : ∀ {A : Set} (xs : List A) i →
  repr-get (of-array xs) (nonnegative i) ≡ at xs i
of-array-get xs i
  rewrite valid-get (of-array-valid xs) i | of-array-elements xs = refl

of-array-past-end : ∀ {A : Set} (xs : List A) extra →
  repr-get (of-array xs) (nonnegative (repr-length (of-array xs) + extra))
    ≡ nothing
of-array-past-end xs extra
  rewrite of-array-length xs | of-array-get xs (length xs + extra) =
  past-end-is-absent xs extra

of-array-negative : ∀ {A : Set} (xs : List A) i →
  repr-get (of-array xs) (negative i) ≡ nothing
of-array-negative xs i = refl

-- The invariant is needed: without it, [length] counts a second field that
-- [get] cannot reach at position 0. The abstract type keeps such records
-- out of reach of callers.
gap-length : ∀ {A : Set} (y : A) → repr-length ⟨ nothing , just y , nothing ⟩ ≡ 2
gap-length y = refl

gap-get : ∀ {A : Set} (y : A) →
  repr-get ⟨ nothing , just y , nothing ⟩ (nonnegative zero) ≡ nothing
gap-get y = refl
