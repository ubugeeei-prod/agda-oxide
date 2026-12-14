{-# OPTIONS --safe --without-K #-}

module int_option where

open import Agda.Builtin.Nat using (Nat; zero; suc; _==_; _<_)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Maybe using (Maybe; nothing; just)
open import Agda.Builtin.Equality using (_≡_; refl)

-- Model nonnegative identities below a reserved maximum. An integer is its
-- offset from min_int, so the reserved max_int is the offset n and every
-- integer is at most n.
data Index : Nat → Set where
  first : ∀ {n} → Index (suc n)
  next : ∀ {n} → Index n → Index (suc n)

ordinal : ∀ {n} → Index n → Nat
ordinal first = 0
ordinal (next value) = suc (ordinal value)

encode : ∀ {n} → Maybe (Index n) → Nat
encode {n} nothing = n
encode (just value) = ordinal value

advance : ∀ {n} → Maybe (Index n) → Maybe (Index (suc n))
advance nothing = nothing
advance (just value) = just (next value)

decode : (n : Nat) → Nat → Maybe (Index n)
decode zero value = nothing
decode (suc n) zero = just first
decode (suc n) (suc value) = advance (decode n value)

decode-empty : (n : Nat) → decode n n ≡ nothing
decode-empty zero = refl
decode-empty (suc n) rewrite decode-empty n = refl

decode-present : ∀ {n} (value : Index n) → decode n (ordinal value) ≡ just value
decode-present first = refl
decode-present (next value) rewrite decode-present value = refl

round-trip : ∀ {n} (entry : Maybe (Index n)) → decode n (encode entry) ≡ entry
round-trip {n} nothing = decode-empty n
round-trip (just value) = decode-present value

------------------------------------------------------------------------
-- The operations of int_option.ml

-- A present value is never the reserved maximum, so [some] of a value that
-- [get] returned is never [none].
ordinal-below : ∀ {n} (value : Index n) → (ordinal value < n) ≡ true
ordinal-below first = refl
ordinal-below (next value) = ordinal-below value

-- [is_none] and [matches] are Int.equal.
is-none : (n : Nat) → Nat → Bool
is-none n raw = raw == n

matches : Nat → Nat → Bool
matches optional value = optional == value

if_then_else_ : ∀ {A : Set} → Bool → A → A → A
if true then x else y = x
if false then x else y = y

-- [get] returns the integer, or raises Invalid_argument, here [nothing].
get : (n : Nat) → Nat → Maybe Nat
get n raw = if is-none n raw then nothing else just raw

==-refl : ∀ n → (n == n) ≡ true
==-refl zero = refl
==-refl (suc n) = ==-refl n

below-differs : ∀ m n → (m < n) ≡ true → (m == n) ≡ false
below-differs zero (suc n) p = refl
below-differs (suc m) (suc n) p = below-differs m n p

==-sound : ∀ m n → (m == n) ≡ true → m ≡ n
==-sound zero zero p = refl
==-sound (suc m) (suc n) p rewrite ==-sound m n p = refl

-- [is_none] holds exactly for the reserved maximum.
is-none-absent : ∀ n → is-none n (encode {n} nothing) ≡ true
is-none-absent n = ==-refl n

is-none-present : ∀ {n} (value : Index n) →
  is-none n (encode (just value)) ≡ false
is-none-present {n} value = below-differs (ordinal value) n (ordinal-below value)

-- [get] returns a present integer unchanged and refuses the absent one.
get-present : ∀ {n} (value : Index n) →
  get n (encode (just value)) ≡ just (ordinal value)
get-present value rewrite is-none-present value = refl

get-absent : ∀ n → get n (encode {n} nothing) ≡ nothing
get-absent n rewrite is-none-absent n = refl

-- [matches] recognises exactly the stored value: it never matches the
-- sentinel, and a match identifies the entry.
matches-self : ∀ {n} (value : Index n) →
  matches (encode (just value)) (ordinal value) ≡ true
matches-self value = ==-refl (ordinal value)

matches-absent : ∀ {n} (value : Index n) →
  matches (encode {n} nothing) (ordinal value) ≡ false
matches-absent {n} value =
  sym-false (below-differs (ordinal value) n (ordinal-below value))
  where
  ==-sym : ∀ m k → (m == k) ≡ (k == m)
  ==-sym zero zero = refl
  ==-sym zero (suc k) = refl
  ==-sym (suc m) zero = refl
  ==-sym (suc m) (suc k) = ==-sym m k
  sym-false : (ordinal value == n) ≡ false → (n == ordinal value) ≡ false
  sym-false p rewrite ==-sym n (ordinal value) = p

sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

cong : ∀ {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

matches-exact : ∀ {n} (entry : Maybe (Index n)) (value : Index n) →
  matches (encode entry) (ordinal value) ≡ true → entry ≡ just value
matches-exact {n} entry value p =
  trans (sym (round-trip entry))
    (trans (cong (decode n) (==-sound (encode entry) (ordinal value) p))
      (decode-present value))

-- [of_int] loses no integer: every integer up to the maximum is the
-- encoding of its decoding, and the maximum alone decodes as absent.
encode-advance : ∀ {n} (entry : Maybe (Index n)) →
  encode (advance entry) ≡ suc (encode entry)
encode-advance nothing = refl
encode-advance (just value) = refl

encode-decode : ∀ n raw → (raw < suc n) ≡ true → encode (decode n raw) ≡ raw
encode-decode zero zero p = refl
encode-decode zero (suc raw) ()
encode-decode (suc n) zero p = refl
encode-decode (suc n) (suc raw) p
  rewrite encode-advance (decode n raw) | encode-decode n raw p = refl
