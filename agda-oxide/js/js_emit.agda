{-# OPTIONS --safe --without-K #-}

module js_emit where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Nat using (Nat; zero; suc)

------------------------------------------------------------------------
-- Constructor objects

-- The emitter writes a constructor with retained fields v₀ … vₙ as the
-- object { tag: k, f0: v₀, …, fn: vₙ }. A branch reads tag, selects the
-- arm for that constructor, and reads exactly the fields that arm binds,
-- in order. Code below models an object as its tag and its field list,
-- and shows that reading an emitted value back with the constructor's
-- arity gives the constructor and its fields, and that a reader with the
-- wrong arity is refused rather than given a partial value. Reading
-- looks only at the tag and the fields, so sharing one frozen object
-- between all uses of a nullary constructor is not observable.

data Value : Set where
  con : Nat → List Value → Value

data Object : Set where
  object : Nat → List Object → Object

mutual
  encode : Value → Object
  encode (con k vs) = object k (encode-all vs)

  encode-all : List Value → List Object
  encode-all [] = []
  encode-all (v ∷ vs) = encode v ∷ encode-all vs

-- A reader knows each constructor's arity, as a branch knows the fields
-- it binds.
Arity : Set
Arity = Nat → Nat

length : {A : Set} → List A → Nat
length [] = 0
length (_ ∷ xs) = suc (length xs)

data All {A : Set} (P : A → Set) : List A → Set where
  [] : All P []
  _∷_ : ∀ {x xs} → P x → All P xs → All P (x ∷ xs)

data Agrees (arity : Arity) : Value → Set where
  con : ∀ {k vs} → arity k ≡ length vs → All (Agrees arity) vs →
        Agrees arity (con k vs)

-- Read [n] fields, failing when the object has a different number.
mutual
  decode : Arity → Object → Maybe Value
  decode arity (object k os) with decode-fields arity (arity k) os
  ... | just vs = just (con k vs)
  ... | nothing = nothing

  decode-fields : Arity → Nat → List Object → Maybe (List Value)
  decode-fields arity zero [] = just []
  decode-fields arity zero (_ ∷ _) = nothing
  decode-fields arity (suc n) [] = nothing
  decode-fields arity (suc n) (o ∷ os) with decode arity o | decode-fields arity n os
  ... | just v | just vs = just (v ∷ vs)
  ... | _ | _ = nothing

mutual
  round-trip : (arity : Arity) (v : Value) → Agrees arity v →
               decode arity (encode v) ≡ just v
  round-trip arity (con k vs) (con same fields)
    rewrite same | round-trip-all arity vs fields = refl

  round-trip-all : (arity : Arity) (vs : List Value) → All (Agrees arity) vs →
                   decode-fields arity (length vs) (encode-all vs) ≡ just vs
  round-trip-all arity [] [] = refl
  round-trip-all arity (v ∷ vs) (p ∷ ps)
    rewrite round-trip arity v p | round-trip-all arity vs ps = refl

-- A field list longer than the constructor's arity is refused.
too-many : (arity : Arity) (o : Object) (os : List Object) →
           decode-fields arity zero (o ∷ os) ≡ nothing
too-many arity o os = refl

------------------------------------------------------------------------
-- Naturals as numbers and bigints

-- `$nat` holds a natural up to 2⁵³ − 1 as a number and a larger one as a
-- bigint. Code below models the two as constructors and shows that the
-- representation reads back as the natural. Normalising is also injective,
-- so a natural has exactly one representation and `===` on normalised
-- values decides equality. Finally, the fast path of `$natAdd` agrees with
-- normalising the sum: it keeps the sum of two numbers as a number when
-- the sum is at most the limit. The boundaries are checked on examples.

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Nat using (_+_; _<_)

max-safe : Nat
max-safe = 9007199254740991

data Js-nat : Set where
  number bigint : Nat → Js-nat

pick : Bool → Nat → Js-nat
pick true n = number n
pick false n = bigint n

normalise : Nat → Js-nat
normalise n = pick (n < suc max-safe) n

read : Js-nat → Nat
read (number n) = n
read (bigint n) = n

read-pick : (b : Bool) (n : Nat) → read (pick b n) ≡ n
read-pick true n = refl
read-pick false n = refl

read-normalise : (n : Nat) → read (normalise n) ≡ n
read-normalise n = read-pick (n < suc max-safe) n

cong : {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

trans : {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

sym : {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

normalise-injective : (m n : Nat) → normalise m ≡ normalise n → m ≡ n
normalise-injective m n p =
  trans (sym (read-normalise m)) (trans (cong read p) (read-normalise n))

-- `$natAdd` on two numbers: the sum if it is at most the limit, else the
-- bigint path, which normalises.
add-path : Bool → Nat → Js-nat
add-path true s = number s
add-path false s = normalise s

nat-add : Nat → Nat → Js-nat
nat-add a b = add-path (a + b < suc max-safe) (a + b)

add-path-agrees : (b : Bool) (s : Nat) → b ≡ (s < suc max-safe) →
                  add-path b s ≡ normalise s
add-path-agrees true s p = cong (λ c → pick c s) p
add-path-agrees false s p = refl

nat-add-normalised : (a b : Nat) → nat-add a b ≡ normalise (a + b)
nat-add-normalised a b = add-path-agrees (a + b < suc max-safe) (a + b) refl

largest-number : normalise max-safe ≡ number max-safe
largest-number = refl

smallest-bigint : normalise (suc max-safe) ≡ bigint 9007199254740992
smallest-bigint = refl

sum-crosses : nat-add max-safe 1 ≡ bigint 9007199254740992
sum-crosses = refl
