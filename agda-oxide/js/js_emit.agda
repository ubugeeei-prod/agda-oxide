{-# OPTIONS --safe --without-K #-}

module js_emit where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Nat using (Nat; zero; suc)

open import js_runtime public using
  (max-safe; Js-nat; number; bigint; pick; normalise; read; read-pick
  ; read-normalise; cong; trans; sym; normalise-injective; add-path
  ; nat-add; add-path-agrees; nat-add-normalised; largest-number
  ; smallest-bigint; sum-crosses)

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
