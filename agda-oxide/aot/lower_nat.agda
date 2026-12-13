{-# OPTIONS --safe --without-K #-}

module lower_nat where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _-_; _*_)

data Operation : Set where
  plus minus times : Operation

apply : Operation → Nat → Nat → Nat
apply plus x y = x + y
apply minus x y = x - y
apply times x y = x * y

data Expression : Set where
  literal : Nat → Expression
  step : Expression → Expression
  combine : Operation → Expression → Expression → Expression

evaluate : Expression → Nat
evaluate (literal n) = n
evaluate (step e) = suc (evaluate e)
evaluate (combine op x y) = apply op (evaluate x) (evaluate y)

data _≤_ : Nat → Nat → Set where
  bottom : {bound : Nat} → zero ≤ bound
  both : {x y : Nat} → x ≤ y → suc x ≤ suc y

within : (bound value : Nat) → Maybe (value ≤ bound)
within bound zero = just bottom
within zero (suc n) = nothing
within (suc bound) (suc n) with within bound n
... | nothing = nothing
... | just proof = just (both proof)

-- Every emitted value must fit, even when a later operation would discard it.
data Accepted (bound : Nat) : Expression → Set where
  constant : {n : Nat} → n ≤ bound → Accepted bound (literal n)
  successor : {e : Expression} → Accepted bound e →
    evaluate (step e) ≤ bound → Accepted bound (step e)
  binary : {op : Operation} {x y : Expression} →
    Accepted bound x → Accepted bound y →
    evaluate (combine op x y) ≤ bound → Accepted bound (combine op x y)

lower : (bound : Nat) (e : Expression) → Maybe (Accepted bound e)
lower bound (literal n) with within bound n
... | nothing = nothing
... | just proof = just (constant proof)
lower bound (step e) with lower bound e | within bound (evaluate (step e))
... | just body | just proof = just (successor body proof)
... | _ | _ = nothing
lower bound (combine op x y)
  with lower bound x | lower bound y | within bound (evaluate (combine op x y))
... | just left | just right | just proof = just (binary left right proof)
... | _ | _ | _ = nothing

data Word (bound : Nat) : Set where
  encode : (n : Nat) → n ≤ bound → Word bound

decode : {bound : Nat} → Word bound → Nat
decode (encode n proof) = n

emitted : {bound : Nat} {e : Expression} → Accepted bound e → Word bound
emitted (constant proof) = encode _ proof
emitted (successor body proof) = encode _ proof
emitted (binary left right proof) = encode _ proof

emitted-preserves : {bound : Nat} {e : Expression} →
  (accepted : Accepted bound e) → decode (emitted accepted) ≡ evaluate e
emitted-preserves (constant proof) = refl
emitted-preserves (successor body proof) = refl
emitted-preserves (binary left right proof) = refl

overflowing-child :
  lower 4 (combine times (combine plus (literal 4) (literal 1)) (literal 0))
  ≡ nothing
overflowing-child = refl

-- The header, entry function, entry block, and return take 12 words.
-- A call of arity k adds 12 + 2k words, charged to its k application
-- visits. Other visits use at most seven words for successor/predecessor.
_ : 12 + 14 * 256 + 4596 ≡ 8192
_ = refl

sum : Nat
sum = 20 + 21

successor-of-sum : Nat
successor-of-sum = suc sum

polynomial : Nat
polynomial = (8 + 9) * 3 - 9

truncated : Nat
truncated = 4 - 9

from-zero : Nat
from-zero = suc (suc zero)

zero-product : Nat
zero-product = 42 * zero

_ : successor-of-sum ≡ 42
_ = refl

_ : polynomial ≡ 42
_ = refl

_ : truncated ≡ 0
_ = refl

_ : from-zero ≡ 2
_ = refl

_ : zero-product ≡ 0
_ = refl

-- Inputs are ordered at the call site, while variables address the
-- function's environment from the most recently bound operand.
scale-offset : Nat → Nat → Nat → Nat
scale-offset a b c = a * b - c

square : Nat → Nat
square n = n * n

affine : Nat
affine = scale-offset (square 4) 3 6

_ : affine ≡ 42
_ = refl

triangle : Nat → Nat → Nat
triangle zero acc = acc
triangle (suc n) acc = triangle n (acc + suc n)

accumulated : Nat
accumulated = triangle 8 (square 3)

_ : accumulated ≡ 45
_ = refl

distance : Nat → Nat → Nat
distance zero n = n
distance (suc m) zero = suc m
distance (suc m) (suc n) = distance m n

-- Paired successor splits expose the two predecessor slots in order.
distance-diagonal : (n : Nat) → distance n n ≡ 0
distance-diagonal zero = refl
distance-diagonal (suc n) = distance-diagonal n

both-orders : Nat
both-orders = distance 3 7 + distance 6 1

_ : both-orders ≡ 9
_ = refl

-- Specialization makes distinct choices at two calls to the same body.
saturated : Nat
saturated = scale-offset 2 3 9 + scale-offset 8 6 6

_ : saturated ≡ 42
_ = refl

-- Moving the accumulator to the front preserves the result. Only the
-- second argument decreases when a positive summand is added.
sum-into : Nat → Nat → Nat
sum-into acc zero = acc
sum-into acc (suc n) = sum-into (acc + suc n) n

sum-into-triangle : (n acc : Nat) → sum-into acc n ≡ triangle n acc
sum-into-triangle zero acc = refl
sum-into-triangle (suc n) acc = sum-into-triangle n (acc + suc n)

leading-accumulator : Nat
leading-accumulator = sum-into 9 8

_ : leading-accumulator ≡ 45
_ = refl

-- Two accumulators can grow while the third argument decreases.
fib : Nat → Nat → Nat → Nat
fib a b zero = a
fib a b (suc n) = fib b (a + b) n

tenth : Nat
tenth = fib 0 1 10

_ : tenth ≡ 55
_ = refl
