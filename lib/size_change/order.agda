{-# OPTIONS --safe --without-K #-}

module order where

open import Agda.Builtin.Nat
  using (zero; suc; _+_) renaming (Nat to ℕ)
open import Agda.Builtin.Int using (pos; negsuc) renaming (Int to ℤ)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)

data ⊥ : Set where

infix 3 ¬_

¬_ : Set → Set
¬ A = A → ⊥

cong : ∀ {A B : Set} (f : A → B) {x y} → x ≡ y → f x ≡ f y
cong f refl = refl

cong₂ : ∀ {A B C : Set} (f : A → B → C) {a b x y} → a ≡ b → x ≡ y → f a x ≡ f b y
cong₂ f refl refl = refl

trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

+-suc : ∀ m n → m + suc n ≡ suc (m + n)
+-suc zero n = refl
+-suc (suc m) n = cong suc (+-suc m n)

+-zero : ∀ m → m + 0 ≡ m
+-zero zero = refl
+-zero (suc m) = cong suc (+-zero m)

+-comm : ∀ m n → m + n ≡ n + m
+-comm zero n = sym (+-zero n)
+-comm (suc m) n = trans (cong suc (+-comm m n)) (sym (+-suc n m))

------------------------------------------------------------------------
-- Comparisons, as Agda 2.8.0's Agda.Termination.Order has them

-- An argument of a call is unrelated to a parameter (⁇), or smaller by a
-- number of constructors, `decr u k`, which is an increase when k is
-- negative and which may be usable as evidence of termination (u). Agda's
-- matrix-shaped orders are never built by its comparison, so they are not
-- modelled.
data Order : Set where
  ⁇ : Order
  decr : Bool → ℤ → Order

le lt : Order
le = decr false (pos 0)
lt = decr true (pos 1)

_∨_ : Bool → Bool → Bool
true ∨ b = true
false ∨ b = b

∨-comm : ∀ a b → (a ∨ b) ≡ (b ∨ a)
∨-comm true true = refl
∨-comm true false = refl
∨-comm false true = refl
∨-comm false false = refl

-- Integer addition.
_⊖_ : ℕ → ℕ → ℤ
m ⊖ zero = pos m
zero ⊖ suc n = negsuc n
suc m ⊖ suc n = m ⊖ n

infixl 6 _+ᶻ_

_+ᶻ_ : ℤ → ℤ → ℤ
pos m +ᶻ pos n = pos (m + n)
pos m +ᶻ negsuc n = m ⊖ suc n
negsuc m +ᶻ pos n = n ⊖ suc m
negsuc m +ᶻ negsuc n = negsuc (suc (m + n))

+ᶻ-comm : ∀ a b → a +ᶻ b ≡ b +ᶻ a
+ᶻ-comm (pos m) (pos n) = cong pos (+-comm m n)
+ᶻ-comm (pos m) (negsuc n) = refl
+ᶻ-comm (negsuc m) (pos n) = refl
+ᶻ-comm (negsuc m) (negsuc n) = cong (λ k → negsuc (suc k)) (+-comm m n)

-- Strictly less, as a Boolean.
_<ᴺ_ : ℕ → ℕ → Bool
m <ᴺ zero = false
zero <ᴺ suc n = true
suc m <ᴺ suc n = m <ᴺ n

_<ᶻ_ : ℤ → ℤ → Bool
pos m <ᶻ pos n = m <ᴺ n
pos m <ᶻ negsuc n = false
negsuc m <ᶻ pos n = true
negsuc m <ᶻ negsuc n = n <ᴺ m

-ᶻ_ : ℕ → ℤ
-ᶻ zero = pos zero
-ᶻ suc n = negsuc n

if_then_else_ : {A : Set} → Bool → A → A → A
if true then x else y = x
if false then x else y = y

-- Agda's smart constructor `decr` for a cutoff c, Agda's
-- --termination-depth less one: below -c is unknown, above c + 1 becomes
-- c + 1.
cut : ℕ → Bool → ℤ → Order
cut c u k =
  if k <ᶻ (-ᶻ c) then ⁇ else (if pos c <ᶻ k then decr u (pos (suc c)) else decr u k)

-- `.*.`: following one call and then another.
compose : ℕ → Order → Order → Order
compose c ⁇ o = ⁇
compose c (decr u k) ⁇ = ⁇
compose c (decr u k) (decr v l) = cut c (u ∨ v) (k +ᶻ l)

------------------------------------------------------------------------
-- The laws composition keeps

compose-comm : ∀ c a b → compose c a b ≡ compose c b a
compose-comm c ⁇ ⁇ = refl
compose-comm c ⁇ (decr v l) = refl
compose-comm c (decr u k) ⁇ = refl
compose-comm c (decr u k) (decr v l) =
  cong₂ (cut c) (∨-comm u v) (+ᶻ-comm k l)

compose-zeroˡ : ∀ c o → compose c ⁇ o ≡ ⁇
compose-zeroˡ c o = refl

compose-zeroʳ : ∀ c o → compose c o ⁇ ≡ ⁇
compose-zeroʳ c ⁇ = refl
compose-zeroʳ c (decr u k) = refl

-- `le` is the identity on the orders within the cutoff.
cut-within : ∀ c u k → k <ᶻ (-ᶻ c) ≡ false → pos c <ᶻ k ≡ false →
  cut c u k ≡ decr u k
cut-within c u k below above rewrite below | above = refl

+ᶻ-zero : ∀ k → pos 0 +ᶻ k ≡ k
+ᶻ-zero (pos n) = refl
+ᶻ-zero (negsuc n) = refl

le-identity : ∀ c u k → k <ᶻ (-ᶻ c) ≡ false → pos c <ᶻ k ≡ false →
  compose c le (decr u k) ≡ decr u k
le-identity c u k below above
  rewrite +ᶻ-zero k | below | above = refl

-- With a cutoff, composition is not associative: an increase by one, then
-- decreases by two and two. Agda therefore composes in a fixed order,
-- the original call first, which the closure follows.
not-associative :
  ¬ (compose 0 (compose 0 (decr false (negsuc 0)) (decr true (pos 2)))
       (decr true (pos 2))
     ≡ compose 0 (decr false (negsuc 0))
         (compose 0 (decr true (pos 2)) (decr true (pos 2))))
not-associative ()

-- The decrease that Agda's own example needs: `suc y` for the parameter y,
-- then `x` for the pattern `suc (suc x)`, is a usable decrease.
increase-then-decrease :
  compose 0 (decr false (negsuc 0)) (decr true (pos 2)) ≡ lt
increase-then-decrease = refl

------------------------------------------------------------------------
-- The better of two comparisons, `maxO`

_≥ᶻ_ : ℤ → ℤ → Bool
k ≥ᶻ l = if k <ᶻ l then false else true

-- A usable decrease wins over an unusable one; otherwise the deeper one
-- wins, and a tie keeps the first.
best : Order → Order → Order
best ⁇ o = o
best (decr u k) ⁇ = decr u k
best (decr false k) (decr true l) =
  if pos 0 <ᶻ l then decr true l
  else (if k <ᶻ l then decr true l else decr false k)
best (decr true k) (decr false l) =
  if pos 0 <ᶻ k then decr true k
  else (if k <ᶻ l then decr false l else decr true k)
best (decr u k) (decr v l) = if k <ᶻ l then decr v l else decr u k

best-identityˡ : ∀ o → best ⁇ o ≡ o
best-identityˡ o = refl

best-identityʳ : ∀ o → best o ⁇ ≡ o
best-identityʳ ⁇ = refl
best-identityʳ (decr u k) = refl

-- `best` is not commutative: on a tie it keeps the first, so the closure
-- folds the middle parameters in Agda's order.
best-not-commutative :
  ¬ (best (decr false (pos 0)) (decr true (pos 0))
     ≡ best (decr true (pos 0)) (decr false (pos 0)))
best-not-commutative ()

-- Agda's `notWorse`, which decides whether a call is idempotent.
not-worse : Order → Order → Bool
not-worse o ⁇ = true
not-worse ⁇ (decr v l) = l <ᶻ pos 0
not-worse (decr u k) (decr v l) =
  if l <ᶻ pos 0 then true else (if k <ᶻ l then false else (u ∨ (if v then false else true)))

<ᴺ-irrefl : ∀ n → (n <ᴺ n) ≡ false
<ᴺ-irrefl zero = refl
<ᴺ-irrefl (suc n) = <ᴺ-irrefl n

<ᶻ-irrefl : ∀ k → (k <ᶻ k) ≡ false
<ᶻ-irrefl (pos n) = <ᴺ-irrefl n
<ᶻ-irrefl (negsuc n) = <ᴺ-irrefl n

either-not : ∀ u → (u ∨ (if u then false else true)) ≡ true
either-not true = refl
either-not false = refl

-- Every order is not worse than itself, so a matrix that composes to itself
-- is idempotent.
not-worse-refl : ∀ o → not-worse o o ≡ true
not-worse-refl ⁇ = refl
not-worse-refl (decr u k) with k <ᶻ pos 0
... | true = refl
... | false rewrite <ᶻ-irrefl k = either-not u

-- A strict usable decrease, Agda's `decreasing`.
decreasing : Order → Bool
decreasing ⁇ = false
decreasing (decr false k) = false
decreasing (decr true k) = pos 0 <ᶻ k

------------------------------------------------------------------------
-- Cell codes

-- A cell stores an order in sixteen bits: 0 for ⁇, and otherwise twice the
-- biased depth `k + 16384` plus the usable bit, so a depth in ±16383 has a
-- nonzero code. The model works on the biased depth b, a natural number.
bit : Bool → ℕ
bit true = 1
bit false = 0

encode : Bool → ℕ → ℕ
encode u b = bit u + (b + b)

half : ℕ → ℕ
half zero = zero
half (suc zero) = zero
half (suc (suc n)) = suc (half n)

odd : ℕ → Bool
odd zero = false
odd (suc zero) = true
odd (suc (suc n)) = odd n

half-double : ∀ b → half (b + b) ≡ b
half-double zero = refl
half-double (suc b) rewrite +-suc b b = cong suc (half-double b)

odd-double : ∀ b → odd (b + b) ≡ false
odd-double zero = refl
odd-double (suc b) rewrite +-suc b b = odd-double b

-- `code lsr 1` reads back the biased depth …
half-suc-double : ∀ b → half (suc (b + b)) ≡ b
half-suc-double zero = refl
half-suc-double (suc b) rewrite +-suc b b = cong suc (half-suc-double b)

odd-suc-double : ∀ b → odd (suc (b + b)) ≡ true
odd-suc-double zero = refl
odd-suc-double (suc b) rewrite +-suc b b = odd-suc-double b

depth-code : ∀ u b → half (encode u b) ≡ b
depth-code false b = half-double b
depth-code true b = half-suc-double b

-- … and `code land 1` the usable bit.
usable-code : ∀ u b → odd (encode u b) ≡ u
usable-code false b = odd-double b
usable-code true b = odd-suc-double b

-- A biased depth of at least one never codes as unknown.
code-known : ∀ u b → ¬ (encode u (suc b) ≡ 0)
code-known false b ()
code-known true b ()
