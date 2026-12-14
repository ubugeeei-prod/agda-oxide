module mixfix_operators where

-- Lesson 6: mixfix operators, precedence, and associativity.

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_; _-_)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)

------------------------------------------------------------------------
-- Step 1. Underscores in a name mark the argument positions. `_⊕_` is an
-- infix operator, `¬_` a prefix one, `_!` a postfix one, and
-- `if_then_else_` has three holes. Any Unicode word without spaces can be
-- an operator part.

_⊕_ : Nat → Nat → Nat
m ⊕ n = m + n + 1

_! : Nat → Nat
zero  ! = 1
suc n ! = suc n * (n !)

if_then_else_ : ∀ {A : Set} → Bool → A → A → A
if true  then t else e = t
if false then t else e = e

-- An operator can always be used as an ordinary function by writing its
-- full name, and partially applied by leaving holes as underscores.
three : Nat
three = _⊕_ 1 1

add-ten : Nat → Nat
add-ten = _+ 10

------------------------------------------------------------------------
-- Step 2. Precedence. A fixity declaration gives an operator a precedence
-- (higher binds tighter) and an associativity: infixl groups to the left,
-- infixr to the right, infix not at all. Agda.Builtin.Nat declares
-- `infixl 6 _+_ _-_` and `infixl 7 _*_`. An operator without a declaration,
-- like `_⊕_` above, has precedence 20 and needs parentheses when combined.

data Expr : Set where
  lit  : Nat → Expr
  _⊞_  : Expr → Expr → Expr
  _⊠_  : Expr → Expr → Expr
  -_   : Expr → Expr

infixl 6 _⊞_
infixl 7 _⊠_
infix  8 -_

eval : Expr → Nat
eval (lit n) = n
eval (a ⊞ b) = eval a + eval b
eval (a ⊠ b) = eval a * eval b
eval (- a)   = 0 - eval a

-- ⊠ binds tighter than ⊞, so this is lit 1 ⊞ (lit 2 ⊠ lit 3).
precedence : lit 1 ⊞ lit 2 ⊠ lit 3 ≡ lit 1 ⊞ (lit 2 ⊠ lit 3)
precedence = refl

-- ⊞ groups to the left.
left-assoc : lit 1 ⊞ lit 2 ⊞ lit 3 ≡ (lit 1 ⊞ lit 2) ⊞ lit 3
left-assoc = refl

test-eval : eval (lit 1 ⊞ lit 2 ⊠ lit 3) ≡ 7
test-eval = refl

------------------------------------------------------------------------
-- Step 3. Right associativity suits list-building operators: x ∷ y ∷ []
-- is x ∷ (y ∷ []). The builtin `_∷_` has fixity infixr 5. Our own
-- operator on lists, declared the same way:

infixr 5 _++_

_++_ : ∀ {A : Set} → List A → List A → List A
[]       ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

test-append : 1 ∷ [] ++ 2 ∷ 3 ∷ [] ≡ 1 ∷ 2 ∷ 3 ∷ []
test-append = refl

------------------------------------------------------------------------
-- Step 4. Operators with holes inside. `_[_]≔_` updates a list at a
-- position, and `⟦_⟧` is a bracket-like closed operator.

infixl 9 _[_]≔_

_[_]≔_ : ∀ {A : Set} → List A → Nat → A → List A
[]       [ i     ]≔ v = []
(x ∷ xs) [ zero  ]≔ v = v ∷ xs
(x ∷ xs) [ suc i ]≔ v = x ∷ (xs [ i ]≔ v)

⟦_⟧ : Expr → Nat
⟦ e ⟧ = eval e

test-update : (1 ∷ 2 ∷ 3 ∷ []) [ 1 ]≔ 20 [ 2 ]≔ 30 ≡ 1 ∷ 20 ∷ 30 ∷ []
test-update = refl

test-bracket : ⟦ - lit 3 ⊞ lit 4 ⟧ ≡ 4
test-bracket = refl

-- The prefix `-_` (8) binds tighter than ⊞ (6), so the term above is
-- (- lit 3) ⊞ lit 4, and truncated subtraction makes - lit 3 equal 0.

------------------------------------------------------------------------
-- Step 5. Operators let a proof read like a calculation. Here is a small
-- library of equational reasoning, the same design the standard library
-- uses. `begin_` is prefix, `_≡⟨_⟩_` infix with a hole in the middle for
-- the justification, and `_∎` postfix.

cong : ∀ {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

infix  1 begin_
infixr 2 _≡⟨⟩_ _≡⟨_⟩_
infix  3 _∎

begin_ : ∀ {A : Set} {x y : A} → x ≡ y → x ≡ y
begin p = p

_≡⟨⟩_ : ∀ {A : Set} (x : A) {y : A} → x ≡ y → x ≡ y
x ≡⟨⟩ p = p

_≡⟨_⟩_ : ∀ {A : Set} (x : A) {y z : A} → x ≡ y → y ≡ z → x ≡ z
x ≡⟨ p ⟩ q = trans p q

_∎ : ∀ {A : Set} (x : A) → x ≡ x
x ∎ = refl

+-assoc : ∀ a b c → (a + b) + c ≡ a + (b + c)
+-assoc zero    b c = refl
+-assoc (suc a) b c = cong suc (+-assoc a b c)

-- ⊕ is associative. Each step names the law it uses; `≡⟨⟩` marks a step
-- that holds by computation alone.
⊕-assoc : ∀ a b c → (a ⊕ b) ⊕ c ≡ a ⊕ (b ⊕ c)
⊕-assoc a b c =
  begin
    (a ⊕ b) ⊕ c
  ≡⟨⟩
    ((a + b) + 1) + c + 1
  ≡⟨ cong (_+ 1) (+-assoc (a + b) 1 c) ⟩
    (a + b) + (1 + c) + 1
  ≡⟨ cong (_+ 1) (+-assoc a b (1 + c)) ⟩
    a + (b + (1 + c)) + 1
  ≡⟨ cong (λ x → a + x + 1) (lemma b c) ⟩
    a + (b + c + 1) + 1
  ≡⟨⟩
    a ⊕ (b ⊕ c)
  ∎
  where
    +-suc : ∀ m n → m + suc n ≡ suc (m + n)
    +-suc zero    n = refl
    +-suc (suc m) n = cong suc (+-suc m n)
    +-one : ∀ m → m + 1 ≡ suc m
    +-one zero    = refl
    +-one (suc m) = cong suc (+-one m)
    lemma : ∀ b c → b + (1 + c) ≡ b + c + 1
    lemma b c = trans (+-suc b c) (sym (+-one (b + c)))
