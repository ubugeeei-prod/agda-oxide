// Curated modules for the examples menu. Each is checked by Ag2O in the
// browser test and by the pinned upstream Agda. The first one is loaded on
// start and contains one deliberate mistake, so the diagnostics are visible.

export type Example = { id: string; title: string; description: string; source: string };

export const examples: readonly Example[] = [
  {
    id: "vectors",
    title: "Vectors and their lengths",
    description: "A list whose length is part of its type.",
    source: `module Example where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.Equality using (_≡_; refl)

-- Vectors indexed by their length.
data Vec (A : Set) : Nat → Set where
  []  : Vec A zero
  _∷_ : ∀ {n} → A → Vec A n → Vec A (suc n)

infixr 5 _∷_ _++_

-- Appending adds the lengths, in the order of the arguments.
_++_ : ∀ {A m n} → Vec A m → Vec A n → Vec A (n + m)
[]       ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

cong : ∀ {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

-- Equational reasoning in the style of the standard library.
infixr 2 _≡⟨_⟩_
infix  3 _∎

_≡⟨_⟩_ : ∀ {A : Set} (x : A) {y z : A} → x ≡ y → y ≡ z → x ≡ z
x ≡⟨ refl ⟩ q = q

_∎ : ∀ {A : Set} (x : A) → x ≡ x
x ∎ = refl

+-identityʳ : ∀ n → n + zero ≡ n
+-identityʳ zero    = refl
+-identityʳ (suc n) = cong suc (+-identityʳ n)

+-suc : ∀ m n → m + suc n ≡ suc (m + n)
+-suc zero    n = refl
+-suc (suc m) n = cong suc (+-suc m n)

+-comm : ∀ m n → m + n ≡ n + m
+-comm zero    n = sym (+-identityʳ n)
+-comm (suc m) n =
  suc (m + n)  ≡⟨ cong suc (+-comm m n) ⟩
  suc (n + m)  ≡⟨ sym (+-suc n m) ⟩
  n + suc m    ∎

data ⊥ : Set where

-- The absurd pattern discharges an impossible equation.
zero≢suc : ∀ {n} → zero ≡ suc n → ⊥
zero≢suc ()

record Σ (A : Set) (B : A → Set) : Set where
  constructor _,_
  field
    fst : A
    snd : B fst

-- A vector packed with its length.
Sized : Set → Set
Sized A = Σ Nat (Vec A)

pair : Sized Nat
pair = 2 , (20 ∷ 22 ∷ [])
`,
  },
  {
    id: "arithmetic",
    title: "Arithmetic by induction",
    description: "Laws of addition, proved by induction on the naturals.",
    source: `module Example where

open import Agda.Builtin.Nat using (zero; suc; _+_; _*_)
open import Agda.Builtin.Equality using (_≡_; refl)

cong : ∀ {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

infixr 2 _≡⟨_⟩_
infix  3 _∎

_≡⟨_⟩_ : ∀ {A : Set} (x : A) {y z : A} → x ≡ y → y ≡ z → x ≡ z
x ≡⟨ refl ⟩ q = q

_∎ : ∀ {A : Set} (x : A) → x ≡ x
x ∎ = refl

+-assoc : ∀ m n p → (m + n) + p ≡ m + (n + p)
+-assoc zero    n p = refl
+-assoc (suc m) n p = cong suc (+-assoc m n p)

+-identityʳ : ∀ n → n + zero ≡ n
+-identityʳ zero    = refl
+-identityʳ (suc n) = cong suc (+-identityʳ n)

+-suc : ∀ m n → m + suc n ≡ suc (m + n)
+-suc zero    n = refl
+-suc (suc m) n = cong suc (+-suc m n)

+-comm : ∀ m n → m + n ≡ n + m
+-comm zero    n = sym (+-identityʳ n)
+-comm (suc m) n =
  suc (m + n)  ≡⟨ cong suc (+-comm m n) ⟩
  suc (n + m)  ≡⟨ sym (+-suc n m) ⟩
  n + suc m    ∎

-- Multiplication distributes over addition on the right.
*-distribʳ-+ : ∀ m n p → (m + n) * p ≡ m * p + n * p
*-distribʳ-+ zero    n p = refl
*-distribʳ-+ (suc m) n p =
  p + (m + n) * p      ≡⟨ cong (p +_) (*-distribʳ-+ m n p) ⟩
  p + (m * p + n * p)  ≡⟨ sym (+-assoc p (m * p) (n * p)) ⟩
  (p + m * p) + n * p  ∎

-- Closed instances compute by evaluation alone.
six : 2 * 3 ≡ 3 + 3
six = refl
`,
  },
  {
    id: "words",
    title: "Machine words",
    description: "64-bit machine words and the naturals they encode.",
    source: `module Example where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_; _==_)
open import Agda.Builtin.Bool using (Bool; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Word using (Word64; primWord64ToNat; primWord64FromNat)
open import Agda.Builtin.Word.Properties using (primWord64ToNatInjective)

cong : ∀ {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

-- Word64 values are reached through their Nat view.
2³² : Nat
2³² = 4294967296

survives : primWord64ToNat (primWord64FromNat 2³²) ≡ 2³²
survives = refl

-- Addition on words, computed through the Nat view.
_⊕_ : Word64 → Word64 → Word64
a ⊕ b = primWord64FromNat (primWord64ToNat a + primWord64ToNat b)

infixl 6 _⊕_

doubles : primWord64ToNat (primWord64FromNat 2³² ⊕ primWord64FromNat 2³²) ≡ 2 * 2³²
doubles = refl

-- Injectivity of the Nat view is a builtin property.
viaNat : primWord64FromNat (2 * 3) ≡ primWord64FromNat 6
viaNat = primWord64ToNatInjective _ _ refl

+-suc : ∀ m n → m + suc n ≡ suc (m + n)
+-suc zero    n = refl
+-suc (suc m) n = cong suc (+-suc m n)

+-comm : ∀ m n → m + n ≡ n + m
+-comm zero    zero    = refl
+-comm zero    (suc n) = cong suc (+-comm zero n)
+-comm (suc m) n       = trans (cong suc (+-comm m n)) (sym (+-suc n m))

-- Commutativity transfers from Nat to words.
⊕-comm : ∀ a b → a ⊕ b ≡ b ⊕ a
⊕-comm a b = cong primWord64FromNat (+-comm (primWord64ToNat a) (primWord64ToNat b))

isZero : Word64 → Bool
isZero w = primWord64ToNat w == 0

zero? : isZero (primWord64FromNat 0) ≡ true
zero? = refl
`,
  },
  {
    id: "evaluator",
    title: "A typed evaluator",
    description: "Typed terms evaluated to the values their types promise.",
    source: `module Example where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)

-- Object types and their meaning in Agda.
data Ty : Set where
  nat bool : Ty

⟦_⟧ : Ty → Set
⟦ nat  ⟧ = Nat
⟦ bool ⟧ = Bool

-- Intrinsically typed terms: ill-typed programs cannot be written.
data Term : Ty → Set where
  lit   : Nat → Term nat
  tt ff : Term bool
  _⊕_   : Term nat → Term nat → Term nat
  _≤?_  : Term nat → Term nat → Term bool
  if_then_else_ : ∀ {t} → Term bool → Term t → Term t → Term t

infixl 6 _⊕_
infix  4 _≤?_
infix  0 if_then_else_

_≤ᵇ_ : Nat → Nat → Bool
zero  ≤ᵇ n     = true
suc m ≤ᵇ zero  = false
suc m ≤ᵇ suc n = m ≤ᵇ n

eval : ∀ {t} → Term t → ⟦ t ⟧
eval (lit n)              = n
eval tt                   = true
eval ff                   = false
eval (a ⊕ b)              = eval a + eval b
eval (a ≤? b)             = eval a ≤ᵇ eval b
eval (if c then a else b) with eval c
... | true  = eval a
... | false = eval b

-- Constant folding preserves meaning.
fold : ∀ {t} → Term t → Term t
fold (a ⊕ b) with fold a | fold b
... | lit m | lit n = lit (m + n)
... | a′    | b′    = a′ ⊕ b′
fold t = t

example : Term nat
example = if lit 2 ⊕ lit 3 ≤? lit 4 then lit 0 else lit 1 ⊕ lit 41

evaluates : eval example ≡ 42
evaluates = refl

folds : eval (fold (lit 20 ⊕ lit 22)) ≡ 42
folds = refl
`,
  },
  {
    id: "blank",
    title: "Blank module",
    description: "Start with an empty Agda module.",
    source: "module Example where\n",
  },
];
