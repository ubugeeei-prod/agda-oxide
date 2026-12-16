{-# OPTIONS --safe --without-K #-}

module print where

open import Agda.Builtin.Nat using (zero; suc) renaming (Nat to ℕ)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Equality using (_≡_; refl)

-- A universe level is displayed as a subscript (Set₂) when it is a closed
-- numeral, and as an applied level (Set ℓ) otherwise.
infixl 6 _⊔′_

data Level : Set where
  lzero : Level
  lsuc : Level → Level
  var : ℕ → Level
  _⊔′_ : Level → Level → Level

map : (ℕ → ℕ) → Maybe ℕ → Maybe ℕ
map f nothing = nothing
map f (just x) = just (f x)

-- The numeral a level denotes, when it is one.
closed : Level → Maybe ℕ
closed lzero = just 0
closed (lsuc ℓ) = map suc (closed ℓ)
closed (var x) = nothing
closed (ℓ ⊔′ ℓ′) = nothing

numeral : ℕ → Level
numeral zero = lzero
numeral (suc n) = lsuc (numeral n)

-- Every numeral is displayed as itself.
closed-numeral : ∀ n → closed (numeral n) ≡ just n
closed-numeral zero = refl
closed-numeral (suc n) rewrite closed-numeral n = refl

-- A level over a variable is never displayed as a numeral, however many
-- successors surround it.
open-above : (n x : ℕ) → Level
open-above zero x = var x
open-above (suc n) x = lsuc (open-above n x)

closed-open : ∀ n x → closed (open-above n x) ≡ nothing
closed-open zero x = refl
closed-open (suc n) x rewrite closed-open n x = refl

-- Set₀ is written Set, and Set₁ is its type.
_ : closed (numeral 0) ≡ just 0
_ = refl

_ : closed (lsuc (lsuc lzero)) ≡ just 2
_ = refl

-- Rendering can place the name on either side without changing the field or
-- its receiver. This abstracts over the tokens which group the receiver.
data Style : Set where
  prefix postfix : Style

data Projection : Set where
  prefix-form postfix-form : ℕ → ℕ → Projection

render : Style → (name receiver : ℕ) → Projection
render prefix name receiver = prefix-form name receiver
render postfix name receiver = postfix-form receiver name

record Selection : Set where
  constructor select
  field
    projection receiver : ℕ

selection : Projection → Selection
selection (prefix-form name receiver) = select name receiver
selection (postfix-form receiver name) = select name receiver

same-selection : ∀ name receiver →
  selection (render prefix name receiver) ≡ selection (render postfix name receiver)
same-selection name receiver = refl

-- The arguments an application shows. Agda's default display keeps the
-- explicit arguments, in order, and drops the hidden and instance ones that
-- the head's type declares; braced display (--show-implicit) keeps them all.
data Visibility : Set where
  explicit hidden instance′ : Visibility

data Arguments : Set where
  visible braced : Arguments

data List (A : Set) : Set where
  [] : List A
  _∷_ : A → List A → List A

infixr 5 _∷_

length : {A : Set} → List A → ℕ
length [] = zero
length (_ ∷ xs) = suc (length xs)

explicits : List Visibility → ℕ
explicits [] = zero
explicits (explicit ∷ vs) = suc (explicits vs)
explicits (hidden ∷ vs) = explicits vs
explicits (instance′ ∷ vs) = explicits vs

shown : Arguments → List Visibility → List Visibility
shown braced vs = vs
shown visible [] = []
shown visible (explicit ∷ vs) = explicit ∷ shown visible vs
shown visible (hidden ∷ vs) = shown visible vs
shown visible (instance′ ∷ vs) = shown visible vs

-- Visible display shows exactly the explicit arguments.
visible-explicit : ∀ vs → length (shown visible vs) ≡ explicits vs
visible-explicit [] = refl
visible-explicit (explicit ∷ vs) rewrite visible-explicit vs = refl
visible-explicit (hidden ∷ vs) = visible-explicit vs
visible-explicit (instance′ ∷ vs) = visible-explicit vs

-- Braced display loses no argument.
braced-all : ∀ vs → length (shown braced vs) ≡ length vs
braced-all vs = refl

-- Names, mixfix display, and parenthesization are covered by the executable
-- cases; the kernel normalizes maxima before display, so ⊔′ is never closed.
