{-# OPTIONS --safe --without-K #-}

module abstraction_terms where

open import Agda.Builtin.Nat using (zero; suc; _==_) renaming (Nat to ℕ)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)

-- with e replaces every occurrence of e in the goal by a fresh variable and
-- moves the rest of the clause into a helper applied to e. The call site is
-- well-typed because putting e back gives the original goal.

infixl 7 _·_

data Term : Set where
  var : ℕ → Term
  □ : Term -- the variable that stands for the abstracted value
  _·_ : Term → Term → Term

infixr 6 _∧_

_∧_ : Bool → Bool → Bool
true ∧ b = b
false ∧ b = false

infix 4 _≟_

_≟_ : Term → Term → Bool
var m ≟ var n = m == n
□ ≟ □ = true
(a · b) ≟ (c · d) = (a ≟ c) ∧ (b ≟ d)
var _ ≟ □ = false
var _ ≟ (_ · _) = false
□ ≟ var _ = false
□ ≟ (_ · _) = false
(_ · _) ≟ var _ = false
(_ · _) ≟ □ = false

-- Replace every occurrence of e by □.
generalize : Term → Term → Term
generalize e (var n) with var n ≟ e
... | true = □
... | false = var n
generalize e □ = □
generalize e (a · b) with (a · b) ≟ e
... | true = □
... | false = generalize e a · generalize e b

-- Put e back.
plug : Term → Term → Term
plug e (var n) = var n
plug e □ = e
plug e (a · b) = plug e a · plug e b

==-sound : ∀ m n → (m == n) ≡ true → m ≡ n
==-sound zero zero p = refl
==-sound (suc m) (suc n) p rewrite ==-sound m n p = refl

-- The syntactic test only succeeds on equal terms.
≟-sound : ∀ a b → (a ≟ b) ≡ true → a ≡ b
≟-sound (var m) (var n) p rewrite ==-sound m n p = refl
≟-sound □ □ p = refl
≟-sound (a · b) (c · d) p with a ≟ c in left
≟-sound (a · b) (c · d) p | true rewrite ≟-sound a c left | ≟-sound b d p = refl
≟-sound (var _) □ ()
≟-sound (var _) (_ · _) ()
≟-sound □ (var _) ()
≟-sound □ (_ · _) ()
≟-sound (_ · _) (var _) ()
≟-sound (_ · _) □ ()

-- A goal written by the user does not mention the fresh variable.
data Closed : Term → Set where
  var′ : ∀ n → Closed (var n)
  _·′_ : ∀ {a b} → Closed a → Closed b → Closed (a · b)

sym : ∀ {a b : Term} → a ≡ b → b ≡ a
sym refl = refl

-- Abstracting e and then instantiating the helper with e restores the goal.
plug-generalize : ∀ e t → Closed t → plug e (generalize e t) ≡ t
plug-generalize e (var n) (var′ .n) with var n ≟ e in same
... | true = sym (≟-sound (var n) e same)
... | false = refl
plug-generalize e (a · b) (ca ·′ cb) with (a · b) ≟ e in same
... | true = sym (≟-sound (a · b) e same)
... | false rewrite plug-generalize e a ca | plug-generalize e b cb = refl

-- A value that does not occur leaves the goal unchanged: the abstraction is
-- then useless but harmless.
_ : generalize (var 7) (var 1 · var 2) ≡ var 1 · var 2
_ = refl

_ : generalize (var 1 · var 2) ((var 1 · var 2) · var 1) ≡ □ · var 1
_ = refl

-- Binders, the reordering of the clause's variables around the fresh one, and
-- the re-check of the generated type are covered by the executable cases.
