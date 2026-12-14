module evaluator where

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
