module Example where

open import Agda.Builtin.Nat using (Nat; zero; suc; _==_; _<_; _-_)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Equality using (_≡_; refl)

-- Untyped λ-terms with de Bruijn indices: `var n` refers to the n-th
-- enclosing binder, counting from zero.
data Term : Set where
  var : Nat → Term
  ƛ_  : Term → Term
  _·_ : Term → Term → Term

infixl 7 _·_
infix  6 ƛ_

infix 0 if_then_else_
if_then_else_ : {A : Set} → Bool → A → A → A
if true  then a else b = a
if false then a else b = b

-- Make room for one more binder: indices at or above the cutoff grow.
shift : Nat → Term → Term
shift c (var n) = if n < c then var n else var (suc n)
shift c (ƛ t)   = ƛ shift (suc c) t
shift c (t · u) = shift c t · shift c u

-- Replace index j by u and close the gap the binder leaves behind.
subst : Nat → Term → Term → Term
subst j u (var n) = if n == j then u else if n < j then var n else var (n - 1)
subst j u (ƛ t)   = ƛ subst (suc j) (shift 0 u) t
subst j u (t · v) = subst j u t · subst j u v

-- Full β-reduction: a redex may be contracted anywhere, even under ƛ.
infix 4 _⟶_
data _⟶_ : Term → Term → Set where
  β    : ∀ {t u} → (ƛ t) · u ⟶ subst 0 u t
  lam  : ∀ {t t′} → t ⟶ t′ → ƛ t ⟶ ƛ t′
  appˡ : ∀ {t t′ u} → t ⟶ t′ → t · u ⟶ t′ · u
  appʳ : ∀ {t u u′} → u ⟶ u′ → t · u ⟶ t · u′

infix  4 _⟶*_
infixr 5 _∷_
data _⟶*_ : Term → Term → Set where
  done : ∀ {t} → t ⟶* t
  _∷_  : ∀ {t u v} → t ⟶ u → u ⟶* v → t ⟶* v

-- A step of the normal-order strategy, together with its justification.
infix 2 _by_ _via_
record Step (t : Term) : Set where
  constructor _by_
  field
    next  : Term
    proof : t ⟶ next

step : (t : Term) → Maybe (Step t)
step (var n)          = nothing
step (ƛ t) with step t
... | just (u by p)   = just (ƛ u by lam p)
... | nothing         = nothing
step ((ƛ t) · u)      = just (subst 0 u t by β)
step (var n · u) with step u
... | just (v by p)   = just (var n · v by appʳ p)
... | nothing         = nothing
step ((t · t′) · u) with step (t · t′)
... | just (v by p)   = just (v · u by appˡ p)
... | nothing with step u
...   | just (v by p) = just ((t · t′) · v by appʳ p)
...   | nothing       = nothing

-- The plain step function, and its soundness with respect to ⟶.
next : Term → Maybe Term
next t with step t
... | just (u by _) = just u
... | nothing       = nothing

next-sound : ∀ t {u} → next t ≡ just u → t ⟶ u
next-sound t eq with step t
next-sound t refl | just (u by p) = p
next-sound t ()   | nothing

-- Normalisation with fuel returns the reduction sequence it followed.
record Reduces (t : Term) : Set where
  constructor _via_
  field
    result : Term
    steps  : t ⟶* result

normalise : Nat → (t : Term) → Reduces t
normalise zero    t = t via done
normalise (suc n) t with step t
... | nothing       = t via done
... | just (u by p) with normalise n u
...   | v via ps    = v via (p ∷ ps)

-- Church numerals: n is λf. λx. fⁿ x.
one two : Term
one = ƛ ƛ var 1 · var 0
two = ƛ ƛ var 1 · (var 1 · var 0)

plus : Term
plus = ƛ ƛ ƛ ƛ var 3 · var 1 · (var 2 · var 1 · var 0)

-- One plus one reduces to two; the derivation is computed, then checked.
one+one : plus · one · one ⟶* two
one+one = Reduces.steps (normalise 10 (plus · one · one))

-- Ω reduces to itself in one β-step, so it has no normal form.
Ω : Term
Ω = (ƛ var 0 · var 0) · (ƛ var 0 · var 0)

Ω-loops : Ω ⟶ Ω
Ω-loops = β

stuck : next (ƛ var 0) ≡ nothing
stuck = refl
