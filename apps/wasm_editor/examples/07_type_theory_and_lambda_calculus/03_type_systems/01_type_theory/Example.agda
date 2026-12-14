module Example where

open import Agda.Builtin.Nat using (Nat; _+_; _==_)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import Agda.Builtin.Equality using (_≡_; refl)

data ⊥ : Set where

-- A tiny language whose raw syntax also admits ill-typed terms.
data Ty : Set where
  nat bool : Ty

data Expr : Set where
  num           : Nat → Expr
  yes no        : Expr
  _⊕_ _≐_       : Expr → Expr → Expr
  if_then_else_ : Expr → Expr → Expr → Expr

infix 4 _⊢∶_

-- The typing relation is the specification the checker must meet.
data _⊢∶_ : Expr → Ty → Set where
  t-num : ∀ {n} → num n ⊢∶ nat
  t-yes : yes ⊢∶ bool
  t-no  : no ⊢∶ bool
  t-add : ∀ {a b} → a ⊢∶ nat → b ⊢∶ nat → a ⊕ b ⊢∶ nat
  t-eq  : ∀ {a b} → a ⊢∶ nat → b ⊢∶ nat → a ≐ b ⊢∶ bool
  t-if  : ∀ {c a b t} → c ⊢∶ bool → a ⊢∶ t → b ⊢∶ t → if c then a else b ⊢∶ t

-- Uniqueness of types: an expression has at most one type.
unique : ∀ {e s t} → e ⊢∶ s → e ⊢∶ t → s ≡ t
unique t-num        t-num         = refl
unique t-yes        t-yes         = refl
unique t-no         t-no          = refl
unique (t-add _ _)  (t-add _ _)   = refl
unique (t-eq _ _)   (t-eq _ _)    = refl
unique (t-if _ a _) (t-if _ a′ _) = unique a a′

nat≢bool : nat ≡ bool → ⊥
nat≢bool ()

trans : ∀ {x y z : Ty} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

-- A decision either produces evidence or refutes every possible evidence.
data Dec (P : Set) : Set where
  ok  : P → Dec P
  bad : (P → ⊥) → Dec P

Typable : Expr → Set
Typable e = Σ Ty (λ t → e ⊢∶ t)

-- Type inference is sound (`ok` carries a derivation) and complete (`bad`
-- proves that no derivation exists), so it decides typability.
infer : (e : Expr) → Dec (Typable e)
infer (num n) = ok (nat , t-num)
infer yes     = ok (bool , t-yes)
infer no      = ok (bool , t-no)
infer (a ⊕ b) with infer a | infer b
... | ok (nat , p)  | ok (nat , q)  = ok (nat , t-add p q)
... | ok (bool , p) | _             = bad λ { (_ , t-add p′ _) → nat≢bool (unique p′ p) }
... | ok (nat , _)  | ok (bool , q) = bad λ { (_ , t-add _ q′) → nat≢bool (unique q′ q) }
... | ok (nat , _)  | bad ¬q        = bad λ { (_ , t-add _ q) → ¬q (nat , q) }
... | bad ¬p        | _             = bad λ { (_ , t-add p _) → ¬p (nat , p) }
infer (a ≐ b) with infer a | infer b
... | ok (nat , p)  | ok (nat , q)  = ok (bool , t-eq p q)
... | ok (bool , p) | _             = bad λ { (_ , t-eq p′ _) → nat≢bool (unique p′ p) }
... | ok (nat , _)  | ok (bool , q) = bad λ { (_ , t-eq _ q′) → nat≢bool (unique q′ q) }
... | ok (nat , _)  | bad ¬q        = bad λ { (_ , t-eq _ q) → ¬q (nat , q) }
... | bad ¬p        | _             = bad λ { (_ , t-eq p _) → ¬p (nat , p) }
infer (if c then a else b) with infer c | infer a | infer b
... | bad ¬p        | _            | _            = bad λ { (_ , t-if p _ _) → ¬p (bool , p) }
... | ok (nat , p)  | _            | _            = bad λ { (_ , t-if p′ _ _) → nat≢bool (unique p p′) }
... | ok (bool , _) | bad ¬q       | _            = bad λ { (t , t-if _ q _) → ¬q (t , q) }
... | ok (bool , _) | ok _         | bad ¬r       = bad λ { (t , t-if _ _ r) → ¬r (t , r) }
... | ok (bool , p) | ok (nat , q) | ok (nat , r) = ok (nat , t-if p q r)
... | ok (bool , p) | ok (bool , q) | ok (bool , r) = ok (bool , t-if p q r)
... | ok (bool , _) | ok (nat , q) | ok (bool , r) =
  bad λ { (_ , t-if _ q′ r′) → nat≢bool (trans (unique q q′) (unique r′ r)) }
... | ok (bool , _) | ok (bool , q) | ok (nat , r) =
  bad λ { (_ , t-if _ q′ r′) → nat≢bool (trans (unique r r′) (unique q′ q)) }

-- Type safety: an untyped evaluator never gets stuck on a typed expression.
data Val : Set where
  nv : Nat → Val
  bv : Bool → Val

add : Maybe Val → Maybe Val → Maybe Val
add (just (nv m)) (just (nv n)) = just (nv (m + n))
add _             _             = nothing

eq : Maybe Val → Maybe Val → Maybe Val
eq (just (nv m)) (just (nv n)) = just (bv (m == n))
eq _             _             = nothing

branch : Maybe Val → Maybe Val → Maybe Val → Maybe Val
branch (just (bv true))  x _ = x
branch (just (bv false)) _ y = y
branch _                 _ _ = nothing

run : Expr → Maybe Val
run (num n)              = just (nv n)
run yes                  = just (bv true)
run no                   = just (bv false)
run (a ⊕ b)              = add (run a) (run b)
run (a ≐ b)              = eq (run a) (run b)
run (if c then a else b) = branch (run c) (run a) (run b)

-- The meaning of a type, and the value a typed expression denotes.
⟦_⟧ : Ty → Set
⟦ nat ⟧  = Nat
⟦ bool ⟧ = Bool

embed : (t : Ty) → ⟦ t ⟧ → Val
embed nat  n = nv n
embed bool b = bv b

eval : ∀ {e t} → e ⊢∶ t → ⟦ t ⟧
eval (t-num {n}) = n
eval t-yes       = true
eval t-no        = false
eval (t-add p q) = eval p + eval q
eval (t-eq p q)  = eval p == eval q
eval (t-if p q r) with eval p
... | true  = eval q
... | false = eval r

safe : ∀ {e t} (d : e ⊢∶ t) → run e ≡ just (embed t (eval d))
safe t-num        = refl
safe t-yes        = refl
safe t-no         = refl
safe (t-add p q) rewrite safe p | safe q = refl
safe (t-eq p q)  rewrite safe p | safe q = refl
safe (t-if p q r) rewrite safe p | safe q | safe r with eval p
... | true  = refl
... | false = refl

example : Expr
example = if num 2 ≐ num 2 then num 40 ⊕ num 2 else num 0

types : infer example ≡ ok (nat , t-if (t-eq t-num t-num) (t-add t-num t-num) t-num)
types = refl

runs : run example ≡ just (nv 42)
runs = refl
