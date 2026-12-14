module Example where

open import Agda.Builtin.Nat using (Nat; _==_)
open import Agda.Builtin.Bool using (Bool; true; false)

-- Combinatory logic: applications of S and K, with variables for open terms.
data Term : Set where
  var : Nat → Term
  S K : Term
  _·_ : Term → Term → Term

infixl 9 _·_

-- One step of weak reduction, anywhere in a term.
infix 4 _⟶_
data _⟶_ : Term → Term → Set where
  k    : ∀ {x y} → K · x · y ⟶ x
  s    : ∀ {x y z} → S · x · y · z ⟶ x · z · (y · z)
  appˡ : ∀ {t t′ u} → t ⟶ t′ → t · u ⟶ t′ · u
  appʳ : ∀ {t u u′} → u ⟶ u′ → t · u ⟶ t · u′

-- Many steps: the reflexive, transitive closure.
infix  4 _⟶*_
infixr 5 _∷_
data _⟶*_ : Term → Term → Set where
  done : ∀ {t} → t ⟶* t
  _∷_  : ∀ {t u v} → t ⟶ u → u ⟶* v → t ⟶* v

infixr 5 _++_
_++_ : ∀ {t u v} → t ⟶* u → u ⟶* v → t ⟶* v
done     ++ q = q
(p ∷ ps) ++ q = p ∷ (ps ++ q)

-- Reductions inside either side of an application.
leftOf : ∀ {t t′} u → t ⟶* t′ → t · u ⟶* t′ · u
leftOf u done     = done
leftOf u (p ∷ ps) = appˡ p ∷ leftOf u ps

rightOf : ∀ t {u u′} → u ⟶* u′ → t · u ⟶* t · u′
rightOf t done     = done
rightOf t (p ∷ ps) = appʳ p ∷ rightOf t ps

-- The identity combinator is definable: S K K x reduces to x.
I : Term
I = S · K · K

identity : ∀ x → I · x ⟶* x
identity x = s ∷ k ∷ done

infix 0 if_then_else_
if_then_else_ : {A : Set} → Bool → A → A → A
if true  then a else b = a
if false then a else b = b

-- Substitution of u for the variable x.
_[_:=_] : Term → Nat → Term → Term
var y   [ x := u ] = if x == y then u else var y
S       [ x := u ] = S
K       [ x := u ] = K
(t · v) [ x := u ] = t [ x := u ] · v [ x := u ]

-- Bracket abstraction removes a variable, so combinators can express λ.
[_]_ : Nat → Term → Term
[ x ] var y   = if x == y then I else K · var y
[ x ] S       = K · S
[ x ] K       = K · K
[ x ] (t · v) = S · ([ x ] t) · ([ x ] v)

infix 10 [_]_

-- Correctness: an abstraction applied to u reduces to the substitution.
β : ∀ x t u → ([ x ] t) · u ⟶* t [ x := u ]
β x (var y) u with x == y
... | true  = identity u
... | false = k ∷ done
β x S       u = k ∷ done
β x K       u = k ∷ done
β x (t · v) u =
  s ∷ leftOf (([ x ] v) · u) (β x t u) ++ rightOf (t [ x := u ]) (β x v u)

-- λf. f f, applied to K, behaves as K K.
selfApply : ([ 0 ] (var 0 · var 0)) · K ⟶* K · K
selfApply = β 0 (var 0 · var 0) K

-- λx. y x applied to z keeps the free variable y.
keepsFree : ([ 0 ] (var 1 · var 0)) · var 2 ⟶* var 1 · var 2
keepsFree = β 0 (var 1 · var 0) (var 2)

-- Not every term has a normal form: ω ω reduces to itself.
ω : Term
ω = S · I · I

loops : ω · ω ⟶* ω · ω
loops = s ∷ leftOf (I · ω) (identity ω) ++ rightOf ω (identity ω)
