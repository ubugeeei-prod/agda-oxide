module combinators where

open import Agda.Builtin.Nat using (Nat; _==_)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import Agda.Builtin.Equality using (_≡_; refl)

data ⊥ : Set where

_×_ : Set → Set → Set
A × B = Σ A (λ _ → B)

sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

------------------------------------------------------------------------
-- Combinatory logic: applications of S and K, with variables for open
-- terms

data Term : Set where
  var : Nat → Term
  S K : Term
  _·_ : Term → Term → Term

infixl 9 _·_

-- One step of weak reduction, anywhere in a term.
infix 4 _⟶_ _⟶*_
data _⟶_ : Term → Term → Set where
  k    : ∀ {x y} → K · x · y ⟶ x
  s    : ∀ {x y z} → S · x · y · z ⟶ x · z · (y · z)
  appˡ : ∀ {t t′ u} → t ⟶ t′ → t · u ⟶ t′ · u
  appʳ : ∀ {t u u′} → u ⟶ u′ → t · u ⟶ t · u′

-- Many steps: the reflexive, transitive closure.
infixr 5 _∷_ _++_
data _⟶*_ : Term → Term → Set where
  done : ∀ {t} → t ⟶* t
  _∷_  : ∀ {t u v} → t ⟶ u → u ⟶* v → t ⟶* v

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

app* : ∀ {t t′ u u′} → t ⟶* t′ → u ⟶* u′ → t · u ⟶* t′ · u′
app* {t′ = t′} {u = u} p q = leftOf u p ++ rightOf t′ q

------------------------------------------------------------------------
-- Combinatory completeness: bracket abstraction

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

------------------------------------------------------------------------
-- From λ-terms to combinators

data Λ : Set where
  v   : Nat → Λ
  lam : Nat → Λ → Λ
  app : Λ → Λ → Λ

translate : Λ → Term
translate (v x)     = var x
translate (lam x t) = [ x ] translate t
translate (app t u) = translate t · translate u

-- A translated β-redex reduces to the translated body with the argument
-- substituted. Weak reduction stops there: it never reduces under an
-- abstraction, so the result matches the translation of the λ-calculus
-- contractum only up to extensional equality, not syntactically.
simulate : ∀ x t u →
           translate (app (lam x t) u) ⟶* translate t [ x := translate u ]
simulate x t u = β x (translate t) (translate u)

-- The translation of (λx. x x) y reduces to y y.
selfApply : translate (app (lam 0 (app (v 0) (v 0))) (v 1)) ⟶* var 1 · var 1
selfApply = simulate 0 (app (v 0) (v 0)) (v 1)

------------------------------------------------------------------------
-- Parallel reduction contracts any set of redexes at once

infix 4 _⇉_ _⇉*_
data _⇉_ : Term → Term → Set where
  pvar : ∀ {x} → var x ⇉ var x
  pS   : S ⇉ S
  pK   : K ⇉ K
  papp : ∀ {t t′ u u′} → t ⇉ t′ → u ⇉ u′ → t · u ⇉ t′ · u′
  pk   : ∀ {x x′ y} → x ⇉ x′ → K · x · y ⇉ x′
  ps   : ∀ {x x′ y y′ z z′} → x ⇉ x′ → y ⇉ y′ → z ⇉ z′ →
         S · x · y · z ⇉ x′ · z′ · (y′ · z′)

par-refl : ∀ t → t ⇉ t
par-refl (var x) = pvar
par-refl S       = pS
par-refl K       = pK
par-refl (t · u) = papp (par-refl t) (par-refl u)

step-par : ∀ {t u} → t ⟶ u → t ⇉ u
step-par k        = pk (par-refl _)
step-par s        = ps (par-refl _) (par-refl _) (par-refl _)
step-par (appˡ p) = papp (step-par p) (par-refl _)
step-par (appʳ p) = papp (par-refl _) (step-par p)

par-steps : ∀ {t u} → t ⇉ u → t ⟶* u
par-steps pvar         = done
par-steps pS           = done
par-steps pK           = done
par-steps (papp p q)   = app* (par-steps p) (par-steps q)
par-steps (pk p)       = k ∷ par-steps p
par-steps (ps p q r)   = s ∷ app* (app* (par-steps p) (par-steps r))
                                  (app* (par-steps q) (par-steps r))

------------------------------------------------------------------------
-- The complete development contracts every visible redex

cd : Term → Term
cd (var x)         = var x
cd S               = S
cd K               = K
cd (K · x · y)     = cd x
cd (S · x · y · z) = cd x · cd z · (cd y · cd z)
cd (t · u)         = cd t · cd u

-- Every parallel step can be completed to the complete development. The
-- cases follow the shape of the left operand, so that `cd` computes.
triangle : ∀ {t u} → t ⇉ u → u ⇉ cd t
triangle pvar        = pvar
triangle pS          = pS
triangle pK          = pK
triangle (pk p)      = triangle p
triangle (ps p q r)  = papp (papp (triangle p) (triangle r)) (papp (triangle q) (triangle r))
triangle (papp pvar q)            = papp pvar (triangle q)
triangle (papp pS q)              = papp pS (triangle q)
triangle (papp pK q)              = papp pK (triangle q)
triangle (papp p@(pk _) q)        = papp (triangle p) (triangle q)
triangle (papp p@(ps _ _ _) q)    = papp (triangle p) (triangle q)
triangle (papp (papp pK p) q)     = pk (triangle p)
triangle (papp (papp pS p) q)     = papp (papp pS (triangle p)) (triangle q)
triangle (papp p@(papp pvar _) q) = papp (triangle p) (triangle q)
triangle (papp p@(papp (pk _) _) q)       = papp (triangle p) (triangle q)
triangle (papp p@(papp (ps _ _ _) _) q)   = papp (triangle p) (triangle q)
triangle (papp (papp (papp pS p) p′) q)   = ps (triangle p) (triangle p′) (triangle q)
triangle (papp p@(papp (papp pK _) _) q)  = papp (triangle p) (triangle q)
triangle (papp p@(papp (papp pvar _) _) q) = papp (triangle p) (triangle q)
triangle (papp p@(papp (papp (papp _ _) _) _) q)  = papp (triangle p) (triangle q)
triangle (papp p@(papp (papp (pk _) _) _) q)      = papp (triangle p) (triangle q)
triangle (papp p@(papp (papp (ps _ _ _) _) _) q)  = papp (triangle p) (triangle q)

------------------------------------------------------------------------
-- Confluence

data _⇉*_ : Term → Term → Set where
  done : ∀ {t} → t ⇉* t
  _∷_  : ∀ {t u v} → t ⇉ u → u ⇉* v → t ⇉* v

Joinable : (Term → Term → Set) → (Term → Term → Set) → Term → Term → Set
Joinable R Q u w = Σ Term λ m → R u m × Q w m

strip : ∀ {t u w} → t ⇉ u → t ⇉* w → Joinable _⇉*_ _⇉_ u w
strip p done     = _ , done , p
strip p (q ∷ qs) with strip (triangle q) qs
... | m , cd⇉*m , w⇉m = m , (triangle p ∷ cd⇉*m) , w⇉m

par-confluence : ∀ {t u w} → t ⇉* u → t ⇉* w → Joinable _⇉*_ _⇉*_ u w
par-confluence done     qs = _ , qs , done
par-confluence (p ∷ rest) qs with strip p qs
... | m₁ , u₁⇉*m₁ , w⇉m₁ with par-confluence rest u₁⇉*m₁
...   | m , u⇉*m , m₁⇉*m = m , u⇉*m , (w⇉m₁ ∷ m₁⇉*m)

steps-pars : ∀ {t u} → t ⟶* u → t ⇉* u
steps-pars done     = done
steps-pars (p ∷ rest) = step-par p ∷ steps-pars rest

pars-steps : ∀ {t u} → t ⇉* u → t ⟶* u
pars-steps done     = done
pars-steps (p ∷ rest) = par-steps p ++ pars-steps rest

-- The Church–Rosser theorem for weak reduction.
church-rosser : ∀ {t u w} → t ⟶* u → t ⟶* w → Joinable _⟶*_ _⟶*_ u w
church-rosser p q with par-confluence (steps-pars p) (steps-pars q)
... | m , u⇉*m , w⇉*m = m , pars-steps u⇉*m , pars-steps w⇉*m

------------------------------------------------------------------------
-- Normal forms and consistency

Normal : Term → Set
Normal t = ∀ {u} → t ⟶ u → ⊥

normal-stays : ∀ {n m} → Normal n → n ⟶* m → n ≡ m
normal-stays nf done     = refl
normal-stays nf (p ∷ rest) with nf p
... | ()

unique-normal-form : ∀ {t n m} → t ⟶* n → t ⟶* m → Normal n → Normal m → n ≡ m
unique-normal-form p q nf-n nf-m with church-rosser p q
... | w , n⟶*w , m⟶*w = trans (normal-stays nf-n n⟶*w) (sym (normal-stays nf-m m⟶*w))

S-normal : Normal S
S-normal ()

K-normal : Normal K
K-normal ()

S≢K : S ≡ K → ⊥
S≢K ()

-- Combinatory logic is consistent: S and K have no common reduct, so not
-- every pair of terms is convertible.
consistent : Joinable _⟶*_ _⟶*_ S K → ⊥
consistent (m , S⟶*m , K⟶*m) =
  S≢K (trans (normal-stays S-normal S⟶*m) (sym (normal-stays K-normal K⟶*m)))

------------------------------------------------------------------------
-- Examples

-- λx. y x applied to z keeps the free variable y.
keepsFree : ([ 0 ] (var 1 · var 0)) · var 2 ⟶* var 1 · var 2
keepsFree = β 0 (var 1 · var 0) (var 2)

-- Not every term has a normal form: ω ω reduces to itself.
ω : Term
ω = S · I · I

loops : ω · ω ⟶* ω · ω
loops = s ∷ leftOf (I · ω) (identity ω) ++ rightOf ω (identity ω)
