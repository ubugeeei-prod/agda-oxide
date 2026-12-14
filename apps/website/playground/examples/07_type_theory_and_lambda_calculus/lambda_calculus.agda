module lambda_calculus where

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import Agda.Builtin.Equality using (_≡_; refl)

------------------------------------------------------------------------
-- Equality

cong : ∀ {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

cong₂ : ∀ {A B C : Set} (f : A → B → C) {x y u v} → x ≡ y → u ≡ v → f x u ≡ f y v
cong₂ f refl refl = refl

sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

-- Pointwise equality of functions: the substitution lemmas below are
-- stated with it, since function extensionality is not available.
infix 4 _≗_
_≗_ : ∀ {A B : Set} → (A → B) → (A → B) → Set
f ≗ g = ∀ x → f x ≡ g x

_×_ : Set → Set → Set
A × B = Σ A (λ _ → B)

data ⊥ : Set where

------------------------------------------------------------------------
-- Terms with de Bruijn indices: `var n` refers to the n-th enclosing
-- binder, counting from zero.

data Term : Set where
  var : Nat → Term
  ƛ_  : Term → Term
  _·_ : Term → Term → Term

infixl 7 _·_
infix  6 ƛ_

------------------------------------------------------------------------
-- Renaming and parallel substitution
--
-- A substitution σ replaces every variable at once. Under a binder it is
-- extended: index 0 stays, and the other images are shifted past it.

ext : (Nat → Nat) → Nat → Nat
ext ρ zero    = zero
ext ρ (suc x) = suc (ρ x)

rename : (Nat → Nat) → Term → Term
rename ρ (var x) = var (ρ x)
rename ρ (ƛ t)   = ƛ rename (ext ρ) t
rename ρ (t · u) = rename ρ t · rename ρ u

exts : (Nat → Term) → Nat → Term
exts σ zero    = var zero
exts σ (suc x) = rename suc (σ x)

subst : (Nat → Term) → Term → Term
subst σ (var x) = σ x
subst σ (ƛ t)   = ƛ subst (exts σ) t
subst σ (t · u) = subst σ t · subst σ u

-- Single substitution, as a β-step needs: index 0 becomes u, and the
-- other free variables move down by one.
σ₀ : Term → Nat → Term
σ₀ u zero    = u
σ₀ u (suc x) = var x

_[_] : Term → Term → Term
t [ u ] = subst (σ₀ u) t

------------------------------------------------------------------------
-- The algebra of substitution

ext-cong : ∀ {ρ ρ′} → ρ ≗ ρ′ → ext ρ ≗ ext ρ′
ext-cong p zero    = refl
ext-cong p (suc x) = cong suc (p x)

rename-cong : ∀ {ρ ρ′} → ρ ≗ ρ′ → ∀ t → rename ρ t ≡ rename ρ′ t
rename-cong p (var x) = cong var (p x)
rename-cong p (ƛ t)   = cong ƛ_ (rename-cong (ext-cong p) t)
rename-cong p (t · u) = cong₂ _·_ (rename-cong p t) (rename-cong p u)

exts-cong : ∀ {σ τ} → σ ≗ τ → exts σ ≗ exts τ
exts-cong p zero    = refl
exts-cong p (suc x) = cong (rename suc) (p x)

subst-cong : ∀ {σ τ} → σ ≗ τ → ∀ t → subst σ t ≡ subst τ t
subst-cong p (var x) = p x
subst-cong p (ƛ t)   = cong ƛ_ (subst-cong (exts-cong p) t)
subst-cong p (t · u) = cong₂ _·_ (subst-cong p t) (subst-cong p u)

rename-rename : ∀ ρ ρ′ t → rename ρ (rename ρ′ t) ≡ rename (λ x → ρ (ρ′ x)) t
rename-rename ρ ρ′ (var x) = refl
rename-rename ρ ρ′ (ƛ t)   =
  cong ƛ_ (trans (rename-rename (ext ρ) (ext ρ′) t)
                 (rename-cong (λ { zero → refl ; (suc x) → refl }) t))
rename-rename ρ ρ′ (t · u) = cong₂ _·_ (rename-rename ρ ρ′ t) (rename-rename ρ ρ′ u)

subst-rename : ∀ σ ρ t → subst σ (rename ρ t) ≡ subst (λ x → σ (ρ x)) t
subst-rename σ ρ (var x) = refl
subst-rename σ ρ (ƛ t)   =
  cong ƛ_ (trans (subst-rename (exts σ) (ext ρ) t)
                 (subst-cong (λ { zero → refl ; (suc x) → refl }) t))
subst-rename σ ρ (t · u) = cong₂ _·_ (subst-rename σ ρ t) (subst-rename σ ρ u)

rename-exts : ∀ ρ σ → (λ x → rename (ext ρ) (exts σ x)) ≗ exts (λ y → rename ρ (σ y))
rename-exts ρ σ zero    = refl
rename-exts ρ σ (suc x) =
  trans (rename-rename (ext ρ) suc (σ x)) (sym (rename-rename suc ρ (σ x)))

rename-subst : ∀ ρ σ t → rename ρ (subst σ t) ≡ subst (λ x → rename ρ (σ x)) t
rename-subst ρ σ (var x) = refl
rename-subst ρ σ (ƛ t)   =
  cong ƛ_ (trans (rename-subst (ext ρ) (exts σ) t) (subst-cong (rename-exts ρ σ) t))
rename-subst ρ σ (t · u) = cong₂ _·_ (rename-subst ρ σ t) (rename-subst ρ σ u)

exts-subst : ∀ σ τ → (λ x → subst (exts σ) (exts τ x)) ≗ exts (λ y → subst σ (τ y))
exts-subst σ τ zero    = refl
exts-subst σ τ (suc x) =
  trans (subst-rename (exts σ) suc (τ x)) (sym (rename-subst suc σ (τ x)))

-- Substitutions compose.
subst-subst : ∀ σ τ t → subst σ (subst τ t) ≡ subst (λ x → subst σ (τ x)) t
subst-subst σ τ (var x) = refl
subst-subst σ τ (ƛ t)   =
  cong ƛ_ (trans (subst-subst (exts σ) (exts τ) t) (subst-cong (exts-subst σ τ) t))
subst-subst σ τ (t · u) = cong₂ _·_ (subst-subst σ τ t) (subst-subst σ τ u)

-- The identity substitution.
subst-var : ∀ t → subst var t ≡ t
subst-var (var x) = refl
subst-var (ƛ t)   =
  cong ƛ_ (trans (subst-cong (λ { zero → refl ; (suc x) → refl }) t) (subst-var t))
subst-var (t · u) = cong₂ _·_ (subst-var t) (subst-var u)

-- The substitution lemma: substituting into a β-redex's result is the
-- same as substituting into its parts.
subst-[] : ∀ σ t u → subst σ (t [ u ]) ≡ subst (exts σ) t [ subst σ u ]
subst-[] σ t u =
  trans (subst-subst σ (σ₀ u) t)
        (trans (subst-cong pointwise t)
               (sym (subst-subst (σ₀ (subst σ u)) (exts σ) t)))
  where
  pointwise : (λ x → subst σ (σ₀ u x)) ≗ (λ x → subst (σ₀ (subst σ u)) (exts σ x))
  pointwise zero    = refl
  pointwise (suc y) =
    sym (trans (subst-rename (σ₀ (subst σ u)) suc (σ y)) (subst-var (σ y)))

-- Renaming is a substitution by variables.
rename-subst-var : ∀ ρ t → rename ρ t ≡ subst (λ x → var (ρ x)) t
rename-subst-var ρ (var x) = refl
rename-subst-var ρ (ƛ t)   =
  cong ƛ_ (trans (rename-subst-var (ext ρ) t)
                 (subst-cong (λ { zero → refl ; (suc x) → refl }) t))
rename-subst-var ρ (t · u) = cong₂ _·_ (rename-subst-var ρ t) (rename-subst-var ρ u)

rename-[] : ∀ ρ t u → rename ρ (t [ u ]) ≡ rename (ext ρ) t [ rename ρ u ]
rename-[] ρ t u =
  trans (rename-subst-var ρ (t [ u ]))
        (trans (subst-[] (λ x → var (ρ x)) t u)
               (sym (cong₂ _[_]
                      (trans (rename-subst-var (ext ρ) t)
                             (subst-cong (λ { zero → refl ; (suc x) → refl }) t))
                      (rename-subst-var ρ u))))

------------------------------------------------------------------------
-- Full β-reduction: a redex may be contracted anywhere, even under ƛ

infix 4 _⟶_ _⟶*_
data _⟶_ : Term → Term → Set where
  β    : ∀ {t u} → (ƛ t) · u ⟶ t [ u ]
  lam  : ∀ {t t′} → t ⟶ t′ → ƛ t ⟶ ƛ t′
  appˡ : ∀ {t t′ u} → t ⟶ t′ → t · u ⟶ t′ · u
  appʳ : ∀ {t u u′} → u ⟶ u′ → t · u ⟶ t · u′

infixr 5 _∷_
data _⟶*_ : Term → Term → Set where
  done : ∀ {t} → t ⟶* t
  _∷_  : ∀ {t u v} → t ⟶ u → u ⟶* v → t ⟶* v

infixr 5 _++_
_++_ : ∀ {t u v} → t ⟶* u → u ⟶* v → t ⟶* v
done     ++ qs = qs
(p ∷ ps) ++ qs = p ∷ (ps ++ qs)

lam* : ∀ {t t′} → t ⟶* t′ → ƛ t ⟶* ƛ t′
lam* done     = done
lam* (p ∷ ps) = lam p ∷ lam* ps

app* : ∀ {t t′ u u′} → t ⟶* t′ → u ⟶* u′ → t · u ⟶* t′ · u′
app* done     done     = done
app* done     (q ∷ qs) = appʳ q ∷ app* done qs
app* (p ∷ ps) qs       = appˡ p ∷ app* ps qs

------------------------------------------------------------------------
-- Parallel reduction contracts any set of redexes at once

infix 4 _⇛_ _⇛*_
data _⇛_ : Term → Term → Set where
  pvar  : ∀ {x} → var x ⇛ var x
  pabs  : ∀ {t t′} → t ⇛ t′ → ƛ t ⇛ ƛ t′
  papp  : ∀ {t t′ u u′} → t ⇛ t′ → u ⇛ u′ → t · u ⇛ t′ · u′
  pbeta : ∀ {t t′ u u′} → t ⇛ t′ → u ⇛ u′ → (ƛ t) · u ⇛ t′ [ u′ ]

par-refl : ∀ t → t ⇛ t
par-refl (var x) = pvar
par-refl (ƛ t)   = pabs (par-refl t)
par-refl (t · u) = papp (par-refl t) (par-refl u)

-- It lies between one step and many.
step-par : ∀ {t u} → t ⟶ u → t ⇛ u
step-par β        = pbeta (par-refl _) (par-refl _)
step-par (lam p)  = pabs (step-par p)
step-par (appˡ p) = papp (step-par p) (par-refl _)
step-par (appʳ p) = papp (par-refl _) (step-par p)

par-steps : ∀ {t u} → t ⇛ u → t ⟶* u
par-steps pvar        = done
par-steps (pabs p)    = lam* (par-steps p)
par-steps (papp p q)  = app* (par-steps p) (par-steps q)
par-steps (pbeta p q) = app* (lam* (par-steps p)) (par-steps q) ++ (β ∷ done)

≡-par : ∀ {t u v} → t ⇛ u → u ≡ v → t ⇛ v
≡-par p refl = p

par-rename : ∀ ρ {t t′} → t ⇛ t′ → rename ρ t ⇛ rename ρ t′
par-rename ρ pvar        = pvar
par-rename ρ (pabs p)    = pabs (par-rename (ext ρ) p)
par-rename ρ (papp p q)  = papp (par-rename ρ p) (par-rename ρ q)
par-rename ρ (pbeta {t′ = t′} {u′ = u′} p q) =
  ≡-par (pbeta (par-rename (ext ρ) p) (par-rename ρ q)) (sym (rename-[] ρ t′ u′))

par-subst : ∀ {σ τ} → (∀ x → σ x ⇛ τ x) → ∀ {t t′} → t ⇛ t′ → subst σ t ⇛ subst τ t′
par-subst s pvar        = s _
par-subst s (pabs p)    = pabs (par-subst exts-par p)
  where
  exts-par : ∀ x → exts _ x ⇛ exts _ x
  exts-par zero    = pvar
  exts-par (suc x) = par-rename suc (s x)
par-subst s (papp p q)  = papp (par-subst s p) (par-subst s q)
par-subst {τ = τ} s (pbeta {t′ = t′} {u′ = u′} p q) =
  ≡-par (pbeta (par-subst exts-par p) (par-subst s q)) (sym (subst-[] τ t′ u′))
  where
  exts-par : ∀ x → exts _ x ⇛ exts _ x
  exts-par zero    = pvar
  exts-par (suc x) = par-rename suc (s x)

par-[] : ∀ {t t′ u u′} → t ⇛ t′ → u ⇛ u′ → t [ u ] ⇛ t′ [ u′ ]
par-[] p q = par-subst (λ { zero → q ; (suc x) → pvar }) p

------------------------------------------------------------------------
-- Takahashi's complete development contracts every visible redex

cd : Term → Term
cd (var x)         = var x
cd (ƛ t)           = ƛ cd t
cd (var x · u)     = var x · cd u
cd ((ƛ t) · u)     = cd t [ cd u ]
cd ((t · t′) · u)  = cd (t · t′) · cd u

-- Every parallel step can be completed to the complete development.
triangle : ∀ {t u} → t ⇛ u → u ⇛ cd t
triangle pvar                  = pvar
triangle (pabs p)              = pabs (triangle p)
triangle (papp pvar q)         = papp pvar (triangle q)
triangle (papp (pabs p) q)     = pbeta (triangle p) (triangle q)
triangle (papp (papp p p′) q)  = papp (triangle (papp p p′)) (triangle q)
triangle (papp (pbeta p p′) q) = papp (triangle (pbeta p p′)) (triangle q)
triangle (pbeta p q)           = par-[] (triangle p) (triangle q)

------------------------------------------------------------------------
-- Confluence

data _⇛*_ : Term → Term → Set where
  done : ∀ {t} → t ⇛* t
  _∷_  : ∀ {t u v} → t ⇛ u → u ⇛* v → t ⇛* v

Joinable : (Term → Term → Set) → (Term → Term → Set) → Term → Term → Set
Joinable R S u v = Σ Term λ w → R u w × S v w

diamond : ∀ {t u v} → t ⇛ u → t ⇛ v → Joinable _⇛_ _⇛_ u v
diamond {t} p q = cd t , triangle p , triangle q

strip : ∀ {t u v} → t ⇛ u → t ⇛* v → Joinable _⇛*_ _⇛_ u v
strip p done     = _ , done , p
strip p (q ∷ qs) with strip (triangle q) qs
... | w , cd⇛*w , v⇛w = w , (triangle p ∷ cd⇛*w) , v⇛w

par-confluence : ∀ {t u v} → t ⇛* u → t ⇛* v → Joinable _⇛*_ _⇛*_ u v
par-confluence done     qs = _ , qs , done
par-confluence (p ∷ ps) qs with strip p qs
... | w₁ , u₁⇛*w₁ , v⇛w₁ with par-confluence ps u₁⇛*w₁
...   | w , u⇛*w , w₁⇛*w = w , u⇛*w , (v⇛w₁ ∷ w₁⇛*w)

steps-pars : ∀ {t u} → t ⟶* u → t ⇛* u
steps-pars done     = done
steps-pars (p ∷ ps) = step-par p ∷ steps-pars ps

pars-steps : ∀ {t u} → t ⇛* u → t ⟶* u
pars-steps done     = done
pars-steps (p ∷ ps) = par-steps p ++ pars-steps ps

-- The Church–Rosser theorem: diverging reductions can always be joined.
church-rosser : ∀ {t u v} → t ⟶* u → t ⟶* v → Joinable _⟶*_ _⟶*_ u v
church-rosser p q with par-confluence (steps-pars p) (steps-pars q)
... | w , u⇛*w , v⇛*w = w , pars-steps u⇛*w , pars-steps v⇛*w

-- So a term has at most one normal form.
Normal : Term → Set
Normal t = ∀ {u} → t ⟶ u → ⊥

normal-stays : ∀ {n w} → Normal n → n ⟶* w → n ≡ w
normal-stays nf done     = refl
normal-stays nf (p ∷ ps) with nf p
... | ()

unique-normal-form : ∀ {t n m} → t ⟶* n → t ⟶* m → Normal n → Normal m → n ≡ m
unique-normal-form p q nf-n nf-m with church-rosser p q
... | w , n⟶*w , m⟶*w = trans (normal-stays nf-n n⟶*w) (sym (normal-stays nf-m m⟶*w))

------------------------------------------------------------------------
-- A normal-order normaliser that records its derivation

infix 2 _by_ _via_
record Step (t : Term) : Set where
  constructor _by_
  field
    next  : Term
    proof : t ⟶ next

-- Contract the leftmost-outermost redex, if there is one.
step : (t : Term) → Maybe (Step t)
step (var n)          = nothing
step (ƛ t) with step t
... | just (u by p)   = just (ƛ u by lam p)
... | nothing         = nothing
step ((ƛ t) · u)      = just (t [ u ] by β)
step (var n · u) with step u
... | just (v by p)   = just (var n · v by appʳ p)
... | nothing         = nothing
step ((t · t′) · u) with step (t · t′)
... | just (v by p)   = just (v · u by appˡ p)
... | nothing with step u
...   | just (v by p) = just ((t · t′) · v by appʳ p)
...   | nothing       = nothing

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

------------------------------------------------------------------------
-- Church numerals: n is λf. λx. fⁿ x

one two : Term
one = ƛ ƛ var 1 · var 0
two = ƛ ƛ var 1 · (var 1 · var 0)

plus : Term
plus = ƛ ƛ ƛ ƛ var 3 · var 1 · (var 2 · var 1 · var 0)

-- One plus one reduces to two; the derivation is computed, then checked.
one+one : plus · one · one ⟶* two
one+one = Reduces.steps (normalise 10 (plus · one · one))

two-normal : Normal two
two-normal (lam (lam (appʳ (appʳ ()))))
two-normal (lam (lam (appʳ (appˡ ()))))
two-normal (lam (lam (appˡ ())))

-- Whatever order of reduction is chosen, plus 1 1 can only end at two.
only-two : ∀ {n} → plus · one · one ⟶* n → Normal n → n ≡ two
only-two p nf = unique-normal-form p one+one nf two-normal

-- Ω reduces to itself in one β-step, so it has no normal form.
Ω : Term
Ω = (ƛ var 0 · var 0) · (ƛ var 0 · var 0)

Ω-loops : Ω ⟶ Ω
Ω-loops = β
