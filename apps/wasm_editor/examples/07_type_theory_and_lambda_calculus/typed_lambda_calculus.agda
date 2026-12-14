module typed_lambda_calculus where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Agda.Builtin.Equality using (_≡_; refl)

cong : ∀ {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

------------------------------------------------------------------------
-- Syntax
--
-- The simply typed λ-calculus with natural numbers, intrinsically typed:
-- a term's type and context are indices, so only well-typed terms exist.

infixr 5 _⇒_
data Type : Set where
  `ℕ  : Type
  _⇒_ : Type → Type → Type

infixl 4 _,_
data Context : Set where
  ∅   : Context
  _,_ : Context → Type → Context

-- Typed de Bruijn variables: a proof that a type occurs in the context.
infix 3 _∋_
data _∋_ : Context → Type → Set where
  here  : ∀ {Γ A} → Γ , A ∋ A
  there : ∀ {Γ A B} → Γ ∋ A → Γ , B ∋ A

infix  3 _⊢_
infixl 7 _·_
infix  5 ƛ_
data _⊢_ : Context → Type → Set where
  `_    : ∀ {Γ A} → Γ ∋ A → Γ ⊢ A
  ƛ_    : ∀ {Γ A B} → Γ , A ⊢ B → Γ ⊢ A ⇒ B
  _·_   : ∀ {Γ A B} → Γ ⊢ A ⇒ B → Γ ⊢ A → Γ ⊢ B
  `zero : ∀ {Γ} → Γ ⊢ `ℕ
  `suc  : ∀ {Γ} → Γ ⊢ `ℕ → Γ ⊢ `ℕ
  -- Primitive recursion: rec z s n applies s to each predecessor and result.
  rec   : ∀ {Γ A} → Γ ⊢ A → Γ ⊢ `ℕ ⇒ A ⇒ A → Γ ⊢ `ℕ → Γ ⊢ A

------------------------------------------------------------------------
-- Renaming and substitution
--
-- Both preserve types by construction: their types say that every
-- variable is sent to a variable or a term of the same type.

Ren Sub : Context → Context → Set
Ren Γ Δ = ∀ {A} → Γ ∋ A → Δ ∋ A
Sub Γ Δ = ∀ {A} → Γ ∋ A → Δ ⊢ A

ext : ∀ {Γ Δ B} → Ren Γ Δ → Ren (Γ , B) (Δ , B)
ext ρ here      = here
ext ρ (there x) = there (ρ x)

rename : ∀ {Γ Δ A} → Ren Γ Δ → Γ ⊢ A → Δ ⊢ A
rename ρ (` x)       = ` ρ x
rename ρ (ƛ t)       = ƛ rename (ext ρ) t
rename ρ (t · u)     = rename ρ t · rename ρ u
rename ρ `zero       = `zero
rename ρ (`suc t)    = `suc (rename ρ t)
rename ρ (rec z s n) = rec (rename ρ z) (rename ρ s) (rename ρ n)

exts : ∀ {Γ Δ B} → Sub Γ Δ → Sub (Γ , B) (Δ , B)
exts σ here      = ` here
exts σ (there x) = rename there (σ x)

subst : ∀ {Γ Δ A} → Sub Γ Δ → Γ ⊢ A → Δ ⊢ A
subst σ (` x)       = σ x
subst σ (ƛ t)       = ƛ subst (exts σ) t
subst σ (t · u)     = subst σ t · subst σ u
subst σ `zero       = `zero
subst σ (`suc t)    = `suc (subst σ t)
subst σ (rec z s n) = rec (subst σ z) (subst σ s) (subst σ n)

-- Substituting for the innermost variable, as a β-step does.
_[_] : ∀ {Γ A B} → Γ , B ⊢ A → Γ ⊢ B → Γ ⊢ A
_[_] {Γ} {A} {B} t u = subst σ t
  where
  σ : Sub (Γ , B) Γ
  σ here      = u
  σ (there x) = ` x

------------------------------------------------------------------------
-- Standard semantics: types are Agda sets, contexts are environments

⟦_⟧ᵀ : Type → Set
⟦ `ℕ    ⟧ᵀ = Nat
⟦ A ⇒ B ⟧ᵀ = ⟦ A ⟧ᵀ → ⟦ B ⟧ᵀ

data Env : Context → Set where
  []  : Env ∅
  _∷_ : ∀ {Γ A} → Env Γ → ⟦ A ⟧ᵀ → Env (Γ , A)

lookup : ∀ {Γ A} → Env Γ → Γ ∋ A → ⟦ A ⟧ᵀ
lookup (γ ∷ v) here      = v
lookup (γ ∷ v) (there x) = lookup γ x

iterate : ∀ {A : Set} → A → (Nat → A → A) → Nat → A
iterate z s zero    = z
iterate z s (suc n) = s n (iterate z s n)

-- Structurally recursive, so every well-typed term has a value.
eval : ∀ {Γ A} → Γ ⊢ A → Env Γ → ⟦ A ⟧ᵀ
eval (` x)       γ = lookup γ x
eval (ƛ t)       γ = λ v → eval t (γ ∷ v)
eval (t · u)     γ = eval t γ (eval u γ)
eval `zero       γ = zero
eval (`suc t)    γ = suc (eval t γ)
eval (rec z s n) γ = iterate (eval z γ) (eval s γ) (eval n γ)

run : ∀ {A} → ∅ ⊢ A → ⟦ A ⟧ᵀ
run t = eval t []

------------------------------------------------------------------------
-- Normal forms
--
-- β-normal, η-long terms: a neutral term is a variable applied to normal
-- arguments (or a recursion stuck on a neutral number), and only numbers
-- may be neutral, so functions are always λ-abstractions.

data Ne (Γ : Context) : Type → Set
data Nf (Γ : Context) : Type → Set

data Ne Γ where
  var : ∀ {A} → Γ ∋ A → Ne Γ A
  app : ∀ {A B} → Ne Γ (A ⇒ B) → Nf Γ A → Ne Γ B
  rec : ∀ {A} → Nf Γ A → Nf Γ (`ℕ ⇒ A ⇒ A) → Ne Γ `ℕ → Ne Γ A

data Nf Γ where
  lam  : ∀ {A B} → Nf (Γ , A) B → Nf Γ (A ⇒ B)
  ne   : Ne Γ `ℕ → Nf Γ `ℕ
  zero : Nf Γ `ℕ
  suc  : Nf Γ `ℕ → Nf Γ `ℕ

renNe : ∀ {Γ Δ A} → Ren Γ Δ → Ne Γ A → Ne Δ A
renNf : ∀ {Γ Δ A} → Ren Γ Δ → Nf Γ A → Nf Δ A

renNe ρ (var x)     = var (ρ x)
renNe ρ (app n v)   = app (renNe ρ n) (renNf ρ v)
renNe ρ (rec z s n) = rec (renNf ρ z) (renNf ρ s) (renNe ρ n)

renNf ρ (lam v)  = lam (renNf (ext ρ) v)
renNf ρ (ne n)   = ne (renNe ρ n)
renNf ρ zero     = zero
renNf ρ (suc v)  = suc (renNf ρ v)

-- Normal forms are terms.
⌜_⌝ⁿᵉ : ∀ {Γ A} → Ne Γ A → Γ ⊢ A
⌜_⌝   : ∀ {Γ A} → Nf Γ A → Γ ⊢ A

⌜ var x ⌝ⁿᵉ     = ` x
⌜ app n v ⌝ⁿᵉ   = ⌜ n ⌝ⁿᵉ · ⌜ v ⌝
⌜ rec z s n ⌝ⁿᵉ = rec ⌜ z ⌝ ⌜ s ⌝ ⌜ n ⌝ⁿᵉ

⌜ lam v ⌝ = ƛ ⌜ v ⌝
⌜ ne n ⌝  = ⌜ n ⌝ⁿᵉ
⌜ zero ⌝  = `zero
⌜ suc v ⌝ = `suc ⌜ v ⌝

numeral : ∀ {Γ} → Nat → Nf Γ `ℕ
numeral zero    = zero
numeral (suc n) = suc (numeral n)

------------------------------------------------------------------------
-- Normalisation by evaluation
--
-- Evaluate into a Kripke model: a function value must work in every
-- extension Δ of its context, so evaluation can go under binders. Numbers
-- are their normal forms. `reflect` turns a neutral term into a value
-- and `reify` reads a value back as a normal form, η-expanding functions.

Sem : Type → Context → Set
Sem `ℕ      Γ = Nf Γ `ℕ
Sem (A ⇒ B) Γ = ∀ Δ → Ren Γ Δ → Sem A Δ → Sem B Δ

wk : ∀ {A Γ Δ} → Ren Γ Δ → Sem A Γ → Sem A Δ
wk {`ℕ}    ρ v = renNf ρ v
wk {A ⇒ B} ρ f = λ Δ ρ′ a → f Δ (λ x → ρ′ (ρ x)) a

reflect : ∀ {A Γ} → Ne Γ A → Sem A Γ
reify   : ∀ {A Γ} → Sem A Γ → Nf Γ A

reflect {`ℕ}    n = ne n
reflect {A ⇒ B} n = λ Δ ρ a → reflect (app (renNe ρ n) (reify a))

reify {`ℕ}    v = v
reify {A ⇒ B} f = lam (reify (f _ there (reflect (var here))))

-- Recursion on a semantic number; it gets stuck only on a neutral.
semRec : ∀ {A Γ} → Sem A Γ → Sem (`ℕ ⇒ A ⇒ A) Γ → Nf Γ `ℕ → Sem A Γ
semRec z s zero    = z
semRec z s (suc n) = s _ (λ x → x) n _ (λ x → x) (semRec z s n)
semRec z s (ne n)  = reflect (rec (reify z) (reify s) n)

SEnv : Context → Context → Set
SEnv Γ Δ = ∀ {A} → Γ ∋ A → Sem A Δ

extend : ∀ {Γ Δ A} → SEnv Γ Δ → Sem A Δ → SEnv (Γ , A) Δ
extend ρ a here      = a
extend ρ a (there x) = ρ x

⟦_⟧ : ∀ {Γ A Δ} → Γ ⊢ A → SEnv Γ Δ → Sem A Δ
⟦ ` x ⟧       ρ = ρ x
⟦ ƛ t ⟧       ρ = λ Δ σ a → ⟦ t ⟧ (extend (λ x → wk σ (ρ x)) a)
⟦ t · u ⟧     ρ = ⟦ t ⟧ ρ _ (λ x → x) (⟦ u ⟧ ρ)
⟦ `zero ⟧     ρ = zero
⟦ `suc t ⟧    ρ = suc (⟦ t ⟧ ρ)
⟦ rec z s n ⟧ ρ = semRec (⟦ z ⟧ ρ) (⟦ s ⟧ ρ) (⟦ n ⟧ ρ)

-- The normaliser is total by construction: no fuel, no failure.
nf : ∀ {Γ A} → Γ ⊢ A → Nf Γ A
nf t = reify (⟦ t ⟧ λ x → reflect (var x))

------------------------------------------------------------------------
-- Adequacy: normalisation agrees with the standard semantics
--
-- A logical relation links model values with Agda values: a number value
-- is the numeral of the Agda number, and related functions send related
-- arguments, in every extension of the context, to related results.

R : ∀ A {Γ} → Sem A Γ → ⟦ A ⟧ᵀ → Set
R `ℕ      v n = v ≡ numeral n
R (A ⇒ B) f g = ∀ {Δ} (ρ : Ren _ Δ) {a b} → R A a b → R B (f Δ ρ a) (g b)

renNf-numeral : ∀ {Γ Δ} (ρ : Ren Γ Δ) n → renNf ρ (numeral n) ≡ numeral n
renNf-numeral ρ zero    = refl
renNf-numeral ρ (suc n) = cong suc (renNf-numeral ρ n)

-- The relation survives renaming of the context.
R-wk : ∀ A {Γ Δ} (ρ : Ren Γ Δ) {a b} → R A a b → R A (wk ρ a) b
R-wk `ℕ      ρ refl = renNf-numeral ρ _
R-wk (A ⇒ B) ρ r    = λ ρ′ → r (λ x → ρ′ (ρ x))

R-rec : ∀ {A Γ} {z : Sem A Γ} {s : Sem (`ℕ ⇒ A ⇒ A) Γ} {z′ : ⟦ A ⟧ᵀ} {s′ : Nat → ⟦ A ⟧ᵀ → ⟦ A ⟧ᵀ} →
        R A z z′ → R (`ℕ ⇒ A ⇒ A) s s′ →
        ∀ n → R A (semRec z s (numeral n)) (iterate z′ s′ n)
R-rec rz rs zero    = rz
R-rec rz rs (suc n) = rs (λ x → x) refl (λ x → x) (R-rec rz rs n)

-- The fundamental lemma: related environments give related values.
fundamental : ∀ {Γ A Δ} (t : Γ ⊢ A) {ρ : SEnv Γ Δ} {γ : Env Γ} →
              (∀ {B} (x : Γ ∋ B) → R B (ρ x) (lookup γ x)) →
              R A (⟦ t ⟧ ρ) (eval t γ)
fundamental (` x)   rρ = rρ x
fundamental (ƛ t) {ρ} {γ} rρ = λ σ ra → fundamental t λ
  { here      → ra
  ; (there x) → R-wk _ σ (rρ x) }
fundamental (t · u) rρ = fundamental t rρ (λ x → x) (fundamental u rρ)
fundamental `zero   rρ = refl
fundamental (`suc t) rρ = cong suc (fundamental t rρ)
fundamental (rec z s n) {ρ} {γ} rρ with ⟦ n ⟧ ρ | fundamental n rρ
... | _ | refl = R-rec (fundamental z rρ) (fundamental s rρ) (eval n γ)

-- Every closed program of type ℕ normalises to the numeral of its value.
adequacy : (t : ∅ ⊢ `ℕ) → nf t ≡ numeral (run t)
adequacy t = fundamental t λ ()

------------------------------------------------------------------------
-- Canonicity, independently: there are no closed neutral terms

data ⊥ : Set where

no-closed-neutral : ∀ {A} → Ne ∅ A → ⊥
no-closed-neutral (var ())
no-closed-neutral (app n v)   = no-closed-neutral n
no-closed-neutral (rec z s n) = no-closed-neutral n

------------------------------------------------------------------------
-- Programs

num : ∀ {Γ} → Nat → Γ ⊢ `ℕ
num zero    = `zero
num (suc n) = `suc (num n)

plus : ∀ {Γ} → Γ ⊢ `ℕ ⇒ `ℕ ⇒ `ℕ
plus = ƛ ƛ rec (` here) (ƛ ƛ `suc (` here)) (` there here)

times : ∀ {Γ} → Γ ⊢ `ℕ ⇒ `ℕ ⇒ `ℕ
times = ƛ ƛ rec `zero (ƛ ƛ plus · ` there (there here) · ` here) (` there here)

twice : ∀ {Γ A} → Γ ⊢ (A ⇒ A) ⇒ A ⇒ A
twice = ƛ ƛ ` there here · (` there here · ` here)

five : run (plus · num 2 · num 3) ≡ 5
five = refl

six : run (times · num 2 · num 3) ≡ 6
six = refl

four : run (twice · twice · (ƛ `suc (` here)) · `zero) ≡ 4
four = refl

-- The denotation of plus is Agda's addition, for all arguments.
plus-meaning : ∀ m n → run plus m n ≡ m + n
plus-meaning zero    n = refl
plus-meaning (suc m) n = cong suc (plus-meaning m n)

-- Normal forms of closed programs.
nf-six : nf {∅} (times · num 2 · num 3) ≡ numeral 6
nf-six = refl

-- Under a binder, recursion on the variable stays stuck, and the rest of
-- the program is still computed.
nf-open : nf {∅} (ƛ plus · (plus · num 1 · num 1) · ` here)
        ≡ lam (suc (suc (ne (var here))))
nf-open = refl

-- Read-back η-expands: the identity on functions becomes λ f. λ x. f x.
nf-η : nf {∅} {(`ℕ ⇒ `ℕ) ⇒ `ℕ ⇒ `ℕ} (ƛ ` here)
     ≡ lam (lam (ne (app (var (there here)) (ne (var here)))))
nf-η = refl

-- `twice twice` is normalised under both binders: f is applied four times.
f′ : Ne (∅ , `ℕ ⇒ `ℕ , `ℕ) (`ℕ ⇒ `ℕ)
f′ = var (there here)

nf-twice-twice : nf {∅} {(`ℕ ⇒ `ℕ) ⇒ `ℕ ⇒ `ℕ} (twice · twice)
               ≡ lam (lam (ne (app f′ (ne (app f′ (ne (app f′ (ne (app f′ (ne (var here)))))))))))
nf-twice-twice = refl
