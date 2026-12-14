module Example where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Agda.Builtin.Equality using (_≡_; refl)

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
data _⊢_ : Context → Type → Set where
  `_    : ∀ {Γ A} → Γ ∋ A → Γ ⊢ A
  ƛ_    : ∀ {Γ A B} → Γ , A ⊢ B → Γ ⊢ A ⇒ B
  _·_   : ∀ {Γ A B} → Γ ⊢ A ⇒ B → Γ ⊢ A → Γ ⊢ B
  `zero : ∀ {Γ} → Γ ⊢ `ℕ
  `suc  : ∀ {Γ} → Γ ⊢ `ℕ → Γ ⊢ `ℕ
  -- Primitive recursion: rec z s n applies s to each predecessor and result.
  rec   : ∀ {Γ A} → Γ ⊢ A → Γ ⊢ `ℕ ⇒ A ⇒ A → Γ ⊢ `ℕ → Γ ⊢ A

infix 5 ƛ_

-- Renaming and substitution preserve types by construction: their types
-- say that every variable is sent to a variable or term of the same type.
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

-- The denotation: types are Agda sets, contexts are environments.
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

-- The evaluator is total: Agda accepts it as structurally recursive, so
-- every well-typed term has a value. No fuel and no failure case.
eval : ∀ {Γ A} → Γ ⊢ A → Env Γ → ⟦ A ⟧ᵀ
eval (` x)       γ = lookup γ x
eval (ƛ t)       γ = λ v → eval t (γ ∷ v)
eval (t · u)     γ = eval t γ (eval u γ)
eval `zero       γ = zero
eval (`suc t)    γ = suc (eval t γ)
eval (rec z s n) γ = iterate (eval z γ) (eval s γ) (eval n γ)

run : ∀ {A} → ∅ ⊢ A → ⟦ A ⟧ᵀ
run t = eval t []

-- Programs. Addition and multiplication by primitive recursion.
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

cong : ∀ {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

-- The denotations agree with Agda's own operations, for all arguments.
plus-meaning : ∀ m n → run plus m n ≡ m + n
plus-meaning zero    n = refl
plus-meaning (suc m) n = cong suc (plus-meaning m n)

-- A β-redex and its contractum denote the same value on this instance.
β-example : run ((ƛ plus · ` here · ` here) · num 21)
          ≡ run ((plus · ` here · ` here) [ num 21 ])
β-example = refl
