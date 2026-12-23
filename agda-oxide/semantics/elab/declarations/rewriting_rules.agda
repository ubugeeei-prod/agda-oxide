{-# OPTIONS --safe --without-K #-}

module rewriting_rules where

open import Agda.Builtin.Nat renaming (Nat to ℕ) using ()
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)

-- A rule's left-hand side applies a symbol to terms over the variables that
-- a type [V] numbers. Matching finds a substitution for the variables that
-- the arguments mention.

data Term (V : Set) : Set where
  var : V → Term V
  app : ℕ → List (Term V) → Term V

data _∈_ {V : Set} (v : V) : Term V → Set
data _∈*_ {V : Set} (v : V) : List (Term V) → Set

data _∈_ {V} v where
  here : v ∈ var v
  argument : ∀ {symbol terms} → v ∈* terms → v ∈ app symbol terms

data _∈*_ {V} v where
  first : ∀ {term terms} → v ∈ term → v ∈* (term ∷ terms)
  later : ∀ {term terms} → v ∈* terms → v ∈* (term ∷ terms)

module _ {V W : Set} where

  mutual
    substitute : (V → Term W) → Term V → Term W
    substitute σ (var v) = σ v
    substitute σ (app symbol terms) = app symbol (substitute* σ terms)

    substitute* : (V → Term W) → List (Term V) → List (Term W)
    substitute* σ [] = []
    substitute* σ (term ∷ terms) = substitute σ term ∷ substitute* σ terms

  arguments : Term W → List (Term W)
  arguments (var _) = []
  arguments (app _ terms) = terms

  cong : ∀ {A B : Set} (f : A → B) {x y} → x ≡ y → f x ≡ f y
  cong f refl = refl

  head : Term W → List (Term W) → Term W
  head default [] = default
  head default (term ∷ _) = term

  tail : List (Term W) → List (Term W)
  tail [] = []
  tail (_ ∷ terms) = terms

  -- An instance of a left-hand side determines every variable that it binds.
  mutual
    determined : ∀ (σ τ : V → Term W) {v} term → v ∈ term →
      substitute σ term ≡ substitute τ term → σ v ≡ τ v
    determined σ τ (var _) here same = same
    determined σ τ (app _ terms) (argument bound) same =
      determined* σ τ terms bound (cong arguments same)

    determined* : ∀ (σ τ : V → Term W) {v} terms → v ∈* terms →
      substitute* σ terms ≡ substitute* τ terms → σ v ≡ τ v
    determined* σ τ (term ∷ terms) (first bound) same =
      determined σ τ term bound (cong (head (substitute σ term)) same)
    determined* σ τ (term ∷ terms) (later bound) same =
      determined* σ τ terms bound (cong tail same)

  Binds : (lhs rhs : Term V) → Set
  Binds lhs rhs = ∀ v → v ∈ rhs → v ∈ lhs

  cong₂ : ∀ {A B C : Set} (f : A → B → C) {x y u v} →
    x ≡ y → u ≡ v → f x u ≡ f y v
  cong₂ f refl refl = refl

  mutual
    agree : ∀ (σ τ : V → Term W) term → (∀ v → v ∈ term → σ v ≡ τ v) →
      substitute σ term ≡ substitute τ term
    agree σ τ (var v) same = same v here
    agree σ τ (app symbol terms) same =
      cong (app symbol) (agree* σ τ terms (λ v bound → same v (argument bound)))

    agree* : ∀ (σ τ : V → Term W) terms → (∀ v → v ∈* terms → σ v ≡ τ v) →
      substitute* σ terms ≡ substitute* τ terms
    agree* σ τ [] same = refl
    agree* σ τ (term ∷ terms) same =
      cong₂ _∷_ (agree σ τ term (λ v bound → same v (first bound)))
        (agree* σ τ terms (λ v bound → same v (later bound)))

  -- When the left-hand side binds the variables of the right-hand side, a
  -- term has one reduct by the rule.
  one-reduct : ∀ (lhs rhs : Term V) → Binds lhs rhs → ∀ σ τ →
    substitute σ lhs ≡ substitute τ lhs → substitute σ rhs ≡ substitute τ rhs
  one-reduct lhs rhs binds σ τ same =
    agree σ τ rhs (λ v bound → determined σ τ lhs (binds v bound) same)

-- Legal heads, constructor parameters, and stuck left-hand sides are covered
-- by the executable cases.
