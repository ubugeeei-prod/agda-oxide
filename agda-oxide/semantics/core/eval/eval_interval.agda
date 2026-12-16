{-# OPTIONS --safe --without-K #-}

module eval_interval where

open import Agda.Builtin.Nat using (zero; suc; _+_; _-_) renaming (Nat to ℕ)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Bool using (Bool; true; false)
open import eval_bounds using (sym)

------------------------------------------------------------------------
-- The interval operations reduce at endpoints without changing values

-- `interval_connection` and `interval_negation` mirror upstream's
-- primIMin', primIMax', and primINeg'. A connection returns its absorbing
-- element, or its other operand, when one operand is an endpoint; the
-- left operand is looked at first. Negation swaps i0 and i1, cancels a
-- double negation, and moves inwards through ∧ and ∨ by De Morgan's laws.
-- Anything else stays an application.
--
-- The model reads expressions in the four-element De Morgan algebra `M`
-- (0 < a, b < 1, ~a = a, ~b = b), which generates the variety of De Morgan
-- algebras (Kalman, 1958; cited, not proved), as in `IntervalConversion`
-- of `unify.agda`. The section proves:
--
-- * `min-sound`, `max-sound`, `negate-sound`: each reduction step has the
--   value of the operation it replaces, under every valuation. So the
--   reductions preserve the denotation in the free De Morgan algebra.
-- * `no-endpoint`: an expression without i0 or i1 has the value a when
--   every atom has the value a, so no valuation-independent equation makes
--   it i0 or i1. The value a plays the role of ½ in the three-element
--   Kleene algebra.
--
-- The model omits metavariables, blocking, and how arguments are forced.
-- It is a specification of the reductions, not a refinement proof of
-- `eval.ml`.
module IntervalReductions where
  trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
  trans refl q = q

  infixr 4 _,_
  record _×_ (A B : Set) : Set where
    constructor _,_
    field
      fst : A
      snd : B

  infixr 6 _&&_
  infixr 5 _||_

  _&&_ : Bool → Bool → Bool
  true && b = b
  false && _ = false

  _||_ : Bool → Bool → Bool
  true || _ = true
  false || b = b

  not : Bool → Bool
  not true = false
  not false = true

  -- The four-element De Morgan algebra.
  data M : Set where
    o a b l : M

  infixr 6 _⊓ᵐ_
  infixr 5 _⊔ᵐ_

  _⊓ᵐ_ : M → M → M
  o ⊓ᵐ _ = o
  l ⊓ᵐ y = y
  a ⊓ᵐ o = o
  a ⊓ᵐ a = a
  a ⊓ᵐ b = o
  a ⊓ᵐ l = a
  b ⊓ᵐ o = o
  b ⊓ᵐ a = o
  b ⊓ᵐ b = b
  b ⊓ᵐ l = b

  _⊔ᵐ_ : M → M → M
  o ⊔ᵐ y = y
  l ⊔ᵐ _ = l
  a ⊔ᵐ o = a
  a ⊔ᵐ a = a
  a ⊔ᵐ b = l
  a ⊔ᵐ l = l
  b ⊔ᵐ o = b
  b ⊔ᵐ a = l
  b ⊔ᵐ b = b
  b ⊔ᵐ l = l

  ¬ᵐ : M → M
  ¬ᵐ o = l
  ¬ᵐ a = a
  ¬ᵐ b = b
  ¬ᵐ l = o

  eqM : M → M → Bool
  eqM o o = true
  eqM a a = true
  eqM b b = true
  eqM l l = true
  eqM _ _ = false

  eqM-sound : ∀ x y → eqM x y ≡ true → x ≡ y
  eqM-sound o o _ = refl
  eqM-sound a a _ = refl
  eqM-sound b b _ = refl
  eqM-sound l l _ = refl
  eqM-sound o a ()
  eqM-sound o b ()
  eqM-sound o l ()
  eqM-sound a o ()
  eqM-sound a b ()
  eqM-sound a l ()
  eqM-sound b o ()
  eqM-sound b a ()
  eqM-sound b l ()
  eqM-sound l o ()
  eqM-sound l a ()
  eqM-sound l b ()

  -- Laws of M, checked over all of its elements.
  every : (M → Bool) → Bool
  every p = p o && p a && p b && p l

  &&-left : ∀ {x y} → (x && y) ≡ true → x ≡ true
  &&-left {true} _ = refl
  &&-left {false} ()

  &&-right : ∀ {x y} → (x && y) ≡ true → y ≡ true
  &&-right {true} p = p
  &&-right {false} ()

  every-sound : ∀ p → every p ≡ true → ∀ x → p x ≡ true
  every-sound p e o = &&-left e
  every-sound p e a = &&-left (&&-right {p o} e)
  every-sound p e b = &&-left (&&-right {p a} (&&-right {p o} e))
  every-sound p e l = &&-right {p b} (&&-right {p a} (&&-right {p o} e))

  law1 : ∀ (f g : M → M) → every (λ x → eqM (f x) (g x)) ≡ true → ∀ x → f x ≡ g x
  law1 f g e x = eqM-sound (f x) (g x) (every-sound (λ x → eqM (f x) (g x)) e x)

  law2 : ∀ (f g : M → M → M) → every (λ x → every (λ y → eqM (f x y) (g x y))) ≡ true →
    ∀ x y → f x y ≡ g x y
  law2 f g e x y =
    eqM-sound (f x y) (g x y)
      (every-sound (λ y → eqM (f x y) (g x y))
        (every-sound (λ x → every (λ y → eqM (f x y) (g x y))) e x) y)

  law3 : ∀ (f g : M → M → M → M) →
    every (λ x → every (λ y → every (λ z → eqM (f x y z) (g x y z)))) ≡ true →
    ∀ x y z → f x y z ≡ g x y z
  law3 f g e x y z =
    eqM-sound (f x y z) (g x y z)
      (every-sound (λ z → eqM (f x y z) (g x y z))
        (every-sound (λ y → every (λ z → eqM (f x y z) (g x y z)))
          (every-sound (λ x → every (λ y → every (λ z → eqM (f x y z) (g x y z)))) e x)
          y)
        z)

  ⊓ᵐ-assoc : ∀ x y z → (x ⊓ᵐ y) ⊓ᵐ z ≡ x ⊓ᵐ (y ⊓ᵐ z)
  ⊓ᵐ-assoc = law3 (λ x y z → (x ⊓ᵐ y) ⊓ᵐ z) (λ x y z → x ⊓ᵐ (y ⊓ᵐ z)) refl

  ⊔ᵐ-assoc : ∀ x y z → (x ⊔ᵐ y) ⊔ᵐ z ≡ x ⊔ᵐ (y ⊔ᵐ z)
  ⊔ᵐ-assoc = law3 (λ x y z → (x ⊔ᵐ y) ⊔ᵐ z) (λ x y z → x ⊔ᵐ (y ⊔ᵐ z)) refl

  ⊓ᵐ-distrib-left : ∀ x y z → x ⊓ᵐ (y ⊔ᵐ z) ≡ (x ⊓ᵐ y) ⊔ᵐ (x ⊓ᵐ z)
  ⊓ᵐ-distrib-left = law3 (λ x y z → x ⊓ᵐ (y ⊔ᵐ z)) (λ x y z → (x ⊓ᵐ y) ⊔ᵐ (x ⊓ᵐ z)) refl

  ⊓ᵐ-distrib-right : ∀ x y z → (y ⊔ᵐ z) ⊓ᵐ x ≡ (y ⊓ᵐ x) ⊔ᵐ (z ⊓ᵐ x)
  ⊓ᵐ-distrib-right = law3 (λ x y z → (y ⊔ᵐ z) ⊓ᵐ x) (λ x y z → (y ⊓ᵐ x) ⊔ᵐ (z ⊓ᵐ x)) refl

  ⊓ᵐ-unit : ∀ x → x ⊓ᵐ l ≡ x
  ⊓ᵐ-unit = law1 (λ x → x ⊓ᵐ l) (λ x → x) refl

  ⊔ᵐ-unit : ∀ x → x ⊔ᵐ o ≡ x
  ⊔ᵐ-unit = law1 (λ x → x ⊔ᵐ o) (λ x → x) refl

  ⊓ᵐ-zero : ∀ x → x ⊓ᵐ o ≡ o
  ⊓ᵐ-zero = law1 (λ x → x ⊓ᵐ o) (λ _ → o) refl

  ¬-⊓ᵐ : ∀ x y → ¬ᵐ (x ⊓ᵐ y) ≡ ¬ᵐ x ⊔ᵐ ¬ᵐ y
  ¬-⊓ᵐ = law2 (λ x y → ¬ᵐ (x ⊓ᵐ y)) (λ x y → ¬ᵐ x ⊔ᵐ ¬ᵐ y) refl

  ¬-⊔ᵐ : ∀ x y → ¬ᵐ (x ⊔ᵐ y) ≡ ¬ᵐ x ⊓ᵐ ¬ᵐ y
  ¬-⊔ᵐ = law2 (λ x y → ¬ᵐ (x ⊔ᵐ y)) (λ x y → ¬ᵐ x ⊓ᵐ ¬ᵐ y) refl

  ¬-¬ : ∀ x → ¬ᵐ (¬ᵐ x) ≡ x
  ¬-¬ = law1 (λ x → ¬ᵐ (¬ᵐ x)) (λ x → x) refl

  ⊔ᵐ-zero : ∀ x → x ⊔ᵐ l ≡ l
  ⊔ᵐ-zero = law1 (λ x → x ⊔ᵐ l) (λ _ → l) refl

  infixr 6 _∧_
  infixr 5 _∨_

  data I : Set where
    i0 i1 : I
    atom : ℕ → I
    _∧_ _∨_ : I → I → I
    ~_ : I → I

  ⟦_⟧ : I → (ℕ → M) → M
  ⟦ i0 ⟧ ρ = o
  ⟦ i1 ⟧ ρ = l
  ⟦ atom x ⟧ ρ = ρ x
  ⟦ e ∧ f ⟧ ρ = ⟦ e ⟧ ρ ⊓ᵐ ⟦ f ⟧ ρ
  ⟦ e ∨ f ⟧ ρ = ⟦ e ⟧ ρ ⊔ᵐ ⟦ f ⟧ ρ
  ⟦ ~ e ⟧ ρ = ¬ᵐ (⟦ e ⟧ ρ)

  -- primIMin: the unit is i1 and the absorbing element i0.
  min-right : I → I → I
  min-right e i0 = i0
  min-right e i1 = e
  min-right e (atom y) = e ∧ atom y
  min-right e (f ∧ g) = e ∧ (f ∧ g)
  min-right e (f ∨ g) = e ∧ (f ∨ g)
  min-right e (~ f) = e ∧ ~ f

  min-step : I → I → I
  min-step i0 f = i0
  min-step i1 f = f
  min-step (atom x) f = min-right (atom x) f
  min-step (e ∧ e′) f = min-right (e ∧ e′) f
  min-step (e ∨ e′) f = min-right (e ∨ e′) f
  min-step (~ e) f = min-right (~ e) f

  -- primIMax: the unit is i0 and the absorbing element i1.
  max-right : I → I → I
  max-right e i0 = e
  max-right e i1 = i1
  max-right e (atom y) = e ∨ atom y
  max-right e (f ∧ g) = e ∨ (f ∧ g)
  max-right e (f ∨ g) = e ∨ (f ∨ g)
  max-right e (~ f) = e ∨ ~ f

  max-step : I → I → I
  max-step i0 f = f
  max-step i1 f = i1
  max-step (atom x) f = max-right (atom x) f
  max-step (e ∧ e′) f = max-right (e ∧ e′) f
  max-step (e ∨ e′) f = max-right (e ∨ e′) f
  max-step (~ e) f = max-right (~ e) f

  -- primINeg.
  negate : I → I
  negate i0 = i1
  negate i1 = i0
  negate (atom x) = ~ atom x
  negate (e ∧ f) = ~ e ∨ ~ f
  negate (e ∨ f) = ~ e ∧ ~ f
  negate (~ e) = e

  min-right-sound : ∀ e f ρ → ⟦ min-right e f ⟧ ρ ≡ ⟦ e ⟧ ρ ⊓ᵐ ⟦ f ⟧ ρ
  min-right-sound e i0 ρ = sym (⊓ᵐ-zero (⟦ e ⟧ ρ))
  min-right-sound e i1 ρ = sym (⊓ᵐ-unit (⟦ e ⟧ ρ))
  min-right-sound e (atom y) ρ = refl
  min-right-sound e (f ∧ g) ρ = refl
  min-right-sound e (f ∨ g) ρ = refl
  min-right-sound e (~ f) ρ = refl

  min-sound : ∀ e f ρ → ⟦ min-step e f ⟧ ρ ≡ ⟦ e ⟧ ρ ⊓ᵐ ⟦ f ⟧ ρ
  min-sound i0 f ρ = refl
  min-sound i1 f ρ = refl
  min-sound (atom x) f ρ = min-right-sound (atom x) f ρ
  min-sound (e ∧ e′) f ρ = min-right-sound (e ∧ e′) f ρ
  min-sound (e ∨ e′) f ρ = min-right-sound (e ∨ e′) f ρ
  min-sound (~ e) f ρ = min-right-sound (~ e) f ρ

  max-right-sound : ∀ e f ρ → ⟦ max-right e f ⟧ ρ ≡ ⟦ e ⟧ ρ ⊔ᵐ ⟦ f ⟧ ρ
  max-right-sound e i0 ρ = sym (⊔ᵐ-unit (⟦ e ⟧ ρ))
  max-right-sound e i1 ρ = sym (⊔ᵐ-zero (⟦ e ⟧ ρ))
  max-right-sound e (atom y) ρ = refl
  max-right-sound e (f ∧ g) ρ = refl
  max-right-sound e (f ∨ g) ρ = refl
  max-right-sound e (~ f) ρ = refl

  max-sound : ∀ e f ρ → ⟦ max-step e f ⟧ ρ ≡ ⟦ e ⟧ ρ ⊔ᵐ ⟦ f ⟧ ρ
  max-sound i0 f ρ = refl
  max-sound i1 f ρ = refl
  max-sound (atom x) f ρ = max-right-sound (atom x) f ρ
  max-sound (e ∧ e′) f ρ = max-right-sound (e ∧ e′) f ρ
  max-sound (e ∨ e′) f ρ = max-right-sound (e ∨ e′) f ρ
  max-sound (~ e) f ρ = max-right-sound (~ e) f ρ

  negate-sound : ∀ e ρ → ⟦ negate e ⟧ ρ ≡ ¬ᵐ (⟦ e ⟧ ρ)
  negate-sound i0 ρ = refl
  negate-sound i1 ρ = refl
  negate-sound (atom x) ρ = refl
  negate-sound (e ∧ f) ρ = sym (¬-⊓ᵐ (⟦ e ⟧ ρ) (⟦ f ⟧ ρ))
  negate-sound (e ∨ f) ρ = sym (¬-⊔ᵐ (⟦ e ⟧ ρ) (⟦ f ⟧ ρ))
  negate-sound (~ e) ρ = sym (¬-¬ (⟦ e ⟧ ρ))

  -- Without endpoint constants an expression is never i0 or i1.
  data Free : I → Set where
    free-atom : ∀ {x} → Free (atom x)
    free-∧ : ∀ {e f} → Free e → Free f → Free (e ∧ f)
    free-∨ : ∀ {e f} → Free e → Free f → Free (e ∨ f)
    free-~ : ∀ {e} → Free e → Free (~ e)

  halfway : ℕ → M
  halfway _ = a

  stays-halfway : ∀ {e} → Free e → ⟦ e ⟧ halfway ≡ a
  stays-halfway free-atom = refl
  stays-halfway (free-∧ p q) rewrite stays-halfway p | stays-halfway q = refl
  stays-halfway (free-∨ p q) rewrite stays-halfway p | stays-halfway q = refl
  stays-halfway (free-~ p) rewrite stays-halfway p = refl

  data Empty : Set where

  a-not-o : a ≡ o → Empty
  a-not-o ()

  a-not-l : a ≡ l → Empty
  a-not-l ()

  no-endpoint : ∀ {e} → Free e →
    ((∀ ρ → ⟦ e ⟧ ρ ≡ o) → Empty) × ((∀ ρ → ⟦ e ⟧ ρ ≡ l) → Empty)
  no-endpoint p =
    (λ z → a-not-o (trans (sym (stays-halfway p)) (z halfway))) ,
    (λ u → a-not-l (trans (sym (stays-halfway p)) (u halfway)))

  -- Evaluated: i ∧ i1 reduces to i, i ∨ i1 to i1, and ~ (i ∧ j) to ~ i ∨ ~ j.
  _ : min-step (atom 0) i1 ≡ atom 0
  _ = refl

  _ : max-step (atom 0) i1 ≡ i1
  _ = refl

  _ : negate (atom 0 ∧ atom 1) ≡ ~ atom 0 ∨ ~ atom 1
  _ = refl

------------------------------------------------------------------------
-- A retained path call stays under its eliminator in the interior

-- Under call inference, `path_apply` and `eval_path` wrap the value of a
-- retained path call at an interior point together with the eliminator's
-- endpoints. Forcing the wrapper yields the value computed before. A
-- solution that keeps the eliminator selects an endpoint later without
-- reading the path, which agrees with the path because a checked path
-- has the endpoints of its type.
--
-- The model abstracts values and lines. It does not model metavariables,
-- sharing or the step budget, and is not a refinement proof of `eval.ml`.
module RetainedPathApplications (V : Set) where
  data Point : Set where
    i0 i1 : Point
    inner : ℕ → Point

  record Line : Set where
    field
      left right : V
      at : Point → V
      at-i0 : at i0 ≡ left
      at-i1 : at i1 ≡ right

  data Value : Set where
    plain : V → Value
    retained : Line → Point → V → Value

  force : Value → V
  force (plain v) = v
  force (retained _ _ v) = v

  -- The interior value of a retained call keeps its eliminator.
  interior : Line → Point → Value
  interior p i = retained p i (Line.at p i)

  interior-forces : ∀ p i → force (interior p i) ≡ Line.at p i
  interior-forces p i = refl

  -- Rereading the eliminator at a point selects an endpoint first.
  select : Line → Point → V
  select p i0 = Line.left p
  select p i1 = Line.right p
  select p (inner n) = Line.at p (inner n)

  select-sound : ∀ p i → select p i ≡ Line.at p i
  select-sound p i0 = sym (Line.at-i0 p)
  select-sound p i1 = sym (Line.at-i1 p)
  select-sound p (inner n) = refl
