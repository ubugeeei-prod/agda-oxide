module linear_regression where

open import Agda.Builtin.Nat using (Nat; zero; suc) renaming (_+_ to _+ℕ_; _*_ to _*ℕ_)
open import Agda.Builtin.Int using (Int; pos; negsuc)
open import Agda.Builtin.Bool using (Bool; true)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Float using (Float; primFloatPlus; primFloatMinus; primFloatTimes; primFloatDiv; primFloatLess)

-- Simple linear regression, y ≈ a + b·x, fitted by least squares.
--
-- Proved, for every data set over every commutative ring: the closed-form
-- coefficients, scaled by the determinant D = n·Σx² − (Σx)², satisfy both
-- normal equations, Σ rᵢ = 0 and Σ xᵢ·rᵢ = 0, where rᵢ = D·yᵢ − a′ − b′·xᵢ is
-- the scaled residual. These are the two partial derivatives of the squared
-- loss, so the fitted line is a stationary point of the loss whenever D is
-- invertible. That the stationary point is the minimum (by convexity) is not
-- proved here.
--
-- Computed, not proved: the same identities on concrete integer data, and
-- the coefficients and a few steps of gradient descent in floating point.

infixr 2 _≡⟨_⟩_
infix  3 _∎

_≡⟨_⟩_ : ∀ {A : Set} (x : A) {y z : A} → x ≡ y → y ≡ z → x ≡ z
x ≡⟨ refl ⟩ q = q

_∎ : ∀ {A : Set} (x : A) → x ≡ x
x ∎ = refl

sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

cong : ∀ {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

cong₂ : ∀ {A B C : Set} (f : A → B → C) {x y u v} → x ≡ y → u ≡ v → f x u ≡ f y v
cong₂ f refl refl = refl

------------------------------------------------------------------------
-- Ring operations and the laws of a commutative ring

record Ops (A : Set) : Set where
  infixl 6 _+_
  infixl 7 _*_
  infix  8 -_
  field
    _+_ _*_ : A → A → A
    -_      : A → A
    0# 1#   : A

record Laws {A : Set} (O : Ops A) : Set where
  open Ops O using (_+_; _*_; -_; 0#; 1#)
  field
    +-assoc     : ∀ x y z → (x + y) + z ≡ x + (y + z)
    +-comm      : ∀ x y → x + y ≡ y + x
    +-identityʳ : ∀ x → x + 0# ≡ x
    -‿inverseʳ  : ∀ x → x + - x ≡ 0#
    *-assoc     : ∀ x y z → (x * y) * z ≡ x * (y * z)
    *-comm      : ∀ x y → x * y ≡ y * x
    *-identityʳ : ∀ x → x * 1# ≡ x
    distribʳ    : ∀ x y z → (x + y) * z ≡ x * z + y * z

------------------------------------------------------------------------
-- The fit, for any ring operations

record Point (A : Set) : Set where
  constructor _,_
  field
    x y : A
open Point using (x; y)

module Fit {A : Set} (O : Ops A) where
  open Ops O using (_+_; _*_; -_; 0#; 1#)

  infixl 6 _-_
  _-_ : A → A → A
  a - b = a + - b

  Σ : (Point A → A) → List (Point A) → A
  Σ f []       = 0#
  Σ f (p ∷ ps) = f p + Σ f ps

  module Sums (ps : List (Point A)) where
    n Sx Sy Sxx Sxy : A
    n   = Σ (λ _ → 1#) ps
    Sx  = Σ x ps
    Sy  = Σ y ps
    Sxx = Σ (λ p → x p * x p) ps
    Sxy = Σ (λ p → x p * y p) ps

    -- The determinant and the numerators of the closed form:
    -- a = a′ / D and b = b′ / D.
    D a′ b′ : A
    D  = n * Sxx - Sx * Sx
    a′ = Sy * Sxx - Sx * Sxy
    b′ = n * Sxy - Sx * Sy

    residual : Point A → A
    residual p = (D * y p - a′) - b′ * x p

    -- The two normal equations, scaled by D.
    normal₁ normal₂ : A
    normal₁ = Σ residual ps
    normal₂ = Σ (λ p → x p * residual p) ps

------------------------------------------------------------------------
-- The theorem, for every commutative ring

module Stationary {A : Set} (O : Ops A) (L : Laws O) where
  open Ops O using (_+_; _*_; -_; 0#; 1#)
  open Laws L
    using (+-assoc; +-comm; +-identityʳ; -‿inverseʳ; *-assoc; *-comm;
           *-identityʳ; distribʳ)
  open Fit O using (_-_; Σ; module Sums)

  -- Group lemmas.
  trans : ∀ {x y z : A} → x ≡ y → y ≡ z → x ≡ z
  trans refl q = q

  +-identityˡ : ∀ a → 0# + a ≡ a
  +-identityˡ a = trans (+-comm 0# a) (+-identityʳ a)

  -- An element that cancels a is the inverse of a.
  inverse-unique : ∀ a b → a + b ≡ 0# → b ≡ - a
  inverse-unique a b e =
    b                ≡⟨ sym (+-identityʳ b) ⟩
    b + 0#           ≡⟨ cong (b +_) (sym (-‿inverseʳ a)) ⟩
    b + (a + - a)    ≡⟨ sym (+-assoc b a (- a)) ⟩
    (b + a) + - a    ≡⟨ cong (_+ - a) (+-comm b a) ⟩
    (a + b) + - a    ≡⟨ cong (_+ - a) e ⟩
    0# + - a         ≡⟨ +-identityˡ (- a) ⟩
    - a              ∎

  -‿inverseˡ : ∀ a → - a + a ≡ 0#
  -‿inverseˡ a = trans (+-comm (- a) a) (-‿inverseʳ a)

  neg-neg : ∀ a → - (- a) ≡ a
  neg-neg a = sym (inverse-unique (- a) a (-‿inverseˡ a))

  -- (a + b) + (c + d) ≡ (a + c) + (b + d)
  interchange : ∀ a b c d → (a + b) + (c + d) ≡ (a + c) + (b + d)
  interchange a b c d =
    (a + b) + (c + d)   ≡⟨ +-assoc a b (c + d) ⟩
    a + (b + (c + d))   ≡⟨ cong (a +_) (sym (+-assoc b c d)) ⟩
    a + ((b + c) + d)   ≡⟨ cong (λ t → a + (t + d)) (+-comm b c) ⟩
    a + ((c + b) + d)   ≡⟨ cong (a +_) (+-assoc c b d) ⟩
    a + (c + (b + d))   ≡⟨ sym (+-assoc a c (b + d)) ⟩
    (a + c) + (b + d)   ∎

  neg-distrib : ∀ a b → - (a + b) ≡ - a + - b
  neg-distrib a b = sym (inverse-unique (a + b) (- a + - b) cancel)
    where
      cancel : (a + b) + (- a + - b) ≡ 0#
      cancel =
        (a + b) + (- a + - b)   ≡⟨ interchange a b (- a) (- b) ⟩
        (a + - a) + (b + - b)   ≡⟨ cong₂ _+_ (-‿inverseʳ a) (-‿inverseʳ b) ⟩
        0# + 0#                 ≡⟨ +-identityʳ 0# ⟩
        0#                      ∎

  neg-zero : - 0# ≡ 0#
  neg-zero = sym (inverse-unique 0# 0# (+-identityʳ 0#))

  -- Ring lemmas.
  distribˡ : ∀ a b c → a * (b + c) ≡ a * b + a * c
  distribˡ a b c =
    a * (b + c)     ≡⟨ *-comm a (b + c) ⟩
    (b + c) * a     ≡⟨ distribʳ b c a ⟩
    b * a + c * a   ≡⟨ cong₂ _+_ (*-comm b a) (*-comm c a) ⟩
    a * b + a * c   ∎

  -- An element equal to its double is zero.
  idempotent-zero : ∀ a → a + a ≡ a → a ≡ 0#
  idempotent-zero a e =
    a                 ≡⟨ sym (+-identityʳ a) ⟩
    a + 0#            ≡⟨ cong (a +_) (sym (-‿inverseʳ a)) ⟩
    a + (a + - a)     ≡⟨ sym (+-assoc a a (- a)) ⟩
    (a + a) + - a     ≡⟨ cong (_+ - a) e ⟩
    a + - a           ≡⟨ -‿inverseʳ a ⟩
    0#                ∎

  *-zeroˡ : ∀ a → 0# * a ≡ 0#
  *-zeroˡ a = idempotent-zero (0# * a)
    (trans (sym (distribʳ 0# 0# a)) (cong (_* a) (+-identityʳ 0#)))

  *-zeroʳ : ∀ a → a * 0# ≡ 0#
  *-zeroʳ a = trans (*-comm a 0#) (*-zeroˡ a)

  neg-*ˡ : ∀ a b → - a * b ≡ - (a * b)
  neg-*ˡ a b = inverse-unique (a * b) (- a * b)
    (trans (sym (distribʳ a (- a) b))
           (trans (cong (_* b) (-‿inverseʳ a)) (*-zeroˡ b)))

  neg-*ʳ : ∀ a b → a * - b ≡ - (a * b)
  neg-*ʳ a b = trans (*-comm a (- b)) (trans (neg-*ˡ b a) (cong -_ (*-comm b a)))

  sub-distribʳ : ∀ a b c → (a - b) * c ≡ a * c - b * c
  sub-distribʳ a b c = trans (distribʳ a (- b) c) (cong (a * c +_) (neg-*ˡ b c))

  -- Rearranging three factors.
  swap₁₃ : ∀ a b c → (a * b) * c ≡ (c * b) * a
  swap₁₃ a b c =
    (a * b) * c   ≡⟨ *-comm (a * b) c ⟩
    c * (a * b)   ≡⟨ cong (c *_) (*-comm a b) ⟩
    c * (b * a)   ≡⟨ sym (*-assoc c b a) ⟩
    (c * b) * a   ∎

  swap₂₃ : ∀ a b c → (a * b) * c ≡ (a * c) * b
  swap₂₃ a b c =
    (a * b) * c   ≡⟨ *-assoc a b c ⟩
    a * (b * c)   ≡⟨ cong (a *_) (*-comm b c) ⟩
    a * (c * b)   ≡⟨ sym (*-assoc a c b) ⟩
    (a * c) * b   ∎

  -- The two cancellations behind the normal equations.
  sub-self : ∀ a → a - a ≡ 0#
  sub-self a = -‿inverseʳ a

  cancel₁ : ∀ a b c → (a - b) - (a - c) ≡ c - b
  cancel₁ a b c =
    (a + - b) + - (a + - c)       ≡⟨ cong ((a + - b) +_) (neg-distrib a (- c)) ⟩
    (a + - b) + (- a + - (- c))   ≡⟨ cong (λ t → (a + - b) + (- a + t)) (neg-neg c) ⟩
    (a + - b) + (- a + c)         ≡⟨ cong (_+ (- a + c)) (+-comm a (- b)) ⟩
    (- b + a) + (- a + c)         ≡⟨ +-assoc (- b) a (- a + c) ⟩
    - b + (a + (- a + c))         ≡⟨ cong (- b +_) (sym (+-assoc a (- a) c)) ⟩
    - b + ((a + - a) + c)         ≡⟨ cong (λ t → - b + (t + c)) (-‿inverseʳ a) ⟩
    - b + (0# + c)                ≡⟨ cong (- b +_) (+-identityˡ c) ⟩
    - b + c                       ≡⟨ +-comm (- b) c ⟩
    c + - b                       ∎

  cancel₂ : ∀ a b c → (a - b) - (c - b) ≡ a - c
  cancel₂ a b c =
    (a + - b) + - (c + - b)       ≡⟨ cong ((a + - b) +_) (neg-distrib c (- b)) ⟩
    (a + - b) + (- c + - (- b))   ≡⟨ cong (λ t → (a + - b) + (- c + t)) (neg-neg b) ⟩
    (a + - b) + (- c + b)         ≡⟨ +-assoc a (- b) (- c + b) ⟩
    a + (- b + (- c + b))         ≡⟨ cong (λ t → a + (- b + t)) (+-comm (- c) b) ⟩
    a + (- b + (b + - c))         ≡⟨ cong (a +_) (sym (+-assoc (- b) b (- c))) ⟩
    a + ((- b + b) + - c)         ≡⟨ cong (λ t → a + (t + - c)) (-‿inverseˡ b) ⟩
    a + (0# + - c)                ≡⟨ cong (a +_) (+-identityˡ (- c)) ⟩
    a + - c                       ∎

  -- Sums are linear.
  Σ-cong : ∀ {f g : Point A → A} → (∀ p → f p ≡ g p) → ∀ ps → Σ f ps ≡ Σ g ps
  Σ-cong e []       = refl
  Σ-cong e (p ∷ ps) = cong₂ _+_ (e p) (Σ-cong e ps)

  Σ-+ : ∀ (f g : Point A → A) ps → Σ (λ p → f p + g p) ps ≡ Σ f ps + Σ g ps
  Σ-+ f g []       = sym (+-identityʳ 0#)
  Σ-+ f g (p ∷ ps) =
    trans (cong ((f p + g p) +_) (Σ-+ f g ps)) (interchange (f p) (g p) (Σ f ps) (Σ g ps))

  Σ-neg : ∀ (f : Point A → A) ps → Σ (λ p → - f p) ps ≡ - Σ f ps
  Σ-neg f []       = sym neg-zero
  Σ-neg f (p ∷ ps) = trans (cong (- f p +_) (Σ-neg f ps)) (sym (neg-distrib (f p) (Σ f ps)))

  Σ-* : ∀ c (f : Point A → A) ps → Σ (λ p → c * f p) ps ≡ c * Σ f ps
  Σ-* c f []       = sym (*-zeroʳ c)
  Σ-* c f (p ∷ ps) = trans (cong (c * f p +_) (Σ-* c f ps)) (sym (distribˡ c (f p) (Σ f ps)))

  -- The sum of a scaled residual, by linearity.
  Σ-residual : ∀ d a b (u v w : Point A → A) ps →
    Σ (λ p → (d * u p - a * v p) - b * w p) ps ≡ (d * Σ u ps - a * Σ v ps) - b * Σ w ps
  Σ-residual d a b u v w ps =
    trans (Σ-+ (λ p → d * u p - a * v p) (λ p → - (b * w p)) ps)
      (cong₂ _+_
        (trans (Σ-+ (λ p → d * u p) (λ p → - (a * v p)) ps)
          (cong₂ _+_ (Σ-* d u ps)
            (trans (Σ-neg (λ p → a * v p) ps) (cong -_ (Σ-* a v ps)))))
        (trans (Σ-neg (λ p → b * w p) ps) (cong -_ (Σ-* b w ps))))

  -- Both normal equations hold for every data set.
  module _ (ps : List (Point A)) where
    open Sums ps using (n; Sx; Sy; Sxx; Sxy; D; a′; b′; residual; normal₁; normal₂)

    normal-equation₁ : normal₁ ≡ 0#
    normal-equation₁ =
      Σ residual ps
        ≡⟨ Σ-cong (λ p → cong (λ t → (D * y p - t) - b′ * x p) (sym (*-identityʳ a′))) ps ⟩
      Σ (λ p → (D * y p - a′ * 1#) - b′ * x p) ps
        ≡⟨ Σ-residual D a′ b′ y (λ _ → 1#) x ps ⟩
      (D * Sy - a′ * n) - b′ * Sx
        ≡⟨ cong₂ (λ s t → (s - t) - b′ * Sx)
             (sub-distribʳ (n * Sxx) (Sx * Sx) Sy) (sub-distribʳ (Sy * Sxx) (Sx * Sxy) n) ⟩
      ((n * Sxx) * Sy - (Sx * Sx) * Sy) - ((Sy * Sxx) * n - (Sx * Sxy) * n) - b′ * Sx
        ≡⟨ cong₂ (λ s t → (((n * Sxx) * Sy - (Sx * Sx) * Sy) - (s - (Sx * Sxy) * n)) - t)
             (sym (swap₁₃ n Sxx Sy)) (sub-distribʳ (n * Sxy) (Sx * Sy) Sx) ⟩
      ((n * Sxx) * Sy - (Sx * Sx) * Sy) - ((n * Sxx) * Sy - (Sx * Sxy) * n)
        - ((n * Sxy) * Sx - (Sx * Sy) * Sx)
        ≡⟨ cong (_- ((n * Sxy) * Sx - (Sx * Sy) * Sx))
             (cancel₁ ((n * Sxx) * Sy) ((Sx * Sx) * Sy) ((Sx * Sxy) * n)) ⟩
      ((Sx * Sxy) * n - (Sx * Sx) * Sy) - ((n * Sxy) * Sx - (Sx * Sy) * Sx)
        ≡⟨ cong₂ (λ s t → ((Sx * Sxy) * n - (Sx * Sx) * Sy) - (s - t))
             (sym (swap₁₃ Sx Sxy n)) (sym (swap₂₃ Sx Sx Sy)) ⟩
      ((Sx * Sxy) * n - (Sx * Sx) * Sy) - ((Sx * Sxy) * n - (Sx * Sx) * Sy)
        ≡⟨ sub-self ((Sx * Sxy) * n - (Sx * Sx) * Sy) ⟩
      0# ∎

    -- x · ((d·y − a) − b·x) ≡ (d·(x·y) − a·x) − b·(x·x), pointwise.
    times-x : ∀ p → x p * residual p ≡ (D * (x p * y p) - a′ * x p) - b′ * (x p * x p)
    times-x p =
      x p * ((D * y p - a′) - b′ * x p)
        ≡⟨ distribˡ (x p) (D * y p - a′) (- (b′ * x p)) ⟩
      x p * (D * y p - a′) + x p * - (b′ * x p)
        ≡⟨ cong₂ _+_ (distribˡ (x p) (D * y p) (- a′)) (neg-*ʳ (x p) (b′ * x p)) ⟩
      (x p * (D * y p) + x p * - a′) - x p * (b′ * x p)
        ≡⟨ cong₂ (λ s t → (s + x p * - a′) - t) (lemma (x p) D (y p)) (lemma (x p) b′ (x p)) ⟩
      (D * (x p * y p) + x p * - a′) - b′ * (x p * x p)
        ≡⟨ cong (λ t → (D * (x p * y p) + t) - b′ * (x p * x p))
             (trans (neg-*ʳ (x p) a′) (cong -_ (*-comm (x p) a′))) ⟩
      (D * (x p * y p) - a′ * x p) - b′ * (x p * x p) ∎
      where
        lemma : ∀ u c v → u * (c * v) ≡ c * (u * v)
        lemma u c v =
          trans (sym (*-assoc u c v))
            (trans (cong (_* v) (*-comm u c)) (*-assoc c u v))

    normal-equation₂ : normal₂ ≡ 0#
    normal-equation₂ =
      Σ (λ p → x p * residual p) ps
        ≡⟨ Σ-cong times-x ps ⟩
      Σ (λ p → (D * (x p * y p) - a′ * x p) - b′ * (x p * x p)) ps
        ≡⟨ Σ-residual D a′ b′ (λ p → x p * y p) x (λ p → x p * x p) ps ⟩
      (D * Sxy - a′ * Sx) - b′ * Sxx
        ≡⟨ cong₂ (λ s t → (s - t) - b′ * Sxx)
             (sub-distribʳ (n * Sxx) (Sx * Sx) Sxy) (sub-distribʳ (Sy * Sxx) (Sx * Sxy) Sx) ⟩
      ((n * Sxx) * Sxy - (Sx * Sx) * Sxy) - ((Sy * Sxx) * Sx - (Sx * Sxy) * Sx) - b′ * Sxx
        ≡⟨ cong₂ (λ s t → (((n * Sxx) * Sxy - s) - ((Sy * Sxx) * Sx - (Sx * Sxy) * Sx)) - t)
             (swap₂₃ Sx Sx Sxy) (sub-distribʳ (n * Sxy) (Sx * Sy) Sxx) ⟩
      ((n * Sxx) * Sxy - (Sx * Sxy) * Sx) - ((Sy * Sxx) * Sx - (Sx * Sxy) * Sx)
        - ((n * Sxy) * Sxx - (Sx * Sy) * Sxx)
        ≡⟨ cong (_- ((n * Sxy) * Sxx - (Sx * Sy) * Sxx))
             (cancel₂ ((n * Sxx) * Sxy) ((Sx * Sxy) * Sx) ((Sy * Sxx) * Sx)) ⟩
      ((n * Sxx) * Sxy - (Sy * Sxx) * Sx) - ((n * Sxy) * Sxx - (Sx * Sy) * Sxx)
        ≡⟨ cong₂ (λ s t → ((n * Sxx) * Sxy - (Sy * Sxx) * Sx) - (s - t))
             (sym (swap₂₃ n Sxx Sxy))
             (trans (swap₂₃ Sx Sy Sxx) (swap₁₃ Sx Sxx Sy)) ⟩
      ((n * Sxx) * Sxy - (Sy * Sxx) * Sx) - ((n * Sxx) * Sxy - (Sy * Sxx) * Sx)
        ≡⟨ sub-self ((n * Sxx) * Sxy - (Sy * Sxx) * Sx) ⟩
      0# ∎

------------------------------------------------------------------------
-- Integer data: the identities computed exactly

infixl 6 _+ℤ_
infixl 7 _*ℤ_

_⊖_ : Nat → Nat → Int
m     ⊖ zero  = pos m
zero  ⊖ suc n = negsuc n
suc m ⊖ suc n = m ⊖ n

negate : Int → Int
negate (pos zero)    = pos zero
negate (pos (suc n)) = negsuc n
negate (negsuc n)    = pos (suc n)

_+ℤ_ : Int → Int → Int
pos m    +ℤ pos n    = pos (m +ℕ n)
pos m    +ℤ negsuc n = m ⊖ suc n
negsuc m +ℤ pos n    = n ⊖ suc m
negsuc m +ℤ negsuc n = negsuc (suc (m +ℕ n))

_*ℤ_ : Int → Int → Int
pos m    *ℤ pos n    = pos (m *ℕ n)
pos m    *ℤ negsuc n = negate (pos (m *ℕ suc n))
negsuc m *ℤ pos n    = negate (pos (suc m *ℕ n))
negsuc m *ℤ negsuc n = pos (suc m *ℕ suc n)

int : Ops Int
int = record { _+_ = _+ℤ_; _*_ = _*ℤ_; -_ = negate; 0# = pos 0; 1# = pos 1 }

points : List (Point Int)
points = (pos 1 , pos 2) ∷ (pos 2 , pos 3) ∷ (pos 3 , pos 5) ∷ (pos 4 , pos 4) ∷ []

open Fit.Sums int points using (D; a′; b′; normal₁; normal₂)

-- The fitted line is y = 30/20 + (16/20)·x = 1.5 + 0.8·x.
closed-form : D ≡ pos 20
closed-form = refl

intercept : a′ ≡ pos 30
intercept = refl

slope : b′ ≡ pos 16
slope = refl

stationary : normal₁ ≡ pos 0
stationary = refl

stationary-x : normal₂ ≡ pos 0
stationary-x = refl

------------------------------------------------------------------------
-- Floating point: the closed form and gradient descent, computed

infixl 6 _+f_ _-f_
infixl 7 _*f_
_+f_ = primFloatPlus
_-f_ = primFloatMinus
_*f_ = primFloatTimes

samples : List (Point Float)
samples = (1.0 , 2.0) ∷ (2.0 , 3.0) ∷ (3.0 , 5.0) ∷ (4.0 , 4.0) ∷ []

float : Ops Float
float = record { _+_ = _+f_; _*_ = _*f_; -_ = primFloatMinus 0.0; 0# = 0.0; 1# = 1.0 }

module FloatFit = Fit.Sums float samples

a b : Float
a = primFloatDiv FloatFit.a′ FloatFit.D
b = primFloatDiv FloatFit.b′ FloatFit.D

fitted : a ≡ 1.5
fitted = refl

fitted-slope : b ≡ 0.8
fitted-slope = refl

-- The mean squared error of the line y = c + m·x.
loss : Float → Float → Float
loss c m = primFloatDiv (go samples) 4.0
  where
    go : List (Point Float) → Float
    go []       = 0.0
    go (p ∷ ps) = let e = c +f m *f x p -f y p in e *f e +f go ps

-- One gradient step on the mean squared error with learning rate η.
record Line : Set where
  constructor line
  field
    c m : Float

-- The sum of f(eᵢ, xᵢ) over the samples, where eᵢ is the error of the line.
errorSum : Line → (Float → Float → Float) → Float
errorSum (line c m) f = go samples
  where
    go : List (Point Float) → Float
    go []       = 0.0
    go (p ∷ ps) = f (c +f m *f x p -f y p) (x p) +f go ps

step : Float → Line → Line
step η l@(line c m) =
  line (c -f η *f primFloatDiv (errorSum l (λ e _ → e)) 2.0)
       (m -f η *f primFloatDiv (errorSum l (λ e u → e *f u)) 2.0)

iterate : Nat → Line → Line
iterate zero    l = l
iterate (suc k) l = iterate k (step 0.05 l)

lossOf : Line → Float
lossOf (line c m) = loss c m

-- Descent lowers the loss, and the closed form is lower still.
descends : primFloatLess (lossOf (iterate 50 (line 0.0 0.0))) (lossOf (line 0.0 0.0)) ≡ true
descends = refl

closed-form-wins :
  primFloatLess (loss a b) (lossOf (iterate 50 (line 0.0 0.0))) ≡ true
closed-form-wins = refl
