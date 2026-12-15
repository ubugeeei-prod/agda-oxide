module logistic_regression where

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Float using (Float; primFloatPlus; primFloatMinus; primFloatTimes; primFloatDiv; primFloatLess; primFloatNegate)

-- Logistic regression: a linear score z = ⟨w, x⟩ + b, the probability
-- σ(z) = 1 / (1 + e⁻ᶻ) that the label is 1, and stochastic gradient descent
-- on the log-loss. The gradient of −log-likelihood for one example (x, y)
-- is (σ(z) − y)·x for the weights and σ(z) − y for the bias.
--
-- Proved, over every commutative ring: a gradient step on one example with
-- coefficient c = η·(σ(z) − y) changes that example's score by exactly
-- −c·(‖x‖² + 1). Since ‖x‖² + 1 > 0 in an ordered field, the step raises
-- the score of a positive example and lowers that of a negative one; the
-- order argument itself is not formalised.
--
-- Computed, not proved: training in floating point (which is not a ring)
-- on a small separable data set, after which every training point is
-- classified correctly and the loss has decreased.

infixr 2 _≡⟨_⟩_
infix  3 _∎

_≡⟨_⟩_ : ∀ {A : Set} (x : A) {y z : A} → x ≡ y → y ≡ z → x ≡ z
x ≡⟨ refl ⟩ q = q

_∎ : ∀ {A : Set} (x : A) → x ≡ x
x ∎ = refl

sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

cong : ∀ {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

cong₂ : ∀ {A B C : Set} (f : A → B → C) {x y u v} → x ≡ y → u ≡ v → f x u ≡ f y v
cong₂ f refl refl = refl

data Vec (A : Set) : Nat → Set where
  []  : Vec A zero
  _∷_ : ∀ {n} → A → Vec A n → Vec A (suc n)

infixr 5 _∷_

------------------------------------------------------------------------
-- The model, for any ring operations

record Ops (A : Set) : Set where
  infixl 6 _+_
  infixl 7 _*_
  infix  8 -_
  field
    _+_ _*_ : A → A → A
    -_      : A → A
    0# 1#   : A

module Model {A : Set} (O : Ops A) where
  open Ops O using (_+_; _*_; -_; 0#; 1#)

  infixl 6 _-_
  _-_ : A → A → A
  a - b = a + - b

  dot : ∀ {d} → Vec A d → Vec A d → A
  dot []       []       = 0#
  dot (a ∷ u) (b ∷ v) = a * b + dot u v

  record Weights (d : Nat) : Set where
    constructor weights
    field
      w : Vec A d
      b : A

  score : ∀ {d} → Weights d → Vec A d → A
  score (weights w b) x = dot w x + b

  -- w ← w − c·x, componentwise.
  descend : ∀ {d} → A → Vec A d → Vec A d → Vec A d
  descend c (x ∷ xs) (w ∷ ws) = (w - c * x) ∷ descend c xs ws
  descend c []       []       = []

  -- A gradient step with coefficient c = η·(σ(z) − y).
  step : ∀ {d} → A → Vec A d → Weights d → Weights d
  step c x (weights w b) = weights (descend c x w) (b - c)

------------------------------------------------------------------------
-- The step's effect on the score, in every commutative ring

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

module Theory {A : Set} (O : Ops A) (L : Laws O) where
  open Ops O using (_+_; _*_; -_; 0#; 1#)
  open Laws L
    using (+-assoc; +-comm; +-identityʳ; -‿inverseʳ; *-assoc; *-comm;
           *-identityʳ; distribʳ)
  open Model O using (_-_; dot; weights; score; descend; step)

  +-identityˡ : ∀ a → 0# + a ≡ a
  +-identityˡ a = trans (+-comm 0# a) (+-identityʳ a)

  inverse-unique : ∀ a b → a + b ≡ 0# → b ≡ - a
  inverse-unique a b e =
    b                ≡⟨ sym (+-identityʳ b) ⟩
    b + 0#           ≡⟨ cong (b +_) (sym (-‿inverseʳ a)) ⟩
    b + (a + - a)    ≡⟨ sym (+-assoc b a (- a)) ⟩
    (b + a) + - a    ≡⟨ cong (_+ - a) (+-comm b a) ⟩
    (a + b) + - a    ≡⟨ cong (_+ - a) e ⟩
    0# + - a         ≡⟨ +-identityˡ (- a) ⟩
    - a              ∎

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

  distribˡ : ∀ a b c → a * (b + c) ≡ a * b + a * c
  distribˡ a b c =
    a * (b + c)     ≡⟨ *-comm a (b + c) ⟩
    (b + c) * a     ≡⟨ distribʳ b c a ⟩
    b * a + c * a   ≡⟨ cong₂ _+_ (*-comm b a) (*-comm c a) ⟩
    a * b + a * c   ∎

  *-zeroˡ : ∀ a → 0# * a ≡ 0#
  *-zeroˡ a =
    0# * a                         ≡⟨ sym (+-identityʳ (0# * a)) ⟩
    0# * a + 0#                    ≡⟨ cong (0# * a +_) (sym (-‿inverseʳ (0# * a))) ⟩
    0# * a + (0# * a + - (0# * a)) ≡⟨ sym (+-assoc (0# * a) (0# * a) (- (0# * a))) ⟩
    (0# * a + 0# * a) + - (0# * a) ≡⟨ cong (_+ - (0# * a)) (sym (distribʳ 0# 0# a)) ⟩
    (0# + 0#) * a + - (0# * a)     ≡⟨ cong (λ t → t * a + - (0# * a)) (+-identityʳ 0#) ⟩
    0# * a + - (0# * a)            ≡⟨ -‿inverseʳ (0# * a) ⟩
    0#                             ∎

  neg-*ˡ : ∀ a b → - a * b ≡ - (a * b)
  neg-*ˡ a b = inverse-unique (a * b) (- a * b)
    (trans (sym (distribʳ a (- a) b))
           (trans (cong (_* b) (-‿inverseʳ a)) (*-zeroˡ b)))

  -- (a − b) + (c − d) ≡ (a + c) − (b + d)
  sub-interchange : ∀ a b c d → (a - b) + (c - d) ≡ (a + c) - (b + d)
  sub-interchange a b c d =
    trans (interchange a (- b) c (- d)) (cong ((a + c) +_) (sym (neg-distrib b d)))

  -- (w − c·x)·v ≡ w·v − c·(x·v)
  term : ∀ w c x v → (w - c * x) * v ≡ w * v - c * (x * v)
  term w c x v =
    trans (distribʳ w (- (c * x)) v)
      (cong (w * v +_) (trans (neg-*ˡ (c * x) v) (cong -_ (*-assoc c x v))))

  -- The weight update moves the score linearly.
  dot-descend : ∀ {d} c (x w v : Vec A d) → dot (descend c x w) v ≡ dot w v - c * dot x v
  dot-descend c [] [] [] =
    sym (trans (cong (0# +_) (cong -_ (trans (*-comm c 0#) (*-zeroˡ c))))
               (trans (+-identityˡ (- 0#)) (sym (inverse-unique 0# 0# (+-identityʳ 0#)))))
  dot-descend c (x ∷ xs) (w ∷ ws) (v ∷ vs) =
    (w - c * x) * v + dot (descend c xs ws) vs
      ≡⟨ cong₂ _+_ (term w c x v) (dot-descend c xs ws vs) ⟩
    (w * v - c * (x * v)) + (dot ws vs - c * dot xs vs)
      ≡⟨ sub-interchange (w * v) (c * (x * v)) (dot ws vs) (c * dot xs vs) ⟩
    (w * v + dot ws vs) - (c * (x * v) + c * dot xs vs)
      ≡⟨ cong (λ t → (w * v + dot ws vs) - t) (sym (distribˡ c (x * v) (dot xs vs))) ⟩
    (w * v + dot ws vs) - c * (x * v + dot xs vs) ∎

  -- The theorem: one step changes the example's own score by −c·(‖x‖² + 1).
  step-score : ∀ {d} c (x : Vec A d) w b →
    score (step c x (weights w b)) x ≡ score (weights w b) x - c * (dot x x + 1#)
  step-score c x w b =
    dot (descend c x w) x + (b - c)
      ≡⟨ cong (_+ (b - c)) (dot-descend c x w x) ⟩
    (dot w x - c * dot x x) + (b - c)
      ≡⟨ sub-interchange (dot w x) (c * dot x x) b c ⟩
    (dot w x + b) - (c * dot x x + c)
      ≡⟨ cong (λ t → (dot w x + b) - (c * dot x x + t)) (sym (*-identityʳ c)) ⟩
    (dot w x + b) - (c * dot x x + c * 1#)
      ≡⟨ cong (λ t → (dot w x + b) - t) (sym (distribˡ c (dot x x) 1#)) ⟩
    (dot w x + b) - c * (dot x x + 1#) ∎

------------------------------------------------------------------------
-- Training in floating point, computed

float : Ops Float
float = record
  { _+_ = primFloatPlus; _*_ = primFloatTimes; -_ = primFloatNegate
  ; 0# = 0.0; 1# = 1.0 }

open Model float using (Weights; weights; score; step)

-- eᶻ as (1 + z/1024)¹⁰²⁴, by ten squarings. The relative error is below
-- z²/2048, ample for the scores met here; the builtin primFloatExp is not
-- used, so that every checker computes the same bits from + × ÷ alone.
exp : Float → Float
exp z = square¹⁰ (primFloatPlus 1.0 (primFloatDiv z 1024.0))
  where
    sq : Float → Float
    sq u = primFloatTimes u u
    square¹⁰ : Float → Float
    square¹⁰ u = sq (sq (sq (sq (sq (sq (sq (sq (sq (sq u)))))))))

σ : Float → Float
σ z = primFloatDiv 1.0 (primFloatPlus 1.0 (exp (primFloatNegate z)))

-- σ(0) = ½, and σ is a probability on sample scores.
σ-zero : σ 0.0 ≡ 0.5
σ-zero = refl

record Example (d : Nat) : Set where
  constructor _↦_
  field
    point : Vec Float d
    label : Bool
open Example using (point; label)

target : Bool → Float
target true  = 1.0
target false = 0.0

-- Hours studied and hours slept, against passing an exam.
data-set : List (Example 2)
data-set =
    (1.0 ∷ 1.0 ∷ []) ↦ false
  ∷ (2.0 ∷ 1.0 ∷ []) ↦ false
  ∷ (1.0 ∷ 3.0 ∷ []) ↦ false
  ∷ (3.0 ∷ 4.0 ∷ []) ↦ true
  ∷ (4.0 ∷ 3.0 ∷ []) ↦ true
  ∷ (5.0 ∷ 5.0 ∷ []) ↦ true
  ∷ []

η : Float
η = 0.5

-- One pass of stochastic gradient descent over the examples.
epoch : Weights 2 → Weights 2
epoch θ = go data-set θ
  where
    go : List (Example 2) → Weights 2 → Weights 2
    go []                  θ = θ
    go ((x ↦ y) ∷ es) θ =
      go es (step (primFloatTimes η (primFloatMinus (σ (score θ x)) (target y))) x θ)

train : Nat → Weights 2 → Weights 2
train zero    θ = θ
train (suc k) θ = train k (epoch θ)

predict : Weights 2 → Vec Float 2 → Bool
predict θ x = primFloatLess 0.5 (σ (score θ x))

-- The likelihood of the labels, ∏ pʸ (1 − p)¹⁻ʸ. The log-loss is its
-- negated logarithm, so a larger likelihood is a smaller loss.
likelihood : Weights 2 → Float
likelihood θ = go data-set
  where
    go : List (Example 2) → Float
    go []                 = 1.0
    go ((x ↦ true)  ∷ es) = primFloatTimes (σ (score θ x)) (go es)
    go ((x ↦ false) ∷ es) = primFloatTimes (primFloatMinus 1.0 (σ (score θ x))) (go es)

map : ∀ {A B : Set} → (A → B) → List A → List B
map f []       = []
map f (x ∷ xs) = f x ∷ map f xs

start trained : Weights 2
start   = weights (0.0 ∷ 0.0 ∷ []) 0.0
trained = train 200 start

-- After training every example is classified by its label.
fits : map (λ e → predict trained (point e)) data-set ≡ map label data-set
fits = refl

-- Training raised the likelihood from 2⁻⁶ at the start, so it lowered the
-- log-loss from log 2.
starts : likelihood start ≡ 0.015625
starts = refl

lowers : primFloatLess (likelihood start) (likelihood trained) ≡ true
lowers = refl

-- σ is a probability that grows with the score, on sample scores.
_&&_ : Bool → Bool → Bool
true  && b = b
false && b = false

probabilities : List Float → Bool
probabilities []              = true
probabilities (p ∷ [])        = primFloatLess 0.0 p && primFloatLess p 1.0
probabilities (p ∷ q ∷ ps)    =
  primFloatLess 0.0 p && (primFloatLess p q && probabilities (q ∷ ps))

increasing : probabilities (map σ (-6.0 ∷ -2.0 ∷ -0.5 ∷ 0.0 ∷ 0.5 ∷ 2.0 ∷ 6.0 ∷ [])) ≡ true
increasing = refl

-- A new student who studied and slept a lot is predicted to pass.
new : predict trained (4.0 ∷ 4.0 ∷ []) ≡ true
new = refl
