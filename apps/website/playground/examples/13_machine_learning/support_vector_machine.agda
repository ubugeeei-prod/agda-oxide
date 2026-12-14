module support_vector_machine where

open import Agda.Builtin.Nat using (Nat; zero; suc) renaming (_+_ to _+ℕ_; _*_ to _*ℕ_)
open import Agda.Builtin.Int using (Int; pos; negsuc)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Float using (Float; primFloatDiv; primFloatSqrt; primIntToFloat)

-- A linear support vector machine: the decision function
-- f(x) = ⟨w, x⟩ + b, the functional margin y·f(x) of a labelled point
-- (y = ±1), and the hinge loss max(0, 1 − y·f(x)).
--
-- Proved: a Boolean margin check is sound, so the margins of the trained
-- classifier are all at least 1 by evaluation; a margin of at least 1 has
-- zero hinge loss; the hinge loss is never negative; hence the trained
-- weights minimise the empirical hinge loss over all weights. Over every
-- commutative semiring, the dual (kernel) form Σᵢ αᵢ·yᵢ·⟨xᵢ, x⟩ equals the
-- primal ⟨Σᵢ αᵢ·yᵢ·xᵢ, x⟩, the representer identity for the linear kernel.
--
-- Computed, not proved: the margin perceptron that finds the weights and
-- dual coefficients, and the geometric margin 1/‖w‖. The weights are not
-- shown to have the maximum margin, which is what a trained SVM optimises.

infixr 5 _∷_
infix  4 _≤_ _≤ℤ_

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

------------------------------------------------------------------------
-- The representer identity, over every commutative semiring

record Semiring (A : Set) : Set where
  infixl 6 _+_
  infixl 7 _*_
  field
    _+_ _*_     : A → A → A
    0#          : A
    +-assoc     : ∀ x y z → (x + y) + z ≡ x + (y + z)
    +-comm      : ∀ x y → x + y ≡ y + x
    +-identityʳ : ∀ x → x + 0# ≡ x
    *-assoc     : ∀ x y z → (x * y) * z ≡ x * (y * z)
    *-comm      : ∀ x y → x * y ≡ y * x
    distribʳ    : ∀ x y z → (x + y) * z ≡ x * z + y * z
    *-zeroˡ     : ∀ x → 0# * x ≡ 0#

module Representer {A : Set} (S : Semiring A) where
  open Semiring S
    using (_+_; _*_; 0#; +-assoc; +-comm; +-identityʳ; *-assoc; *-comm; distribʳ; *-zeroˡ)

  dot : ∀ {d} → Vec A d → Vec A d → A
  dot []       []       = 0#
  dot (a ∷ u) (b ∷ v) = a * b + dot u v

  zeros : ∀ d → Vec A d
  zeros zero    = []
  zeros (suc d) = 0# ∷ zeros d

  _⊕_ : ∀ {d} → Vec A d → Vec A d → Vec A d
  []      ⊕ []      = []
  (a ∷ u) ⊕ (b ∷ v) = (a + b) ∷ (u ⊕ v)

  _•_ : ∀ {d} → A → Vec A d → Vec A d
  c • []      = []
  c • (a ∷ u) = (c * a) ∷ (c • u)

  -- A support vector: its coefficient α, its label y, and its point.
  record Support (d : Nat) : Set where
    constructor support
    field
      α y : A
      x   : Vec A d

  dual : ∀ {d} → List (Support d) → Vec A d → A
  dual []                    z = 0#
  dual (support α y x ∷ ss) z = α * (y * dot x z) + dual ss z

  primal : ∀ {d} → List (Support d) → Vec A d
  primal {d} []                    = zeros d
  primal     (support α y x ∷ ss) = ((α * y) • x) ⊕ primal ss

  interchange : ∀ a b c d → (a + b) + (c + d) ≡ (a + c) + (b + d)
  interchange a b c d =
    trans (+-assoc a b (c + d))
      (trans (cong (a +_) (sym (+-assoc b c d)))
        (trans (cong (λ t → a + (t + d)) (+-comm b c))
          (trans (cong (a +_) (+-assoc c b d)) (sym (+-assoc a c (b + d))))))

  distribˡ : ∀ a b c → a * (b + c) ≡ a * b + a * c
  distribˡ a b c =
    trans (*-comm a (b + c))
      (trans (distribʳ b c a) (cong₂ _+_ (*-comm b a) (*-comm c a)))

  dot-zeros : ∀ {d} (z : Vec A d) → dot (zeros d) z ≡ 0#
  dot-zeros []      = refl
  dot-zeros (b ∷ z) = trans (cong₂ _+_ (*-zeroˡ b) (dot-zeros z)) (+-identityʳ 0#)

  dot-⊕ : ∀ {d} (u v z : Vec A d) → dot (u ⊕ v) z ≡ dot u z + dot v z
  dot-⊕ []      []      []      = sym (+-identityʳ 0#)
  dot-⊕ (a ∷ u) (b ∷ v) (c ∷ z) =
    trans (cong₂ _+_ (distribʳ a b c) (dot-⊕ u v z))
          (interchange (a * c) (b * c) (dot u z) (dot v z))

  dot-• : ∀ {d} k (u z : Vec A d) → dot (k • u) z ≡ k * dot u z
  dot-• k []      []      = sym (trans (*-comm k 0#) (*-zeroˡ k))
  dot-• k (a ∷ u) (c ∷ z) =
    trans (cong₂ _+_ (*-assoc k a c) (dot-• k u z)) (sym (distribˡ k (a * c) (dot u z)))

  -- The kernel form of the decision function equals the primal form.
  representer : ∀ {d} (ss : List (Support d)) z → dual ss z ≡ dot (primal ss) z
  representer []                    z = sym (dot-zeros z)
  representer (support α y x ∷ ss) z =
    trans (cong₂ _+_ (sym (*-assoc α y (dot x z))) (representer ss z))
      (sym (trans (dot-⊕ ((α * y) • x) (primal ss) z)
                  (cong (_+ dot (primal ss) z) (dot-• (α * y) x z))))

------------------------------------------------------------------------
-- Integers

data _≤_ : Nat → Nat → Set where
  z≤n : ∀ {n} → zero ≤ n
  s≤s : ∀ {m n} → m ≤ n → suc m ≤ suc n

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

data _≤ℤ_ : Int → Int → Set where
  -≤+ : ∀ {m n} → negsuc m ≤ℤ pos n
  +≤+ : ∀ {m n} → m ≤ n → pos m ≤ℤ pos n
  -≤- : ∀ {m n} → n ≤ m → negsuc m ≤ℤ negsuc n

leq : Nat → Nat → Bool
leq zero    n       = true
leq (suc m) zero    = false
leq (suc m) (suc n) = leq m n

leq-sound : ∀ m n → leq m n ≡ true → m ≤ n
leq-sound zero    n       e = z≤n
leq-sound (suc m) (suc n) e = s≤s (leq-sound m n e)

leqℤ : Int → Int → Bool
leqℤ (negsuc m) (pos n)    = true
leqℤ (pos m)    (pos n)    = leq m n
leqℤ (negsuc m) (negsuc n) = leq n m
leqℤ (pos m)    (negsuc n) = false

leqℤ-sound : ∀ a b → leqℤ a b ≡ true → a ≤ℤ b
leqℤ-sound (negsuc m) (pos n)    e = -≤+
leqℤ-sound (pos m)    (pos n)    e = +≤+ (leq-sound m n e)
leqℤ-sound (negsuc m) (negsuc n) e = -≤- (leq-sound n m e)

------------------------------------------------------------------------
-- Margins and the hinge loss

dotℤ : ∀ {d} → Vec Int d → Vec Int d → Int
dotℤ []       []       = pos 0
dotℤ (a ∷ u) (b ∷ v) = a *ℤ b +ℤ dotℤ u v

record Sample (d : Nat) : Set where
  constructor _↦_
  field
    point : Vec Int d
    label : Int
open Sample using (point; label)

record Classifier (d : Nat) : Set where
  constructor classifier
  field
    w : Vec Int d
    b : Int

decision : ∀ {d} → Classifier d → Vec Int d → Int
decision (classifier w b) x = dotℤ w x +ℤ b

margin : ∀ {d} → Classifier d → Sample d → Int
margin c (x ↦ y) = y *ℤ decision c x

hinge : Int → Int
hinge m with pos 1 +ℤ negate m
... | pos n    = pos n
... | negsuc _ = pos 0

-- A margin of at least 1 costs nothing.
hinge-zero : ∀ m → pos 1 ≤ℤ m → hinge m ≡ pos 0
hinge-zero (pos (suc zero))    (+≤+ (s≤s z≤n)) = refl
hinge-zero (pos (suc (suc k))) (+≤+ (s≤s z≤n)) = refl

-- The hinge loss is a natural number.
hinge-nonnegative : ∀ m → Σ Nat (λ n → hinge m ≡ pos n)
hinge-nonnegative m with pos 1 +ℤ negate m
... | pos n    = n , refl
... | negsuc _ = 0 , refl

loss : ∀ {d} → Classifier d → List (Sample d) → Int
loss c []       = pos 0
loss c (s ∷ ss) = hinge (margin c s) +ℤ loss c ss

loss-nonnegative : ∀ {d} (c : Classifier d) ss → Σ Nat (λ n → loss c ss ≡ pos n)
loss-nonnegative c []       = 0 , refl
loss-nonnegative c (s ∷ ss) with hinge-nonnegative (margin c s) | loss-nonnegative c ss
... | m , e | n , f = (m +ℕ n) , trans (cong₂ _+ℤ_ e f) refl

data All {A : Set} (P : A → Set) : List A → Set where
  []  : All P []
  _∷_ : ∀ {x xs} → P x → All P xs → All P (x ∷ xs)

Separates : ∀ {d} → Classifier d → Sample d → Set
Separates c s = pos 1 ≤ℤ margin c s

-- A classifier separating every sample with margin 1 has zero loss.
loss-zero : ∀ {d} (c : Classifier d) ss → All (Separates c) ss → loss c ss ≡ pos 0
loss-zero c []       []       = refl
loss-zero c (s ∷ ss) (p ∷ ps) =
  cong₂ _+ℤ_ (hinge-zero (margin c s) p) (loss-zero c ss ps)

-- So it minimises the empirical hinge loss over all classifiers.
minimal : ∀ {d} (c : Classifier d) ss → All (Separates c) ss →
  ∀ c′ → loss c ss ≤ℤ loss c′ ss
minimal c ss ps c′ with loss-nonnegative c′ ss
... | n , e rewrite loss-zero c ss ps | e = +≤+ z≤n

_&&_ : Bool → Bool → Bool
true  && b = b
false && b = false

check : ∀ {d} → Classifier d → List (Sample d) → Bool
check c []       = true
check c (s ∷ ss) = leqℤ (pos 1) (margin c s) && check c ss

-- The check is sound: when it says yes, every margin is at least 1.
check-sound : ∀ {d} (c : Classifier d) ss → check c ss ≡ true → All (Separates c) ss
check-sound c []       e = []
check-sound c (s ∷ ss) e = go (leqℤ (pos 1) (margin c s)) refl e
  where
    go : (b : Bool) → leqℤ (pos 1) (margin c s) ≡ b → b && check c ss ≡ true →
         All (Separates c) (s ∷ ss)
    go true  p q = leqℤ-sound (pos 1) (margin c s) p ∷ check-sound c ss q

------------------------------------------------------------------------
-- Training by the margin perceptron, computed

-- Positive and negative samples in the plane.
neg₁ : Int
neg₁ = negsuc 0

samples : List (Sample 2)
samples =
    (pos 2 ∷ pos 3 ∷ []) ↦ pos 1
  ∷ (pos 3 ∷ pos 3 ∷ []) ↦ pos 1
  ∷ (pos 3 ∷ pos 1 ∷ []) ↦ pos 1
  ∷ (pos 4 ∷ pos 2 ∷ []) ↦ pos 1
  ∷ (pos 0 ∷ pos 0 ∷ []) ↦ neg₁
  ∷ (pos 1 ∷ pos 0 ∷ []) ↦ neg₁
  ∷ (pos 0 ∷ pos 1 ∷ []) ↦ neg₁
  ∷ (negsuc 0 ∷ pos 1 ∷ []) ↦ neg₁
  ∷ []

addℤ : ∀ {d} → Vec Int d → Vec Int d → Vec Int d
addℤ []      []      = []
addℤ (a ∷ u) (b ∷ v) = (a +ℤ b) ∷ addℤ u v

scaleℤ : ∀ {d} → Int → Vec Int d → Vec Int d
scaleℤ k []      = []
scaleℤ k (a ∷ u) = (k *ℤ a) ∷ scaleℤ k u

-- The classifier and one update count per sample: its dual coefficient.
record State : Set where
  constructor state
  field
    current : Classifier 2
    counts  : List Nat
    changed : Bool

-- One pass: each sample with margin below 1 moves the classifier towards
-- it, w ← w + y·x and b ← b + y.
pass : State → State
pass (state c αs _) = go samples αs (state c [] false)
  where
    go : List (Sample 2) → List Nat → State → State
    go (s ∷ ss) (α ∷ αs) (state c done ch) with leqℤ (pos 1) (margin c s)
    ... | true  = go ss αs (state c (α ∷ done) ch)
    ... | false =
      go ss αs (state (classifier (addℤ (Classifier.w c) (scaleℤ (label s) (point s)))
                                  (Classifier.b c +ℤ label s))
                      (suc α ∷ done) true)
    go _ _ (state c done ch) = state c (reverse done) ch
      where
        reverse : List Nat → List Nat
        reverse = rev []
          where
            rev : List Nat → List Nat → List Nat
            rev acc []       = acc
            rev acc (x ∷ xs) = rev (x ∷ acc) xs

train : Nat → State → State
train zero    s = s
train (suc k) s with pass s
... | s′@(state _ _ false) = s′
... | s′@(state _ _ true)  = train k s′

trained : State
trained = train 20 (state (classifier (pos 0 ∷ pos 0 ∷ []) (pos 0))
                          (0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ []) true)

svm : Classifier 2
svm = State.current trained

-- The weights and bias found.
weights : svm ≡ classifier (pos 1 ∷ pos 1 ∷ []) (negsuc 2)
weights = refl

-- Every training point is on its side with margin at least 1, so the
-- hinge loss is zero and minimal.
separates : All (Separates svm) samples
separates = check-sound svm samples refl

no-loss : loss svm samples ≡ pos 0
no-loss = loss-zero svm samples separates

-- The dual coefficients are the update counts, and the dual decision
-- function agrees with the primal one on a new point.
coefficients : State.counts trained ≡ 1 ∷ 0 ∷ 0 ∷ 0 ∷ 1 ∷ 1 ∷ 2 ∷ 0 ∷ []
coefficients = refl

-- Σᵢ αᵢ·yᵢ·xᵢ and Σᵢ αᵢ·yᵢ·⟨xᵢ, z⟩ + b in the integers.
primalℤ : List (Sample 2) → List Nat → Vec Int 2
primalℤ (s ∷ ss) (α ∷ αs) =
  addℤ (scaleℤ (pos α *ℤ label s) (point s)) (primalℤ ss αs)
primalℤ _ _ = pos 0 ∷ pos 0 ∷ []

dualℤ : List (Sample 2) → List Nat → Vec Int 2 → Int
dualℤ (s ∷ ss) (α ∷ αs) z = pos α *ℤ (label s *ℤ dotℤ (point s) z) +ℤ dualℤ ss αs z
dualℤ _ _ z = pos 0

in-span : primalℤ samples (State.counts trained) ≡ Classifier.w svm
in-span = refl

-- The point (3, 1) lies on the margin. The point (2, 3) has α = 1 but
-- margin 2: in a maximum-margin solution only points on the margin carry
-- weight, so the perceptron's answer is a separator, not the optimum.
on-margin : margin svm ((pos 3 ∷ pos 1 ∷ []) ↦ pos 1) ≡ pos 1
on-margin = refl

off-margin : margin svm ((pos 2 ∷ pos 3 ∷ []) ↦ pos 1) ≡ pos 2
off-margin = refl

dual-agrees : dualℤ samples (State.counts trained) (pos 5 ∷ negsuc 1 ∷ []) +ℤ Classifier.b svm
            ≡ decision svm (pos 5 ∷ negsuc 1 ∷ [])
dual-agrees = refl

-- The geometric margin 1/‖w‖ = 1/√2 of the hyperplane, in floating point.
geometric-margin : primFloatDiv 1.0 (primFloatSqrt (primIntToFloat (dotℤ (Classifier.w svm) (Classifier.w svm))))
                 ≡ 0.7071067811865475
geometric-margin = refl
