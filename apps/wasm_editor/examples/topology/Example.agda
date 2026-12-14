module Example where

open import Agda.Primitive using (Level)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import Agda.Builtin.Unit using (⊤; tt)
open import Agda.Builtin.Equality using (_≡_; refl)

data ⊥ : Set where

¬_ : ∀ {ℓ : Level} → Set ℓ → Set ℓ
¬ A = A → ⊥

record _×_ (A B : Set) : Set where
  constructor _,_
  field
    fst : A
    snd : B

-- A subset of X is a predicate on X.
Subset : Set → Set₁
Subset X = X → Set

-- A topology picks out the open subsets. It contains the whole space and
-- the empty set, and it is closed under binary intersections and under
-- unions of arbitrary families.
record Space : Set₂ where
  field
    Point   : Set
    Open    : Subset Point → Set
    whole   : Open (λ _ → ⊤)
    empty   : Open (λ _ → ⊥)
    meet    : ∀ {U V} → Open U → Open V → Open (λ x → U x × V x)
    union   : ∀ {I : Set} (U : I → Subset Point) →
              (∀ i → Open (U i)) → Open (λ x → Σ I (λ i → U i x))

open Space using (Point; Open)

-- A map is continuous when the preimage of every open set is open.
Continuous : (X Y : Space) → (Point X → Point Y) → Set₁
Continuous X Y f = ∀ U → Open Y U → Open X (λ x → U (f x))

-- Identities and composites of continuous maps are continuous.
id-continuous : ∀ X → Continuous X X (λ x → x)
id-continuous X U open-U = open-U

∘-continuous : ∀ X Y Z (f : Point X → Point Y) (g : Point Y → Point Z) →
               Continuous X Y f → Continuous Y Z g → Continuous X Z (λ x → g (f x))
∘-continuous X Y Z f g cf cg U open-U = cf (λ y → U (g y)) (cg U open-U)

-- The discrete topology: every subset is open. Every map out of it is
-- continuous.
Discrete : Set → Space
Discrete A = record
  { Point = A ; Open = λ _ → ⊤
  ; whole = tt ; empty = tt ; meet = λ _ _ → tt ; union = λ _ _ → tt }

from-discrete : ∀ A Y (f : A → Point Y) → Continuous (Discrete A) Y f
from-discrete A Y f U _ = tt

-- The Sierpiński space has two points, false below true. A subset is open
-- when it is upward closed: if it contains false, it contains true.
Sierpiński : Space
Sierpiński = record
  { Point = Bool ; Open = λ U → U false → U true
  ; whole = λ _ → tt ; empty = λ z → z
  ; meet  = λ u v p → u (_×_.fst p) , v (_×_.snd p)
  ; union = λ U opens p → Σ-map {U = U} opens p }
  where
  Σ-map : ∀ {I : Set} {U : I → Subset Bool} → (∀ i → U i false → U i true) →
          Σ I (λ i → U i false) → Σ I (λ i → U i true)
  Σ-map opens (i , p) = i , opens i p

-- Every constant map into any space is continuous from the Sierpiński space.
constant : ∀ Y (c : Point Y) → Continuous Sierpiński Y (λ _ → c)
constant Y c U _ held = held

not : Bool → Bool
not true  = false
not false = true

-- Swapping the two points is not continuous: the preimage of the open set
-- {true} is {false}, which is not upward closed.
false≢true : false ≡ true → ⊥
false≢true ()

not-discontinuous : ¬ Continuous Sierpiński Sierpiński not
not-discontinuous continuous =
  false≢true (continuous (λ b → b ≡ true) (λ _ → refl) refl)

-- A map from the space to itself is continuous exactly when it is monotone.
Monotone : (Bool → Bool) → Set
Monotone f = f false ≡ true → f true ≡ true

continuous→monotone : ∀ f → Continuous Sierpiński Sierpiński f → Monotone f
continuous→monotone f continuous = continuous (λ b → b ≡ true) (λ _ → refl)

monotone→continuous : ∀ f → Monotone f → Continuous Sierpiński Sierpiński f
monotone→continuous f mono U open-U = lift (f false) (f true) mono
  where
  lift : ∀ a b → (a ≡ true → b ≡ true) → U a → U b
  lift true  true  _ u = u
  lift true  false m u with m refl
  ... | ()
  lift false true  _ u = open-U u
  lift false false _ u = u
