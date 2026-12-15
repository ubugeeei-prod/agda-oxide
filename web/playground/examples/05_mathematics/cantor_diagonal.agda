module cantor_diagonal where

open import Agda.Primitive using (Level; lsuc)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import Agda.Builtin.Equality using (_≡_; refl)

-- Cantor's diagonal argument. Every statement below is proved for all
-- types; nothing is only computed.
--
-- * No function A → (A → Bool) is surjective (Cantor's theorem).
-- * Hence there is no surjection ℕ → (ℕ → Bool): the infinite bit
--   sequences are uncountable.
-- * Lawvere's fixed-point theorem: if some A → (A → B) is surjective,
--   then every endomap of B has a fixed point. Cantor's theorem is the
--   case B = Bool with the fixed-point-free map `not`.
-- * No type is equivalent to its powerset A → Set (a universe-level
--   version of the same diagonal, with Russell's predicate).
-- * Every enumeration of bit sequences misses the diagonal one, which
--   is computed below for a concrete enumeration.

data ⊥ : Set where

¬_ : ∀ {a} → Set a → Set a
¬ A = A → ⊥

infix 3 ¬_

cong : ∀ {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

cong-app : ∀ {A B : Set} {f g : A → B} → f ≡ g → ∀ x → f x ≡ g x
cong-app refl x = refl

sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

not : Bool → Bool
not true  = false
not false = true

-- `not` has no fixed point.
not-no-fixpoint : ∀ b → ¬ (not b ≡ b)
not-no-fixpoint true  ()
not-no-fixpoint false ()

-- A function is surjective when every element of the codomain has a
-- preimage.
Surjective : ∀ {A B : Set} → (A → B) → Set
Surjective {A} {B} f = ∀ (y : B) → Σ A (λ x → f x ≡ y)

-- Lawvere's fixed-point theorem. The diagonal of a surjective e is hit
-- by some a, and then e a a is a fixed point of g.
lawvere : ∀ {A B : Set} (e : A → (A → B)) → Surjective e →
          ∀ (g : B → B) → Σ B (λ b → g b ≡ b)
lawvere e onto g with onto (λ x → g (e x x))
... | a , p = e a a , sym (cong-app p a)

-- Cantor's theorem: no surjection from a type to its predicates.
cantor : ∀ {A : Set} (e : A → (A → Bool)) → ¬ Surjective e
cantor e onto with lawvere e onto not
... | b , p = not-no-fixpoint b p

-- The direct diagonal argument: the diagonal sequence differs from
-- every e a at the argument a, so no a enumerates it.
diagonal : ∀ {A : Set} → (A → (A → Bool)) → (A → Bool)
diagonal e a = not (e a a)

differs : ∀ {A : Set} (e : A → (A → Bool)) (a : A) → ¬ (e a ≡ diagonal e)
differs e a p = not-no-fixpoint (e a a) (sym (cong-app p a))

-- The bit sequences are uncountable.
uncountable : ∀ (e : Nat → (Nat → Bool)) → ¬ Surjective e
uncountable = cantor

-- A concrete enumeration: the n-th sequence is true exactly at
-- positions below n.
_<ᵇ_ : Nat → Nat → Bool
_       <ᵇ zero  = false
zero    <ᵇ suc n = true
suc m   <ᵇ suc n = m <ᵇ n

below : Nat → (Nat → Bool)
below n k = k <ᵇ n

-- Its diagonal is the sequence that is true everywhere, which the
-- enumeration misses.
diagonal-of-below : ∀ k → diagonal below k ≡ true
diagonal-of-below k = cong not (irreflexive k)
  where
    irreflexive : ∀ k → (k <ᵇ k) ≡ false
    irreflexive zero    = refl
    irreflexive (suc k) = irreflexive k

missed : ∀ n → ¬ (below n ≡ diagonal below)
missed = differs below

-- Russell's form one universe up: no type of codes A has a surjective
-- decoding A → (A → Set), because the predicate "a does not satisfy
-- its own code" has no code.
data Code (A : Set) (B : A → Set₁) : Set₁ where
  _,_ : (a : A) → B a → Code A B

-- Equality of predicates lives in Set₁; transport along it.
data _≡₁_ {A : Set₁} (x : A) : A → Set₁ where
  refl₁ : x ≡₁ x

app₁ : ∀ {A : Set} {P Q : A → Set} → P ≡₁ Q → ∀ a → P a → Q a
app₁ refl₁ a p = p

app₁⁻ : ∀ {A : Set} {P Q : A → Set} → P ≡₁ Q → ∀ a → Q a → P a
app₁⁻ refl₁ a q = q

no-power-surjection : ∀ {A : Set} (e : A → (A → Set)) →
                      ¬ (∀ (P : A → Set) → Code A (λ a → e a ≡₁ P))
no-power-surjection e onto with onto (λ a → ¬ e a a)
... | r , p = self-refuting self-applies
  where
    self-refuting : ¬ e r r
    self-refuting h = app₁ p r h h

    self-applies : e r r
    self-applies = app₁⁻ p r self-refuting
