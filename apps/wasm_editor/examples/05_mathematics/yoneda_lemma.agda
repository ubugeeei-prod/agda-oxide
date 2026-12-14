module yoneda_lemma where

open import Agda.Primitive using (Level; lsuc; lzero; _⊔_)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Unit using (⊤; tt)
open import Agda.Builtin.Equality using (_≡_; refl)

-- The Yoneda lemma for presheaves on a category, with a full proof.
--
-- Morphisms of the category are compared by propositional equality, and
-- presheaves take values in Agda's types. Agda has no function
-- extensionality without postulates, so equalities of functions are
-- stated pointwise: two natural transformations are equal (≋) when
-- their components agree on every element, and functor laws hold for
-- every element. With that reading, everything below is proved:
--
-- * the Yoneda bijection Nat(よ A, F) ≅ F A, both round trips;
-- * its naturality in the presheaf F and in the object A;
-- * the Yoneda embedding is fully faithful, Nat(よ A, よ B) ≅ Hom A B;
-- * Cayley's theorem for the monoid (ℕ, +, 0) as an instance: every
--   natural transformation of its one representable presheaf is
--   addition of a fixed number.

sym : ∀ {a} {A : Set a} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

trans : ∀ {a} {A : Set a} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

cong : ∀ {a b} {A : Set a} {B : Set b} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

-- A category whose laws hold as equalities of morphisms.
record Category (o h : Level) : Set (lsuc (o ⊔ h)) where
  infixr 9 _∘_
  field
    Obj       : Set o
    Hom       : Obj → Obj → Set h
    id        : ∀ {A} → Hom A A
    _∘_       : ∀ {A B C} → Hom B C → Hom A B → Hom A C
    identityˡ : ∀ {A B} (f : Hom A B) → id ∘ f ≡ f
    identityʳ : ∀ {A B} (f : Hom A B) → f ∘ id ≡ f
    assoc     : ∀ {A B C D} (f : Hom A B) (g : Hom B C) (h : Hom C D) →
                (h ∘ g) ∘ f ≡ h ∘ (g ∘ f)

module Yoneda {o h} (𝒞 : Category o h) where
  open Category 𝒞 using (Obj; Hom; id; _∘_; identityˡ; identityʳ; assoc)

  -- A presheaf: a contravariant functor into types. Its laws hold at
  -- every element.
  record Presheaf : Set (o ⊔ lsuc h) where
    field
      F₀   : Obj → Set h
      F₁   : ∀ {X Y} → Hom X Y → F₀ Y → F₀ X
      F-id : ∀ {X} (x : F₀ X) → F₁ id x ≡ x
      F-∘  : ∀ {X Y Z} (f : Hom X Y) (g : Hom Y Z) (x : F₀ Z) →
             F₁ (g ∘ f) x ≡ F₁ f (F₁ g x)

  open Presheaf using (F₀; F₁; F-id; F-∘)

  -- A natural transformation between presheaves.
  record Nat-trans (F G : Presheaf) : Set (o ⊔ h) where
    constructor nat
    field
      η       : ∀ X → F₀ F X → F₀ G X
      natural : ∀ {X Y} (f : Hom X Y) (x : F₀ F Y) →
                η X (F₁ F f x) ≡ F₁ G f (η Y x)

  open Nat-trans using (η; natural)

  -- Natural transformations are equal when their components agree.
  infix 4 _≋_
  _≋_ : ∀ {F G} → Nat-trans F G → Nat-trans F G → Set (o ⊔ h)
  α ≋ β = ∀ X x → η α X x ≡ η β X x

  -- Vertical composition.
  _⊙_ : ∀ {F G H} → Nat-trans G H → Nat-trans F G → Nat-trans F H
  _⊙_ {F} {G} {H} θ α = nat (λ X x → η θ X (η α X x)) λ f x →
    trans (cong (η θ _) (natural α f x)) (natural θ f (η α _ x))

  -- The presheaf represented by A: the morphisms into A, acted on by
  -- precomposition.
  よ : Obj → Presheaf
  よ A = record
    { F₀ = λ X → Hom X A ; F₁ = λ f g → g ∘ f
    ; F-id = identityʳ ; F-∘ = λ f g x → sym (assoc f g x) }

  module _ {A : Obj} {F : Presheaf} where
    -- The Yoneda map: evaluate at the identity.
    to : Nat-trans (よ A) F → F₀ F A
    to α = η α A id

    -- Its inverse: an element a determines the transformation sending
    -- f : X → A to the restriction of a along f.
    from : F₀ F A → Nat-trans (よ A) F
    from a = nat (λ X f → F₁ F f a) λ f g → F-∘ F f g a

    to-from : ∀ a → to (from a) ≡ a
    to-from a = F-id F a

    -- The transformation α is determined by α A id: naturality at f
    -- applied to id gives α X (id ∘ f) ≡ F f (α A id).
    from-to : ∀ α → from (to α) ≋ α
    from-to α X f = trans (sym (natural α f id)) (cong (η α X) (identityˡ f))

  -- Naturality in the presheaf: to commutes with postcomposition.
  to-natural-F : ∀ {A F G} (θ : Nat-trans F G) (α : Nat-trans (よ A) F) →
                 to (θ ⊙ α) ≡ η θ A (to α)
  to-natural-F θ α = refl

  -- Naturality in the object: precomposing with よ k corresponds to
  -- restricting along k.
  よ₁ : ∀ {A B} → Hom B A → Nat-trans (よ B) (よ A)
  よ₁ k = nat (λ X f → k ∘ f) λ f g → sym (assoc f g k)

  to-natural-A : ∀ {A B F} (k : Hom B A) (α : Nat-trans (よ A) F) →
                 to (α ⊙ よ₁ k) ≡ F₁ F k (to α)
  to-natural-A {F = F} k α =
    trans (cong (η α _) (identityʳ k))
          (trans (cong (η α _) (sym (identityˡ k))) (natural α k id))

  -- The Yoneda embedding is fully faithful: natural transformations
  -- between representables are exactly morphisms.
  full : ∀ {A B} (α : Nat-trans (よ A) (よ B)) → よ₁ (to α) ≋ α
  full α = from-to α

  faithful : ∀ {A B} (k : Hom A B) → to (よ₁ k) ≡ k
  faithful k = identityʳ k

-- The monoid (ℕ, +, 0) as a category with one object.

+-identityʳ : ∀ n → n + 0 ≡ n
+-identityʳ zero    = refl
+-identityʳ (suc n) = cong suc (+-identityʳ n)

+-assoc : ∀ a b c → (a + b) + c ≡ a + (b + c)
+-assoc zero    b c = refl
+-assoc (suc a) b c = cong suc (+-assoc a b c)

Additive : Category lzero lzero
Additive = record
  { Obj = ⊤ ; Hom = λ _ _ → Nat ; id = 0 ; _∘_ = λ g f → g + f
  ; identityˡ = λ f → refl ; identityʳ = +-identityʳ
  ; assoc = λ f g h → +-assoc h g f }

module OnNumbers where
  open Yoneda Additive using (よ; Nat-trans; to; from; from-to)

  -- Cayley's theorem for ℕ: a natural transformation of the one
  -- representable presheaf adds the number it sends 0 to.
  cayley : ∀ (α : Nat-trans (よ tt) (よ tt)) n → Nat-trans.η α tt n ≡ to α + n
  cayley α n = sym (from-to α tt n)

  -- The transformation of 5 adds 5, by computation.
  adds-five : Nat-trans.η (from {F = よ tt} 5) tt 3 ≡ 8
  adds-five = refl

-- Types and functions form a category whose laws hold by definition.
Types : Category (lsuc lzero) lzero
Types = record
  { Obj = Set ; Hom = λ A B → A → B ; id = λ x → x ; _∘_ = λ g f x → g (f x)
  ; identityˡ = λ f → refl ; identityʳ = λ f → refl ; assoc = λ f g h → refl }

-- On Types, an element of F A is recovered from any natural family
-- of maps (X → A) → F X. Here F is the presheaf of predicates X → Bool,
-- and the element is the predicate the family assigns to the identity.
module OnTypes where
  open Yoneda Types using (Presheaf; to; from)

  Predicates : Presheaf
  Predicates = record
    { F₀ = λ X → X → Bool ; F₁ = λ f p x → p (f x)
    ; F-id = λ p → refl ; F-∘ = λ f g p → refl }

  is-zero : Nat → Bool
  is-zero zero    = true
  is-zero (suc _) = false

  recovered : to {F = Predicates} (from is-zero) 0 ≡ true
  recovered = refl
