{-# OPTIONS --safe --without-K #-}

module generalized_dependencies where

open import Agda.Primitive using (Level; lzero; lsuc; _⊔_)
open import Agda.Builtin.Nat using (zero; suc; _+_; _<_) renaming (Nat to ℕ)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)

module EndpointLevel where
  private
    variable
      a b : Level
      A : Set a
      x y : A
      xy : x ≡ y

  id : A → A
  id t = t
  symm : x ≡ y → y ≡ x
  symm refl = refl
  subst : (P : A → Set b) → x ≡ y → P x → P y
  subst P refl z = z
  opaque
    law : symm xy ≡ subst (λ z → x ≡ z → z ≡ x) xy id xy
    law {xy = refl} = refl

module WrittenArguments where
  module Names where
    variable
      A : Set
      x : A
  open Names using (A; x)
  open Names using () renaming (x to other)
  variable
    y : A
    xy : x ≡ y

  ident : {B : Set} → B → B
  ident v = v

  alias : ident {B = x ≡ x} ≡ ident {B = other ≡ other}
  alias = refl

  shared : ident {B = x ≡ y} xy ≡ ident {B = x ≡ y} xy
  shared = refl

module IndependentFamily where
  variable
    ℓ : Level
    A B : Set ℓ
    P : A → Set ℓ
    x y : A
    f : (x : A) → P x
    xy : x ≡ y

  cong : ∀ {a b} {A : Set a} {B : Set b} {x y : A}
         (f : A → B) → x ≡ y → f x ≡ f y
  cong f refl = refl
  under-binder : (u : A) → cong f xy ≡ cong f xy
  under-binder u = refl

-- A variable with a solved length can still carry a fresh predecessor.
-- The constructor target determines this predecessor before abstraction.
module InheritedPredecessor (T : ℕ → Set) (lam : ∀ {n} → T (suc n) → T n) where
  variable
    k : ℕ
    t : T k

  data Head {n : ℕ} : T n → Set where
    intro : Head (lam t)

  at-length : ∀ {n} (body : T (suc n)) → Head (lam body)
  at-length body = intro {t = body}

  determines-length : ∀ {m n : ℕ} → suc m ≡ suc n → m ≡ n
  determines-length refl = refl

-- The input pair is mentioned left to right. Its right component is
-- fixed first by ev, before the left component is introduced by curry.
module Inherited
  (O : Set) (pair pow : O → O → O) (Hom : O → O → Set)
  (ev : {b a : O} → Hom (pair (pow b a) a) b)
  (curry : {c a b : O} → Hom (pair c a) b → Hom c (pow b a))
  (ident : {a : O} → Hom a a)
  (tensor : {a b c d : O} → Hom a b → Hom c d → Hom (pair a c) (pair b d))
  (compose : {a b c : O} → Hom b c → Hom a b → Hom a c) where
  data Rel {a b : O} (x y : Hom a b) : Set where
    witness : Rel x y

  variable
    X Y : O
    f : Hom X Y

  proof : Rel (compose ev (tensor (curry f) ident)) f
  proof = witness

  ordered : (x y z : O) (g : Hom (pair x y) z) →
            Rel (compose ev (tensor (curry g) ident)) g
  ordered x y z g = proof {z} {y} {x} {g}

  computes : (x y z : O) (g : Hom (pair x y) z) →
             ordered x y z g ≡ witness
  computes x y z g = refl

-- The index of T must precede k. The independent u still follows k.
module LaterIndex where
  data T (m : ℕ) : Set where
  data R (v : ℕ) {A : Set} {m : ℕ} (f : A → T m) (u : ℕ) : Set where
    done : R v f u
  variable
    u v : ℕ
    U V : Set
    k : U → V
  test : R v k u
  test {v = v} {k = k} {u = u} = done

  computes : (g : ℕ → T 3) → test {9} {ℕ} {3} {g} {11} ≡ done
  computes g = refl

module IndexedRelation where
  private
    variable
      a b c ℓ : Level
      A : Set a
      B : Set b
      R : A → B → Set ℓ

  infixr 5 _∷_

  data Pointwise {A : Set a} {B : Set b} (R : A → B → Set ℓ) : List A → List B → Set (a ⊔ b ⊔ ℓ) where
    [] : Pointwise R [] []
    _∷_ : ∀ {x y xs ys} → R x y → Pointwise R xs ys → Pointwise R (x ∷ xs) (y ∷ ys)

  -- Once R is generalized, the head R determines the indices of rel.
  fold : (P : ∀ {xs ys} → Pointwise R xs ys → Set c) →
         (∀ {x y xs ys} {tail : Pointwise R xs ys} → (rel : R x y) → P tail → P (rel ∷ tail)) →
         P [] → ∀ {xs ys} (proof : Pointwise R xs ys) → P proof
  fold P step base [] = base
  fold P step base (rel ∷ tail) = step rel (fold P step base tail)

  one : fold {R = _≡_} (λ _ → ℕ) (λ _ count → suc count) 0 ((refl {x = 3}) ∷ []) ≡ 1
  one = refl
