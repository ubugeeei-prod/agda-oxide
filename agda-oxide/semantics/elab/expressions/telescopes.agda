{-# OPTIONS --safe --without-K --level-universe #-}

module telescopes where

open import Agda.Primitive using (Level; lzero; lsuc)
open import Agda.Builtin.Nat using (zero; suc; _+_) renaming (Nat to ℕ)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import Agda.Builtin.Equality using (_≡_; refl)

-- The telescope of a module binds its parameters in order. Three things can
-- stand in it besides a plain parameter.

variable
  a : Level
  A B : Set a

-- 1. A generalizable variable that a parameter's type mentions becomes a
-- hidden parameter before all the written ones. A level that the type of
-- such a variable mentions is that variable's own, so the module below can
-- be used with A and B in different universes.
module Apply (f : A → B) where
  apply : A → B
  apply x = f x

two-universes : (Set → ℕ) → Set → ℕ
two-universes = Apply.apply

-- The hidden parameters stand in the order the variables are needed, each
-- level directly before the variable it belongs to.
in-order : (Set → ℕ) → Set → ℕ
in-order = Apply.apply {lsuc lzero} {Set} {lzero} {ℕ}

module Homogeneous where
  private
    variable
      Domain Codomain : Set
      R : Domain → Codomain → Set

  Reflexive : {T : Set} → (T → T → Set) → Set
  Reflexive relation = ∀ {x} → relation x x

  module Relation (point : Reflexive R) where
    diagonal : ∀ x → R x x
    diagonal x = point {x}

  diagonal-is-refl : Relation.diagonal {R = _≡_} refl 4 ≡ refl
  diagonal-is-refl = refl

-- 2. A parameter may be a pattern, with or without a name for the whole.
-- The names of the pattern are the projections of the parameter.
_×_ : Set → Set → Set
A × B = Σ A (λ _ → B)

module Parts (p@(m , n) : ℕ × ℕ) where
  sum : ℕ
  sum = m + n

  whole : ℕ × ℕ
  whole = p

parts-are-projections : ∀ (p : ℕ × ℕ) → Parts.sum p ≡ fst p + snd p
parts-are-projections p = refl

whole-is-the-parameter : ∀ (p : ℕ × ℕ) → Parts.whole p ≡ p
whole-is-the-parameter p = refl

-- 3. A module may be opened between parameters; what it brings into scope
-- is known to the parameters after it and to the body.
module Definitions (A : Set) (x : A) where
  Self : Set
  Self = x ≡ x

module Use (A : Set) (x : A) (open Definitions A x using (Self)) (p : Self) where
  it : Self
  it = p

opened-in-the-telescope : Use.it ℕ 3 refl ≡ refl
opened-in-the-telescope = refl

-- An opened submodule may refer to a variable generalized by the signature.
-- The type of the witness must use the caller's instance of that variable.
record Based : Set₁ where
  field
    Carrier : Set
    elem : Carrier

record Wrapped (base : Based) : Set where
  field
    index : ℕ
  module Elem where
    open Based base public using (Carrier; elem)

variable source : Based

keep : (r : Wrapped source) (open Wrapped r using (module Elem)) →
       ℕ → Elem.elem ≡ Elem.elem → Based.elem source ≡ Based.elem source
keep r n proof = proof

nat : Based
nat = record { Carrier = ℕ ; elem = zero }

wrapped : Wrapped nat
wrapped = record { index = zero }

opened-with-generalization : keep wrapped zero refl ≡ refl
opened-with-generalization = refl

-- How many hidden parameters a telescope gains: one for each variable its
-- types mention, and one for each level that the type of such a variable
-- mentions. Variables are counted once however often they are mentioned;
-- levels are counted for each variable.
gained : (variables levels-each : ℕ) → ℕ
gained zero levels-each = zero
gained (suc variables) levels-each = suc (levels-each + gained variables levels-each)

-- Apply above gains four: A and B, with one level each.
apply-gains : gained 2 1 ≡ 4
apply-gains = refl

-- With no levels in their types, the variables alone are gained.
+-zero : ∀ n → n + 0 ≡ n
+-zero zero = refl
+-zero (suc n) rewrite +-zero n = refl

no-levels : ∀ n → gained n 0 ≡ n
no-levels zero = refl
no-levels (suc n) rewrite no-levels n = refl

-- The two levels share one domain. The applications below
-- instantiate them at distinct levels and compute the first argument.
module Levels {ℓ k : _} (X : Set ℓ) (Y : Set k) where
  left : X → Y → X
  left x y = x

first : {ℓ k : _} {X : Set ℓ} {Y : Set k} → X → Y → X
first {ℓ} {k} {X} {Y} = Levels.left {ℓ} {k} X Y

distinct-levels : first 2 ℕ ≡ 2
distinct-levels = refl

-- A length that only the type of a parameter mentions belongs to that
-- parameter. The same name in a declaration of the module is a new variable,
-- so a client can choose it apart from the parameter's length.
data Vec : ℕ → Set where
  [] : Vec 0
  _∷_ : ∀ {n} → ℕ → Vec n → Vec (suc n)

private variable
  n : ℕ
  xs : Vec n

data Labels : Vec n → Set → Set₁ where
  labels : {A : Set} → Labels xs A

module Nested {A} (names : Labels xs A) where
  length : Vec n → ℕ
  length {n = n} _ = n

apart : Nested.length (labels {xs = []} {A = ℕ}) (0 ∷ []) ≡ 1
apart = refl
