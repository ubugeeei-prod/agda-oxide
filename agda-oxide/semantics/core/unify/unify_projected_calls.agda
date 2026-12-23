{-# OPTIONS --safe --without-K #-}

module unify_projected_calls where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import Agda.Builtin.Unit using (⊤; tt)

record Pair (A : Set) : Set where
  constructor pair
  field first second : A

open Pair using (first)

transport : {A : Set} (B : A → Set) {x y : A} → x ≡ y → B x → B y
transport B refl z = z

-- The proposed reflexivity solution must reproduce the observed field.
forward : {A : Set} (B : A → Set) (x : A) (s t : B x) →
          first (transport (λ y → Pair (B y)) {x} refl (pair s t)) ≡ s
forward B x s t = refl

-- A wrapper supplies arguments to a builder. Later arguments can depend
-- on earlier ones, so the comparison of each tail uses the head equality.
data Telescope : Set₁ where
  done : Telescope
  bind : (A : Set) → (A → Telescope) → Telescope

Spine : Telescope → Set
Spine done = ⊤
Spine (bind A B) = Σ A (λ x → Spine (B x))

data Matches : (t : Telescope) → Spine t → Spine t → Set₁ where
  stop : Matches done tt tt
  step : ∀ {A} {B : A → Telescope} {x y : A}
           {xs : Spine (B x)} {ys : Spine (B y)}
           (p : x ≡ y) → Matches (B y) (transport (λ z → Spine (B z)) p xs) ys →
           Matches (bind A B) (x , xs) (y , ys)

same-spine : ∀ {t} {xs ys : Spine t} → Matches t xs ys → xs ≡ ys
same-spine stop = refl
same-spine (step refl rest) rewrite same-spine rest = refl

-- Congruence discharges the images without assuming injectivity.
wrapped : ∀ {t} {X R : Set} (expand : X → Spine t)
            (build : Spine t → R) (wrapper : X → R) (x : X) (ys : Spine t) →
            wrapper x ≡ build (expand x) → Matches t (expand x) ys →
            wrapper x ≡ build ys
wrapped expand build wrapper x ys unfolds args
  rewrite unfolds | same-spine args = refl

-- A trial may have solved variables shared by several inputs. Compare
-- the whole telescope in that one store, including positions skipped
-- during inference. The result type itself can depend on the inputs.
module AfterSolve {Store : Set} {t : Telescope}
                  (left right : Store → Spine t)
                  (Result : Spine t → Set)
                  (build : (xs : Spine t) → Result xs) where
  image : Spine t → Σ (Spine t) Result
  image xs = xs , build xs

  recheck : (s : Store) → Matches t (left s) (right s) →
            image (left s) ≡ image (right s)
  recheck s inputs rewrite same-spine inputs = refl

  -- The equality is usable under any further observation of the result.
  observe : {A : Set} (use : Σ (Spine t) Result → A) (s : Store) →
            Matches t (left s) (right s) →
            use (image (left s)) ≡ use (image (right s))
  observe use s inputs rewrite recheck s inputs = refl
