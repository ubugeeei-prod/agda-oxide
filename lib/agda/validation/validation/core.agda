{-# OPTIONS --safe --without-K #-}

-- Applicative validation: independent checks report all of their errors.
--
-- `Validation E A` is a success with a value or a failure with a nonempty
-- list of errors. Applying a failed function to a failed argument keeps both
-- lists of errors, in order, so a form reports every field that is wrong at
-- once. `_>>=_` short-circuits instead, for checks that need an earlier
-- result. The applicative and functor laws hold, and `not-from-bind` shows
-- that `_⊛_` is not the application that `_>>=_` induces.
module validation.core where

open import prelude.equality using (_≡_; refl; sym; trans; cong)
open import prelude.list using (List; []; _∷_; _++_; ++-assoc; ++-identityʳ)
open import prelude.logic using (¬_)

data Validation (E A : Set) : Set where
  failure : E → List E → Validation E A
  success : A → Validation E A

module _ {E : Set} where

  -- Every error, in the order the checks ran.
  errors : ∀ {A} → Validation E A → List E
  errors (failure e es) = e ∷ es
  errors (success _) = []

  map : ∀ {A B} → (A → B) → Validation E A → Validation E B
  map f (failure e es) = failure e es
  map f (success x) = success (f x)

  pure : ∀ {A} → A → Validation E A
  pure = success

  infixl 5 _⊛_

  -- Apply, accumulating the errors of both sides.
  _⊛_ : ∀ {A B} → Validation E (A → B) → Validation E A → Validation E B
  success f ⊛ success x = success (f x)
  success _ ⊛ failure e es = failure e es
  failure e es ⊛ success _ = failure e es
  failure e es ⊛ failure e′ es′ = failure e (es ++ e′ ∷ es′)

  infixl 2 _>>=_

  -- Sequence a check that needs the previous result. The first failure
  -- stops the chain.
  _>>=_ : ∀ {A B} → Validation E A → (A → Validation E B) → Validation E B
  failure e es >>= _ = failure e es
  success x >>= f = f x

  ----------------------------------------------------------------------
  -- Error accumulation

  errors-⊛ : ∀ {A B} (u : Validation E (A → B)) (v : Validation E A) →
    errors (u ⊛ v) ≡ errors u ++ errors v
  errors-⊛ (success _) (success _) = refl
  errors-⊛ (success _) (failure _ _) = refl
  errors-⊛ (failure e es) (success _) =
    cong (e ∷_) (sym (++-identityʳ es))
  errors-⊛ (failure _ _) (failure _ _) = refl

  data Succeeded {A B : Set} :
      Validation E (A → B) → Validation E A → B → Set where
    both : ∀ f x → Succeeded (success f) (success x) (f x)

  -- A combination succeeds only when both sides succeed.
  ⊛-success : ∀ {A B} (u : Validation E (A → B)) (v : Validation E A) {z} →
    u ⊛ v ≡ success z →
    Succeeded u v z
  ⊛-success (success f) (success x) refl = both f x
  ⊛-success (success _) (failure _ _) ()
  ⊛-success (failure _ _) (success _) ()
  ⊛-success (failure _ _) (failure _ _) ()

  ----------------------------------------------------------------------
  -- Functor and applicative laws

  map-id : ∀ {A} (v : Validation E A) → map (λ x → x) v ≡ v
  map-id (failure _ _) = refl
  map-id (success _) = refl

  map-∘ : ∀ {A B C} (g : B → C) (f : A → B) (v : Validation E A) →
    map (λ x → g (f x)) v ≡ map g (map f v)
  map-∘ g f (failure _ _) = refl
  map-∘ g f (success _) = refl

  identity : ∀ {A} (v : Validation E A) → pure (λ x → x) ⊛ v ≡ v
  identity (failure _ _) = refl
  identity (success _) = refl

  homomorphism : ∀ {A B} (f : A → B) (x : A) → pure f ⊛ pure x ≡ pure (f x)
  homomorphism f x = refl

  interchange : ∀ {A B} (u : Validation E (A → B)) (y : A) →
    u ⊛ pure y ≡ pure (λ f → f y) ⊛ u
  interchange (failure _ _) y = refl
  interchange (success _) y = refl

  composition : ∀ {A B C} (u : Validation E (B → C)) (v : Validation E (A → B))
    (w : Validation E A) →
    pure (λ g f x → g (f x)) ⊛ u ⊛ v ⊛ w ≡ u ⊛ (v ⊛ w)
  composition (success _) (success _) (success _) = refl
  composition (success _) (success _) (failure _ _) = refl
  composition (success _) (failure _ _) (success _) = refl
  composition (success _) (failure _ _) (failure _ _) = refl
  composition (failure _ _) (success _) (success _) = refl
  composition (failure _ _) (success _) (failure _ _) = refl
  composition (failure _ _) (failure _ _) (success _) = refl
  composition (failure e es) (failure e′ es′) (failure e″ es″) =
    cong (failure e) (++-assoc es (e′ ∷ es′) (e″ ∷ es″))

  ----------------------------------------------------------------------
  -- Accumulation is not the application of the short-circuiting bind

  ap-from-bind : ∀ {A B} → Validation E (A → B) → Validation E A →
    Validation E B
  ap-from-bind u v = u >>= λ f → v >>= λ x → pure (f x)

  -- The two applications differ as soon as both sides fail: the bind keeps
  -- only the first error.
  not-from-bind : ∀ {A B : Set} (e e′ : E) →
    ¬ (_⊛_ {A = A} {B = B} (failure e []) (failure e′ []) ≡
       ap-from-bind {A = A} (failure e []) (failure e′ []))
  not-from-bind e e′ ()

