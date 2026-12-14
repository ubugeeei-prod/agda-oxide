{-# OPTIONS --safe --without-K #-}

-- Validators: functions from raw input to a validated, refined value.
--
-- A check parses its input into a value whose type carries the property it
-- established, so later code never checks again. `both` and `each` run
-- independent checks and keep all of their errors; `_>=>_` runs a check on
-- the result of another and stops at the first failure.
module validation.validator where

open import prelude.bool using (Bool; true; false; T)
open import prelude.equality using (_≡_; refl; sym; trans; cong; cong₂)
open import prelude.list using (List; []; _∷_; _++_; length; ++-assoc; ++-identityʳ)
open import prelude.logic using (Σ; _×_; _,_; tt)
open import prelude.nat using (ℕ; zero; suc; _≤ᵇ_)
open import prelude.string using (String; to-list)
open import validation.core using
  (Validation; failure; success; errors; map; _⊛_; _>>=_; errors-⊛)

Validator : Set → Set → Set → Set
Validator E A B = A → Validation E B

module _ {E : Set} where

  -- Accept the values a test accepts, refined with the test's result.
  check : ∀ {A} (p : A → Bool) → E → Validator E A (Σ A (λ a → T (p a)))
  check p e a = decide (p a) refl
    where
    decide : (b : Bool) → p a ≡ b → Validation E (Σ _ (λ a → T (p a)))
    decide true eq = success (a , subst-T eq)
      where
      subst-T : p a ≡ true → T (p a)
      subst-T eq′ = from (p a) eq′
        where
        from : (b : Bool) → b ≡ true → T b
        from true _ = tt
    decide false _ = failure e []

  -- Run two checks on one input and keep both results, or all errors.
  both : ∀ {A B C} → Validator E A B → Validator E A C → Validator E A (B × C)
  both v w a = map _,_ (v a) ⊛ w a

  -- Feed the result of one check to the next.
  infixr 5 _>=>_

  _>=>_ : ∀ {A B C} → Validator E A B → Validator E B C → Validator E A C
  (v >=> w) a = v a >>= w

  -- Check every element and keep every element's errors.
  each : ∀ {A B} → Validator E A B → Validator E (List A) (List B)
  each v [] = success []
  each v (a ∷ as) = map _∷_ (v a) ⊛ each v as

  ----------------------------------------------------------------------
  -- Laws

  errors-map : ∀ {A B} (f : A → B) (u : Validation E A) →
    errors (map f u) ≡ errors u
  errors-map f (failure _ _) = refl
  errors-map f (success _) = refl

  both-errors : ∀ {A B C} (v : Validator E A B) (w : Validator E A C) a →
    errors (both v w a) ≡ errors (v a) ++ errors (w a)
  both-errors v w a =
    trans (errors-⊛ (map _,_ (v a)) (w a))
      (cong (_++ errors (w a)) (errors-map _,_ (v a)))

  all-errors : ∀ {A B} → Validator E A B → List A → List E
  all-errors v [] = []
  all-errors v (a ∷ as) = errors (v a) ++ all-errors v as

  -- The errors of a list are the errors of its elements, in order.
  each-errors : ∀ {A B} (v : Validator E A B) as →
    errors (each v as) ≡ all-errors v as
  each-errors v [] = refl
  each-errors v (a ∷ as) =
    trans (errors-⊛ (map _∷_ (v a)) (each v as))
      (cong₂ _++_ (errors-map _∷_ (v a)) (each-errors v as))

  >=>-assoc : ∀ {A B C D} (u : Validator E A B) (v : Validator E B C)
    (w : Validator E C D) a → ((u >=> v) >=> w) a ≡ (u >=> (v >=> w)) a
  >=>-assoc u v w a = bind-assoc (u a)
    where
    bind-assoc : ∀ m → ((m >>= v) >>= w) ≡ (m >>= λ b → v b >>= w)
    bind-assoc (failure _ _) = refl
    bind-assoc (success _) = refl


------------------------------------------------------------------------
-- Text

non-empty : String → Bool
non-empty s = nonempty (to-list s)
  where
  nonempty : ∀ {A : Set} → List A → Bool
  nonempty [] = false
  nonempty (_ ∷ _) = true

at-most : ℕ → String → Bool
at-most n s = length (to-list s) ≤ᵇ n
