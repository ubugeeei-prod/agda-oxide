{-# OPTIONS --safe --without-K #-}

module lambda_waits where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)

-- A lambda's domain is unknown until some operand of the enclosing
-- application settles it. The body is checked against the domain.
module Order (Type Body Term : Set) (check : Type → Body → Term) where
  data Step : Set where
    waits : Body → Step
    done : Term → Step

  start : Maybe Type → Body → Step
  start nothing body = waits body
  start (just domain) body = done (check domain body)

  resume : Type → Step → Step
  resume domain (waits body) = done (check domain body)
  resume domain (done term) = done term

  -- Waiting gives the term that a known domain gives at once,
  same : ∀ domain body →
    resume domain (start nothing body) ≡ start (just domain) body
  same domain body = refl

  -- and a lambda that did not wait is not checked again.
  once : ∀ domain later body →
    resume later (start (just domain) body) ≡ start (just domain) body
  once domain later body = refl

  -- Guessing a domain instead is right only when the guess is the domain
  -- that the operand settles, for a check that tells the two apart.
  guess : Type → Body → Step
  guess guessed body = start (just guessed) body

  done-injective : ∀ {x y} → done x ≡ done y → x ≡ y
  done-injective refl = refl

  guess-right : (∀ {a b body} → check a body ≡ check b body → a ≡ b) →
    ∀ guessed domain body →
    guess guessed body ≡ resume domain (start nothing body) → guessed ≡ domain
  guess-right separates guessed domain body same-step =
    separates (done-injective same-step)
