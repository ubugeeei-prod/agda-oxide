{-# OPTIONS --safe --without-K #-}

module goal_domains where

open import Agda.Builtin.Equality using (_≡_; refl)

-- [path_domain] reads a relation at two fresh endpoints and then puts the
-- written operands in their place.
data Body (Atom : Set) : Set where
  first second : Body Atom
  atom : Atom → Body Atom
  apply : Body Atom → Body Atom → Body Atom

data Written (Atom : Set) : Set where
  atom : Atom → Written Atom
  apply : Written Atom → Written Atom → Written Atom

module _ {Atom : Set} where

  substitute : Body Atom → Written Atom → Written Atom → Written Atom
  substitute first left right = left
  substitute second left right = right
  substitute (atom a) left right = atom a
  substitute (apply f x) left right =
    apply (substitute f left right) (substitute x left right)

  module _ {Value : Set} (atom-value : Atom → Value)
           (application : Value → Value → Value) where

    value : Written Atom → Value
    value (atom a) = atom-value a
    value (apply f x) = application (value f) (value x)

    body-value : Body Atom → Value → Value → Value
    body-value first left right = left
    body-value second left right = right
    body-value (atom a) left right = atom-value a
    body-value (apply f x) left right =
      application (body-value f left right) (body-value x left right)

    -- The domain has the value of the relation at the operands' values.
    path-domain : ∀ body left right →
      value (substitute body left right) ≡
      body-value body (value left) (value right)
    path-domain first left right = refl
    path-domain second left right = refl
    path-domain (atom a) left right = refl
    path-domain (apply f x) left right
      rewrite path-domain f left right | path-domain x left right = refl
