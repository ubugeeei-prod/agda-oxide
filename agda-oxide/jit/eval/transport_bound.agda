{-# OPTIONS --safe --without-K #-}

module transport_bound where

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
open import glue using (Inputs; Agree; read; read-agrees; Outcome; spend)

-- A private walk delays consulting its identity table. Identities may
-- change at these early visits. Once the delay expires the continuation
-- can depend on every identity, including sharing between siblings.
data Key : Set where
  unseen : Key
  tracked : Nat → Key

key : Nat → Nat → Key
key zero id = tracked id
key (suc delay) id = unseen

-- The root is a lambda. The first live wrapper contributes a fixed
-- level and a sequence of child identities. The rest of the root's
-- selected captures follow those children. For a point the children
-- are empty. For an application they include every argument.
record Prefix : Set where
  constructor prefix
  field
    root first : Nat
    children siblings : Nat → Nat

-- The fixed solver state and all later table operations are parameters
-- of resume. A clean observation is evidence for the same continuation
-- from an empty table, with enough depth to complete.
module Walk (delay level : Nat) (inside later : Inputs)
            (resume : Key → Key → Nat → Nat → Inputs → Inputs →
                      Nat → Outcome) where

  walk : Prefix → Nat → Outcome
  walk (prefix root first xs ys) fuel =
    spend 2 fuel
      (resume (key (suc (suc delay)) root) (key (suc delay) first)
              delay level (read xs inside) (read ys later))

  reuse :
    ∀ (r f r′ f′ : Nat) (xs ys xs′ ys′ : Nat → Nat)
      (work fuel : Nat) (answer : Nat → Outcome) →
    Agree xs xs′ inside → Agree ys ys′ later →
    walk (prefix r f xs ys) fuel ≡ spend work fuel answer →
    walk (prefix r′ f′ xs′ ys′) fuel ≡ spend work fuel answer
  reuse r f r′ f′ xs ys xs′ ys′ work fuel answer children siblings observed
    rewrite read-agrees xs xs′ inside children
          | read-agrees ys ys′ later siblings = observed
