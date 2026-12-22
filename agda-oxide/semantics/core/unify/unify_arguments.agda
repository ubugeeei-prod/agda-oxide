{-# OPTIONS --safe --without-K #-}

module unify_arguments where

open import Agda.Builtin.Nat using (zero; suc; _+_) renaming (Nat to ℕ)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_)

trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl proof = proof

cong : ∀ {A B : Set} (f : A → B) {x y} → x ≡ y → f x ≡ f y
cong f refl = refl

-- Only a call to clauses is finally stuck. Upstream binds _+_ as a
-- primitive and treats its stuck calls as matchable, so the motive
-- λ x → Q x _ over n + d stays unsolved and the declaration is rejected
-- (.x/fixtures/owned/rejected/metas/stuck_sum_motive.agda). The same
-- motive over a clause-defined addition prunes its argument and solves
-- the unknown.
module StuckArguments where
  plus : ℕ → ℕ → ℕ
  plus zero m = m
  plus (suc n) m = suc (plus n m)

  subst : (P : ℕ → Set) {x y : ℕ} → x ≡ y → P x → P y
  subst P refl p = p

  prune-stuck-call : (n d t : ℕ) → plus n d ≡ plus d n →
                     (Q : ℕ → ℕ → Set) → Q (plus n d) t → Q (plus d n) t
  prune-stuck-call n d t e Q q = subst (λ x → Q x _) e q

  -- An eta record constructor of variables is inverted through its
  -- projections. A data constructor can be matched on instead, so
  -- .x/fixtures/owned/rejected/metas/successor_family.agda leaves its
  -- family open.
  uncurry : {C : Σ ℕ (λ _ → ℕ) → Set} →
            ((x y : ℕ) → C (x , y)) → (p : Σ ℕ (λ _ → ℕ)) → C p
  uncurry f (x , y) = f x y

  pair-sum : (x y : ℕ) → uncurry _+_ (x , y) ≡ x + y
  pair-sum x y = refl

-- An irrelevant argument can be replaced by any value of its type. Its
-- variables are never definitely rigid, so (.x/fixtures/owned/rejected/
-- metas/irrelevant_rigid_argument.agda) cannot prune P x for an
-- irrelevant P, while a relevant Q x is pruned below. Inversion ignores
-- an irrelevant argument of the unknown, whatever term it is.
module IrrelevantArguments where
  data Q (n : ℕ) : Set where

  apply : {F : Set → Set} {X : Set} → F X → ℕ
  apply _ = zero

  relevant-argument : (x : ℕ) → ℕ → ℕ
  relevant-argument x n = apply {X = Q x} n

  apply-irrelevant : {F : .(n : ℕ) → Set} {x : ℕ} → F x → ℕ
  apply-irrelevant _ = zero

  irrelevant-variable : (x : ℕ) → Q x → ℕ
  irrelevant-variable x q = apply-irrelevant {x = x} q

  irrelevant-term : (y : ℕ) → Q y → ℕ
  irrelevant-term y q = apply-irrelevant {x = suc y} q

-- The receiver need not support eta equality. Its projected family
-- still takes arguments at the supplied parameter type.
module ProjectedArguments where
  record Unit : Set where
    constructor unit

  record Relation (A : Set) : Set₁ where
    no-eta-equality
    field
      relates : A → A → Set
      reflexive : (x : A) → relates x x

  record Structure (A : Set) : Set₁ where
    no-eta-equality
    field
      relation : Relation A

  unique : (e : ℕ → Structure Unit) (x y : Unit) →
           Relation.relates (Structure.relation (e zero)) x y
  unique e x y = Relation.reflexive (Structure.relation (e zero)) x

module RigidCalls where
  open import Agda.Builtin.Unit using (⊤; tt)
  open import Agda.Builtin.Bool using (Bool; true; false)

  left right : Bool → ⊤
  left = λ where
    true → tt
    false → tt
  right = λ where
    true → tt
    false → tt

  same : left ≡ right
  same = refl

-- Neutral values of a singleton record are equal whatever their heads.
-- The type supplies the evidence, also under a neutral family.
module SingletonNeutrals where
  record Unit : Set where

  heads : (f g : Unit → Unit) (P : Unit → Set) (x : Unit) → P (f x) → P (g x)
  heads f g P x p = p

  variable-head : (f : Unit → Unit) (P : Unit → Set) (x : Unit) → P (f x) → P x
  variable-head f P x p = p

  functions : (f g : Unit → Unit) (Q : (Unit → Unit) → Set) → Q f → Q g
  functions f g Q q = q
