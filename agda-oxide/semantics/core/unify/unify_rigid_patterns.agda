{-# OPTIONS --safe --without-K #-}

module unify_rigid_patterns where

open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Equality using (_≡_; refl)

-- Each node represents one rigid, rule-free head along a unary spine.
-- Either open tail can be instantiated independently.
data Spine : Set where
  hole : Spine
  node : Nat → Spine → Spine

fill : Spine → Spine → Spine
fill hole tail = tail
fill (node h xs) tail = node h (fill xs tail)

data Empty : Set where

data Clash : Spine → Spine → Set where
  different : ∀ {h k xs ys} → (h ≡ k → Empty) →
              Clash (node h xs) (node k ys)
  below : ∀ {h xs ys} → Clash xs ys → Clash (node h xs) (node h ys)

disjoint : ∀ {xs ys} → Clash xs ys → ∀ left right →
           fill xs left ≡ fill ys right → Empty
disjoint (different unequal) left right eq = unequal (heads eq)
  where
  heads : ∀ {h k xs ys} → node h xs ≡ node k ys → h ≡ k
  heads refl = refl
disjoint (below conflict) left right eq =
  disjoint conflict left right (tails eq)
  where
  tails : ∀ {h k xs ys} → node h xs ≡ node k ys → xs ≡ ys
  tails refl = refl

module DependentPair where
  open import Agda.Builtin.Bool using (Bool; true; false)
  open import Agda.Builtin.Sigma using (Σ; _,_)
  open import Agda.Builtin.Unit using (⊤; tt)

  P : Bool → Set
  P true = Bool
  P false = ⊤

  read : Σ Bool P → Bool
  read (true , b) = b
  read (false , _) = true

  mask : Bool → Bool → Bool
  mask true b = true
  mask false b = b

  elim : ∀ {a b} → (a ≡ true → ⊤) → (b ≡ true → ⊤) → mask a b ≡ true → ⊤
  elim {true} f g p = f refl
  elim {false} f g p = g p

  consume : (x : Σ Bool P) → read x ≡ true → ⊤
  consume _ _ = tt

  test : (x : Bool) (p : P x) → mask (read (x , p)) false ≡ true → ⊤
  test x p z = elim (λ q → consume (x , _) q) (λ ()) z
