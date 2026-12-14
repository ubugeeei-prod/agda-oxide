module Example where

open import Agda.Builtin.Nat using (Nat; suc; _+_)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import Agda.Builtin.Equality using (_≡_; refl)

cong : ∀ {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

-- A monad with its three laws, stated for every argument.
record Monad (M : Set → Set) : Set₁ where
  field
    return : ∀ {A} → A → M A
    _>>=_  : ∀ {A B} → M A → (A → M B) → M B
    left-identity  : ∀ {A B} (a : A) (f : A → M B) → (return a >>= f) ≡ f a
    right-identity : ∀ {A} (m : M A) → (m >>= return) ≡ m
    associativity  : ∀ {A B C} (m : M A) (f : A → M B) (g : B → M C) →
                     ((m >>= f) >>= g) ≡ (m >>= λ a → f a >>= g)

-- Maybe: computations that may fail. Each law is a case analysis.
maybe : Monad Maybe
maybe = record
  { return = just
  ; _>>=_ = bind
  ; left-identity = λ a f → refl
  ; right-identity = λ { (just a) → refl ; nothing → refl }
  ; associativity = λ { (just a) f g → refl ; nothing f g → refl }
  }
  where
  bind : ∀ {A B : Set} → Maybe A → (A → Maybe B) → Maybe B
  bind (just a) f = f a
  bind nothing  f = nothing

-- List: nondeterministic computations. The laws need two lemmas.
infixr 5 _++_

_++_ : ∀ {A : Set} → List A → List A → List A
[]       ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

concatMap : ∀ {A B : Set} → List A → (A → List B) → List B
concatMap []       f = []
concatMap (x ∷ xs) f = f x ++ concatMap xs f

++-identityʳ : ∀ {A : Set} (xs : List A) → xs ++ [] ≡ xs
++-identityʳ []       = refl
++-identityʳ (x ∷ xs) = cong (x ∷_) (++-identityʳ xs)

++-assoc : ∀ {A : Set} (xs ys zs : List A) → (xs ++ ys) ++ zs ≡ xs ++ (ys ++ zs)
++-assoc []       ys zs = refl
++-assoc (x ∷ xs) ys zs = cong (x ∷_) (++-assoc xs ys zs)

-- Binding distributes over appending.
concatMap-++ : ∀ {A B : Set} (xs ys : List A) (f : A → List B) →
               concatMap (xs ++ ys) f ≡ concatMap xs f ++ concatMap ys f
concatMap-++ []       ys f = refl
concatMap-++ (x ∷ xs) ys f =
  trans (cong (f x ++_) (concatMap-++ xs ys f))
        (sym (++-assoc (f x) (concatMap xs f) (concatMap ys f)))

list : Monad List
list = record
  { return = λ a → a ∷ []
  ; _>>=_ = concatMap
  ; left-identity = λ a f → ++-identityʳ (f a)
  ; right-identity = right
  ; associativity = assoc
  }
  where
  right : ∀ {A : Set} (m : List A) → concatMap m (λ a → a ∷ []) ≡ m
  right []       = refl
  right (x ∷ xs) = cong (x ∷_) (right xs)

  assoc : ∀ {A B C : Set} (m : List A) (f : A → List B) (g : B → List C) →
          concatMap (concatMap m f) g ≡ concatMap m (λ a → concatMap (f a) g)
  assoc []       f g = refl
  assoc (x ∷ xs) f g =
    trans (concatMap-++ (f x) (concatMap xs f) g)
          (cong (concatMap (f x) g ++_) (assoc xs f g))

-- State: functions that thread a state. Bind uses projections, so all three
-- laws hold definitionally, by eta for functions and pairs.
State : Set → Set → Set
State S A = S → Σ A (λ _ → S)

state : ∀ {S} → Monad (State S)
state = record
  { return = λ a s → a , s
  ; _>>=_ = λ m f s → f (fst (m s)) (snd (m s))
  ; left-identity = λ a f → refl
  ; right-identity = λ m → refl
  ; associativity = λ m f g → refl
  }

-- A program written once against the State monad: label a tree's leaves.
open Monad using (return; _>>=_)

data Tree (A : Set) : Set where
  leaf : A → Tree A
  node : Tree A → Tree A → Tree A

fresh : State Nat Nat
fresh n = n , suc n

label : ∀ {A} → Tree A → State Nat (Tree (Σ Nat (λ _ → A)))
label (leaf a)   = _>>=_ state fresh λ n → return state (leaf (n , a))
label (node l r) = _>>=_ state (label l) λ l′ →
                   _>>=_ state (label r) λ r′ → return state (node l′ r′)

labelled : fst (label (node (leaf 10) (node (leaf 20) (leaf 30))) 0)
         ≡ node (leaf (0 , 10)) (node (leaf (1 , 20)) (leaf (2 , 30)))
labelled = refl

-- The same bind in the list monad enumerates choices.
pairs : _>>=_ list (1 ∷ 2 ∷ []) (λ a → _>>=_ list (10 ∷ 20 ∷ []) λ b → a + b ∷ [])
      ≡ 11 ∷ 21 ∷ 12 ∷ 22 ∷ []
pairs = refl
