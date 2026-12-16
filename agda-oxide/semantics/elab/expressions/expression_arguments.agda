{-# OPTIONS --safe --without-K #-}

module expression_arguments where

open import Agda.Builtin.Nat using (zero; suc; _+_) renaming (Nat to ℕ)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Equality using (_≡_; refl)

-- Applying a function to explicit arguments consumes a prefix of its
-- telescope: each hidden binder met on the way gets a metavariable, each
-- explicit binder gets the next argument.

data Visibility : Set where
  explicit hidden : Visibility

Telescope : Set
Telescope = List Visibility

map : (ℕ → ℕ) → Maybe ℕ → Maybe ℕ
map f nothing = nothing
map f (just x) = just (f x)

-- The number of binders consumed by n explicit arguments, if there are enough.
consume : Telescope → ℕ → Maybe ℕ
consume Δ zero = just 0
consume [] (suc n) = nothing
consume (explicit ∷ Δ) (suc n) = map suc (consume Δ n)
consume (hidden ∷ Δ) (suc n) = map suc (consume Δ (suc n))

-- The explicit binders among the first k.
explicits : Telescope → ℕ → ℕ
explicits Δ zero = 0
explicits [] (suc k) = 0
explicits (explicit ∷ Δ) (suc k) = suc (explicits Δ k)
explicits (hidden ∷ Δ) (suc k) = explicits Δ k

-- The hidden binders among the first k: the metavariables inserted.
hiddens : Telescope → ℕ → ℕ
hiddens Δ zero = 0
hiddens [] (suc k) = 0
hiddens (explicit ∷ Δ) (suc k) = hiddens Δ k
hiddens (hidden ∷ Δ) (suc k) = suc (hiddens Δ k)

-- Every argument the user wrote fills an explicit binder, and no explicit
-- binder in the consumed prefix is filled by anything else.
consume-explicits : ∀ Δ n k → consume Δ n ≡ just k → explicits Δ k ≡ n
consume-explicits Δ zero .0 refl = refl
consume-explicits (explicit ∷ Δ) (suc n) k p with consume Δ n in rest
consume-explicits (explicit ∷ Δ) (suc n) .(suc j) refl | just j
  rewrite consume-explicits Δ n j rest = refl
consume-explicits (hidden ∷ Δ) (suc n) k p with consume Δ (suc n) in rest
consume-explicits (hidden ∷ Δ) (suc n) .(suc j) refl | just j =
  consume-explicits Δ (suc n) j rest

-- Every consumed slot is accounted for by a written argument or an
-- inserted metavariable.
+-suc : ∀ m n → m + suc n ≡ suc (m + n)
+-suc zero n = refl
+-suc (suc m) n rewrite +-suc m n = refl

consume-size : ∀ Δ n k → consume Δ n ≡ just k → n + hiddens Δ k ≡ k
consume-size Δ zero .0 refl = refl
consume-size (explicit ∷ Δ) (suc n) k p with consume Δ n in rest
consume-size (explicit ∷ Δ) (suc n) .(suc j) refl | just j
  rewrite consume-size Δ n j rest = refl
consume-size (hidden ∷ Δ) (suc n) k p with consume Δ (suc n) in rest
consume-size (hidden ∷ Δ) (suc n) .(suc j) refl | just j
  rewrite +-suc n (hiddens Δ j) | consume-size Δ (suc n) j rest = refl

-- Too many arguments are an error, not a truncation.
too-many : ∀ n → consume [] (suc n) ≡ nothing
too-many n = refl

module Application where
  open import Agda.Builtin.Nat using (_<_)
  open import Agda.Builtin.Bool using (Bool; true; false)

  arity : Telescope → ℕ
  arity [] = zero
  arity (explicit ∷ Δ) = suc (arity Δ)
  arity (hidden ∷ Δ) = arity Δ

  failed : Maybe ℕ → Bool
  failed nothing = true
  failed (just _) = false

  step : ∀ r → failed (map suc r) ≡ failed r
  step nothing = refl
  step (just _) = refl

  -- This characterization includes telescopes ending in hidden binders.
  overflow : ∀ Δ n → failed (consume Δ n) ≡ (arity Δ < n)
  overflow Δ zero = refl
  overflow [] (suc n) = refl
  overflow (explicit ∷ Δ) (suc n) rewrite step (consume Δ n) = overflow Δ n
  overflow (hidden ∷ Δ) (suc n) rewrite step (consume Δ (suc n)) = overflow Δ (suc n)

  drop : Telescope → ℕ → Telescope
  drop Δ zero = Δ
  drop [] (suc k) = []
  drop (_ ∷ Δ) (suc k) = drop Δ k

  start : ∀ r → r ≡ map (zero +_) r
  start nothing = refl
  start (just _) = refl

  advance : ∀ j r → map suc (map (j +_) r) ≡ map (suc j +_) r
  advance j nothing = refl
  advance j (just _) = refl

  -- Applying arguments in stages consumes the same prefix and fails
  -- on the same excess arguments as applying both lists together.
  in-stages : ∀ Δ n m k → consume Δ n ≡ just k →
    consume Δ (n + m) ≡ map (k +_) (consume (drop Δ k) m)
  in-stages Δ zero m .0 refl = start (consume Δ m)
  in-stages (explicit ∷ Δ) (suc n) m k p with consume Δ n in rest
  in-stages (explicit ∷ Δ) (suc n) m .(suc j) refl | just j
    rewrite in-stages Δ n m j rest = advance j (consume (drop Δ j) m)
  in-stages (hidden ∷ Δ) (suc n) m k p with consume Δ (suc n) in rest
  in-stages (hidden ∷ Δ) (suc n) m .(suc j) refl | just j
    rewrite in-stages Δ (suc n) m j rest = advance j (consume (drop Δ j) m)

-- No argument consumes nothing: trailing hidden binders are left for the
-- expected type to decide.
none : ∀ Δ → consume Δ 0 ≡ just 0
none Δ = refl

_ : consume (hidden ∷ explicit ∷ hidden ∷ explicit ∷ []) 2 ≡ just 4
_ = refl

_ : hiddens (hidden ∷ explicit ∷ hidden ∷ explicit ∷ []) 4 ≡ 2
_ = refl

-- Named arguments, instance arguments, and the types of the inserted
-- metavariables are covered by the executable cases.

-- The motivating action in a model with propositional equality.
-- The family determines the argument at each endpoint. This proves
-- the transport law, independently of how instance search finds it.
module FamilyAction {A : Set} (B C : A → Set)
                    (f : {x : A} → B x → C x) where
  move : (P : A → Set) {x y : A} → x ≡ y → P x → P y
  move P refl b = b

  reverse : {x y : A} → x ≡ y → y ≡ x
  reverse refl = refl

  forward : {x y : A} (p : x ≡ y) (b : B x) →
            move C p (f b) ≡ f (move B p b)
  forward refl b = refl

  backward : {x y : A} (p : x ≡ y) (b : B y) →
             move C (reverse p) (f b) ≡ f (move B (reverse p) b)
  backward p b = forward (reverse p) b

-- The endpoint of a path application can retain its original call.
-- Replacing that call by its image preserves the result whenever
-- evaluation agrees, even for a family with different endpoint types.
module PathParameters (I : Set) (left right : I)
                      (A : I → Set) (p : (i : I) → A i)
                      (apply : A left → A right → (i : I) → A i) where
  endpoints : ∀ {x y} → p left ≡ x → p right ≡ y →
              (i : I) → apply (p left) (p right) i ≡ apply x y i
  endpoints refl refl i = refl
