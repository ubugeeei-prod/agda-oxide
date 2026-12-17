{-# OPTIONS --safe --without-K #-}

module unify_inference where

open import Agda.Builtin.Nat using (zero; suc; _+_; _*_) renaming (Nat to ℕ)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Unit using (⊤)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import Agda.Primitive using (Level; _⊔_)

-- The first argument constrains only a field of an unknown record.
-- Its second argument supplies the record needed to recheck that field.
module ProjectedHole where
  record Box : Set₁ where
    constructor box
    field carrier : Set

  data At (A : Set) : Set where
    at : At A

  data Tag (b : Box) : Set where
    tag : Tag b

  use : {b : Box} → At (Box.carrier b) → Tag b → ℕ
  use _ _ = zero

  check : (A : Set) → At (A → A) → Tag (box (A → A)) → ℕ
  check A x t = use x t

  computes : check ℕ at tag ≡ zero
  computes = refl

-- The law supplies the two projections of r. The inferred operation
-- must also compute when given the fields as separate arguments.
module WrappedPair where
  record Pair : Set where
    constructor pair
    field
      fst snd : ℕ
  open Pair using (fst; snd)

  -- Rebuilding an eta pair before observing a line preserves its value
  -- at every coordinate, including the two endpoints.
  replay : ∀ {I A : Set} (line : Pair → I → A) (x : Pair) (i : I) →
           line (pair (fst x) (snd x)) i ≡ line x i
  replay line x i = refl

  -- When both projected equations compare the same two pairs, eta
  -- determines the original value without a choice of new fields.
  projections : (p q : Pair) → fst p ≡ fst q → snd p ≡ snd q → p ≡ q
  projections (pair a b) (pair .a .b) refl refl = refl

  data Wrapped : Set where
    wrap : Pair → Wrapped

  pick : (F : ℕ → ℕ → Wrapped) → ((r : Pair) → F (fst r) (snd r) ≡ wrap r) → Wrapped
  pick F law = F 0 1

  result : Wrapped
  result = pick _ (λ r → refl)

  computes : result ≡ wrap (pair 0 1)
  computes = refl

  swapped : Wrapped
  swapped = flip _ (λ r → refl)
    where
      flip : (F : ℕ → ℕ → Wrapped) → ((r : Pair) → F (snd r) (fst r) ≡ wrap r) → Wrapped
      flip F law = F 0 1

  swapped-computes : swapped ≡ wrap (pair 1 0)
  swapped-computes = refl

  -- A second constructor can store the original pair in either field.
  data Tagged : Set where
    left : Σ Pair (λ _ → ℕ) → Tagged
    right : Σ ℕ (λ _ → Pair) → Tagged

  choose : (tag : Pair → Tagged) (F : ℕ → ℕ → Tagged) →
           ((r : Pair) → F (fst r) (snd r) ≡ tag r) → Tagged
  choose tag F law = F 1 2

  first last : Tagged
  first = choose (λ r → left (r , 0)) _ (λ r → refl)
  last = choose (λ r → right (0 , r)) _ (λ r → refl)

  first-computes : first ≡ left (pair 1 2 , 0)
  first-computes = refl

  last-computes : last ≡ right (0 , pair 1 2)
  last-computes = refl

  -- A rigid function can also observe the whole record. The inferred
  -- family must supply both fields in declaration order.
  apply : (g : Pair → ℕ) (F : ℕ → ℕ → ℕ) →
          ((r : Pair) → F (fst r) (snd r) ≡ g r) → ℕ
  apply g F law = F 2 3

  inferred : (g : Pair → ℕ) → ℕ
  inferred g = apply g _ (λ r → refl)

  inferred-computes : (g : Pair → ℕ) → inferred g ≡ g (pair 2 3)
  inferred-computes g = refl

  -- The split on fst p waits for a constructor. Inferring the family
  -- must preserve p itself as the second argument of the call.
  mix : ℕ → Pair → ℕ
  mix zero p = fst p
  mix (suc n) p = snd p

  blocked : ℕ
  blocked = apply (λ p → mix (fst p) p) _ (λ r → refl)

  blocked-computes : blocked ≡ 3
  blocked-computes = refl

  -- The trailing argument and the binder introduced by the function
  -- type remain independent of the two fields in the inverse.
  rebuild-family : (Pair → ℕ → ℕ → Set) → ℕ → ℕ → ℕ → Set
  rebuild-family Q x y k = (n : ℕ) → Q (pair x y) k n

  under-binder : (Q : Pair → ℕ → ℕ → Set) (r : Pair) (k : ℕ) →
                 rebuild-family Q (fst r) (snd r) k ≡ ((n : ℕ) → Q r k n)
  under-binder Q r k = refl

  -- Recover the pair itself, including through a projected call
  -- whose definition is still pending at the use site.
  rebuild : (F : ℕ → ℕ → Pair) → ((r : Pair) → F (fst r) (snd r) ≡ r) → Pair
  rebuild F law = F 3 5

  rebuilt : rebuild _ (λ r → refl) ≡ pair 3 5
  rebuilt = refl

  -- The two projections may arrive together under a different record.
  -- A left inverse inferred on these images computes at arbitrary inputs.
  Packed = Σ ℕ (λ _ → ℕ)

  recover : (to : Pair → Packed) (back : Packed → Pair) →
            ((r : Pair) → back (to r) ≡ r) → Packed → Pair
  recover to back law = back

  unpacked : (a b : ℕ) →
    recover (λ r → fst r , snd r) _ (λ r → refl) (a , b) ≡ pair a b
  unpacked a b = refl

  reversed : (a b : ℕ) →
    recover (λ r → snd r , fst r) _ (λ r → refl) (a , b) ≡ pair b a
  reversed a b = refl

  mutual
    observe : Pair → Pair

    through : (F : ℕ → ℕ → ℕ) →
              ((r : Pair) → F (snd r) (fst r) ≡ fst (observe r)) → ℕ
    through F law = F 3 5

    chosen : ℕ
    chosen = through _ (λ r → refl)

    observe r = r

  ordered : chosen ≡ 5
  ordered = refl

-- The list expected by test is outside i's scope. Once the inferred
-- mapping function is independent of i, the result fixes it to suc.
module NeutralMap where
  map : (ℕ → ℕ) → List ℕ → List ℕ
  map f [] = []
  map f (x ∷ xs) = f x ∷ map f xs

  h : List ℕ → List ℕ
  h [] = []
  h (x ∷ xs) = h xs

  module _ (P : List ℕ → Set)
           (test : {ys : List ℕ} → ((i : ℕ) → P ys) → P (h ys))
           (mapped : {f : ℕ → ℕ} → (xs : List ℕ) → P (map f xs)) where

    inferred : (xs : List ℕ) → P (h (map suc xs))
    inferred xs = test (λ i → mapped xs)

    result : (xs : List ℕ) → inferred xs ≡ test (λ i → mapped {suc} xs)
    result xs = refl

-- The hidden argument of cong is first checked under x, y, z and p.
-- The inferred operation only gets its two operands. Associativity
-- then fixes the hidden argument to z.
module RigidOperation (f op : ℕ → ℕ → ℕ)
                      (cong : ∀ x y {z} → x ≡ y → f x z ≡ f y z)
                      (assoc : ∀ x y z → f (op x y) z ≡ f x (f y z))
                      (use : {g : ℕ → ℕ → ℕ} → (∀ x y z → x ≡ y → g x z ≡ g y z) →
                             (∀ x y z → g (op x y) z ≡ g x (g y z)) → ℕ) where
  inferred : ℕ
  inferred = use (λ x y z p → cong x y p) assoc

  computed : inferred ≡ use {f} (λ x y z p → cong x y {z} p) assoc
  computed = refl

-- The first proof makes the second argument immaterial. Only then can
-- the diagonal equation determine the operation.
module _ (choose : {f : ℕ → ℕ → ℕ} → (∀ x y z → f x y ≡ f x z) →
                   (∀ x → f x x ≡ x) → ℕ) where
  inferred-choice : ℕ
  inferred-choice = choose (λ x y z → refl) (λ x → refl)

  agrees : inferred-choice ≡ choose {λ x _ → x} (λ x y z → refl) (λ x → refl)
  agrees = refl

-- The product supplied under i must be independent of i. The final
-- equation for the sum determines both the prefix and the hidden factor.
module ProductScope (P : ℕ → Set)
                    (take : ∀ {a b} → ((i : ℕ) → P b) → P (a + b))
                    (give : ∀ m {k} → P (m * suc k)) where
  inferred : ∀ m k → P (suc (k + m * suc k))
  inferred m k = take (λ i → give m)

  product-agrees : ∀ m k → inferred m k ≡ take {suc k} (λ i → give m {k})
  product-agrees m k = refl

module SingletonCall where
  choose : Bool → ⊤ → ⊤
  choose true x = x
  choose false x = x

  agrees-with-call : ∀ b x → choose b x ≡ x
  agrees-with-call b x = refl

-- The preceding result is still waiting for the recursive clauses.
-- Its first projection nevertheless fixes the left operand of plus.
module PendingSummand where
  open Σ using (fst)

  step : ∀ m n → m + suc n ≡ suc (m + n)
  step zero n = refl
  step (suc m) n rewrite step m n = refl

  build : (n : ℕ) → Σ ℕ (λ k → k + suc n ≡ suc (k + n))
  build zero = zero , refl
  build (suc n) = build n .fst , step _ _

-- The family has one more binder than its universe. The endpoint
-- equations then determine the hidden relation level.
module RelationLevels where
  open import Agda.Primitive using (lsuc)

  data End : Set where
    lo hi : End

  module _ {a b : Level} (A : End → Set a)
           (R : (i : End) → A i → A i → Set b)
           (P : {c : Level} (B : End → Set c) → B lo → B hi → Set c) where
    inferred : Set (a ⊔ lsuc b)
    inferred = P (λ i → A i → A i → Set _) (R lo) (R hi)

    computes : inferred ≡ P (λ i → A i → A i → Set b) (R lo) (R hi)
    computes = refl

-- The motive of elim must have one fixed universe, lsuc (a ⊔ b).
-- At the constructor, the two bounds then force b to be a.
module MotiveLevels where
  open import Agda.Primitive using (lsuc)
  private variable a : Level

  data Box : Set where
    box : Bool → Box

  elim : ∀ {c} {P : Box → Set c} → ((x : Bool) → P (box x)) → (t : Box) → P t
  elim k (box x) = k x

  data Wrap (a b : Level) (t : Box) : Set (lsuc (a ⊔ b)) where
    wrap : (a ⊔ b) ≡ a → (a ⊔ b) ≡ b → Wrap a b t

  infer : (t : Box) → Wrap a _ t
  infer = elim (λ x → wrap refl refl)

  computes : ∀ {a} (x : Bool) → infer {a} (box x) ≡ wrap {a} {a} {box x} refl refl
  computes x = refl

-- Generalization places a before the written X in the telescope.
-- The implicit level in the result was created in the opposite order.
module PermutedLevels where
  private variable a : Level

  data Bounds (a b : Level) : Set where
    both : (a ⊔ b) ≡ a → (b ⊔ a) ≡ b → Bounds a b

  infer : (X : Set a) → Bounds a _
  infer X = both refl refl

  computes : ∀ {a} (X : Set a) → infer X ≡ both refl refl
  computes X = refl

-- The inferred level depends on two generalized parameters and two
-- written binders. Both witnesses force the level of A.
module GeneralizedLevels where
  private
    variable
      ℓ : Level
      A : Set ℓ

  data Meets {a b : Level} (p : a ⊔ b ≡ a) (q : b ⊔ a ≡ b) : Set where
    ok : Meets p q

  infer : (x y : A) → Meets {ℓ} refl refl
  infer x y = ok

  computes : ∀ {a} {B : Set a} (x y : B) → infer x y ≡ ok {a} {a} {refl} {refl}
  computes x y = refl

module ReciprocalLevels where
  open import Agda.Primitive using (lsuc)

  same-result : ∀ {a b result : Level} → a ≡ result → b ≡ result → a ≡ b
  same-result refl refl = refl

  antisymmetry : ∀ {a b : Level} → a ≡ (a ⊔ b) → b ≡ (a ⊔ b) → a ≡ b
  antisymmetry left right = same-result left right

  -- Only the two bounds determine the second level under the binder.
  select : ∀ {a b : Level} → (a ⊔ b) ≡ a → (b ⊔ a) ≡ b → Level
  select {b = b} _ _ = b

  inferred : Level → Level
  inferred a = select {a} refl refl

  computes : ∀ a → inferred a ≡ a
  computes a = refl

  -- A successor is part of the common bound even when its two
  -- occurrences lie under different numbers of binders.
  select-under : ∀ {a b : Level} → (a ⊔ b) ≡ a
               → ((x : Level) → (b ⊔ a) ≡ b) → Level
  select-under {b = b} _ _ = b

  inferred-suc : Level → Level
  inferred-suc a = select-under {lsuc a} refl (λ _ → refl)

  computes-suc : ∀ a → inferred-suc a ≡ lsuc a
  computes-suc a = refl

  -- The two unknown levels depend on c. Opposite bounds identify
  -- them before the maximum fixes their common value.
  choose : ∀ {a b : Level} (c : Level)
         → (a ⊔ b) ≡ a → (b ⊔ a) ≡ b → (a ⊔ b) ≡ c → Level
  choose {b = b} _ _ _ _ = b

  shared : Level → Level
  shared c = choose c refl refl refl

  shared-computes : ∀ c → shared c ≡ c
  shared-computes c = refl

  apply : ∀ {a} {A B : Set a} → List (A → B) → List A → List B
  apply fs xs = []

  data At {a} {A : Set a} : List A → Set a where
    at : ∀ xs → At xs

  private
    variable
      a : Level
      A B : Set a

  shared-level : ∀ {fs : List (A → B)} {xs : List A} → At (apply fs xs)
  shared-level = at []

module SharedScope where
  record Operations : Set₁ where
    no-eta-equality
    field apply : (P : ℕ → Set) → (n : ℕ) → P n → P n

  -- The index z is fresh for both F and its input x. A constant argument
  -- under an applied projection preserves every instance of the equation.
  replay : (r : ℕ → Operations) (i : ℕ) (P : ℕ → Set) (n : ℕ) (p : P n)
           (F : ℕ → P n) (x : ℕ) →
           F x ≡ Operations.apply (r i) P n p →
           (z : ℕ) → F x ≡ Operations.apply (r i) P ((λ _ → n) z) p
  replay r i P n p F x eq z = eq

  identity : ℕ → Operations
  identity i = record { apply = λ _ _ p → p }

  compute : (z : ℕ) →
            replay identity 0 (λ _ → ℕ) 0 1 suc 0 refl z ≡ refl
  compute z = refl
