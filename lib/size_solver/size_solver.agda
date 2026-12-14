{-# OPTIONS --safe --without-K #-}

module size_solver where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Nat using (zero; suc; _+_; _<_; _==_) renaming (Nat to ℕ)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; nothing; just)

------------------------------------------------------------------------
-- Comparisons on edges

-- An edge X --(R, n)--> Y of the constraint graph says X R Y + n. The
-- comparison part of following two edges is the stronger of the two.
data Cmp : Set where
  lt le : Cmp

_∘_ : Cmp → Cmp → Cmp
lt ∘ _ = lt
le ∘ c = c

∘-identityˡ : ∀ c → le ∘ c ≡ c
∘-identityˡ c = refl

∘-identityʳ : ∀ c → c ∘ le ≡ c
∘-identityʳ lt = refl
∘-identityʳ le = refl

∘-assoc : ∀ a b c → (a ∘ b) ∘ c ≡ a ∘ (b ∘ c)
∘-assoc lt b c = refl
∘-assoc le b c = refl

∘-comm : ∀ a b → a ∘ b ≡ b ∘ a
∘-comm lt lt = refl
∘-comm lt le = refl
∘-comm le lt = refl
∘-comm le le = refl

------------------------------------------------------------------------
-- Weights

-- A strict edge of offset n + 1 carries the same bound as a non-strict
-- edge of offset n: X < Y + n + 1 holds exactly when X ≤ Y + n. The solver
-- compares labels by this weight, so the two forms are interchangeable.
weight : Cmp → ℕ → ℕ
weight lt (suc n) = n
weight lt zero = zero
weight le n = n

strict-is-predecessor : ∀ n → weight lt (suc n) ≡ weight le n
strict-is-predecessor n = refl

------------------------------------------------------------------------
-- Collecting simplified constraints

infixr 5 _++_

_++_ : {A : Set} → List A → List A → List A
[] ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

rev-append : {A : Set} → List A → List A → List A
rev-append [] ys = ys
rev-append (x ∷ xs) ys = rev-append xs (x ∷ ys)

rev-append-suffix : {A : Set} (xs ys zs : List A) →
  rev-append xs (ys ++ zs) ≡ rev-append xs ys ++ zs
rev-append-suffix [] ys zs = refl
rev-append-suffix (x ∷ xs) ys zs = rev-append-suffix xs (x ∷ ys) zs

undo-rev-append : {A : Set} (xs ys : List A) →
  rev-append (rev-append xs ys) [] ≡ rev-append ys xs
undo-rev-append [] ys = refl
undo-rev-append (x ∷ xs) ys = undo-rev-append xs (x ∷ ys)

-- A batch is one comparison's simplification result. `nothing` means
-- an inconsistency, and `just []` means the comparison was trivial.
collect-forward : {A : Set} → List (Maybe (List A)) → List A → Maybe (List A)
collect-forward [] acc = just acc
collect-forward (nothing ∷ _) acc = nothing
collect-forward (just batch ∷ rest) acc = collect-forward rest (acc ++ batch)

collect-reversed : {A : Set} → List (Maybe (List A)) → List A → Maybe (List A)
collect-reversed [] acc = just (rev-append acc [])
collect-reversed (nothing ∷ _) acc = nothing
collect-reversed (just batch ∷ rest) acc =
  collect-reversed rest (rev-append batch acc)

cong : {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

trans : {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

collect-invariant : {A : Set} (batches : List (Maybe (List A))) (acc : List A) →
  collect-reversed batches acc ≡ collect-forward batches (rev-append acc [])
collect-invariant [] acc = refl
collect-invariant (nothing ∷ rest) acc = refl
collect-invariant (just batch ∷ rest) acc =
  trans (collect-invariant rest (rev-append batch acc))
    (cong (collect-forward rest)
      (trans (undo-rev-append batch acc) (rev-append-suffix acc [] batch)))

collect-equivalent : {A : Set} (batches : List (Maybe (List A))) →
  collect-reversed batches [] ≡ collect-forward batches []
collect-equivalent batches = collect-invariant batches []

------------------------------------------------------------------------
-- The meaning of edge labels

-- size_solver.ml computes label weights with machine integers. Model
-- an integer weight as a difference p ⊖ n of naturals, so the model
-- has neither truncation nor overflow. A label between finite sizes
-- x and y means x R y + (p - n), stated without subtraction.
module Labels where
  infix 4 _≤_
  data _≤_ : ℕ → ℕ → Set where
    z≤n : ∀ {n} → zero ≤ n
    s≤s : ∀ {m n} → m ≤ n → suc m ≤ suc n

  infixr 2 _×_
  record _×_ (A B : Set) : Set where
    constructor _,_
    field
      fst : A
      snd : B

  infix 1 _⇔_
  record _⇔_ (A B : Set) : Set where
    constructor equivalence
    field
      to : A → B
      from : B → A

  data ⊥ : Set where

  ¬_ : Set → Set
  ¬ A = A → ⊥

  sym : {A : Set} {x y : A} → x ≡ y → y ≡ x
  sym refl = refl

  subst : {A : Set} (P : A → Set) {x y : A} → x ≡ y → P x → P y
  subst P refl p = p

  ----------------------------------------------------------------------
  -- Arithmetic

  +-zero : ∀ x → x + zero ≡ x
  +-zero zero = refl
  +-zero (suc x) = cong suc (+-zero x)

  +-suc : ∀ x y → x + suc y ≡ suc (x + y)
  +-suc zero y = refl
  +-suc (suc x) y = cong suc (+-suc x y)

  +-comm : ∀ x y → x + y ≡ y + x
  +-comm zero y = sym (+-zero y)
  +-comm (suc x) y = trans (cong suc (+-comm x y)) (sym (+-suc y x))

  +-assoc : ∀ x y z → (x + y) + z ≡ x + (y + z)
  +-assoc zero y z = refl
  +-assoc (suc x) y z = cong suc (+-assoc x y z)

  -- Exchange the last two summands.
  +-right : ∀ x y z → (x + y) + z ≡ (x + z) + y
  +-right x y z =
    trans (+-assoc x y z) (trans (cong (x +_) (+-comm y z)) (sym (+-assoc x z y)))

  ≤-refl : ∀ {x} → x ≤ x
  ≤-refl {zero} = z≤n
  ≤-refl {suc x} = s≤s ≤-refl

  ≤-trans : ∀ {x y z} → x ≤ y → y ≤ z → x ≤ z
  ≤-trans z≤n q = z≤n
  ≤-trans (s≤s p) (s≤s q) = s≤s (≤-trans p q)

  ≤-step : ∀ {x y} → x ≤ y → x ≤ suc y
  ≤-step z≤n = z≤n
  ≤-step (s≤s p) = s≤s (≤-step p)

  ≤-pred : ∀ {x y} → suc x ≤ suc y → x ≤ y
  ≤-pred (s≤s p) = p

  ≤-cong : ∀ {a b c d} → a ≡ b → c ≡ d → a ≤ c → b ≤ d
  ≤-cong refl refl p = p

  infixr 2 _≡≤_ _≤≡_ _≤≤_
  _≡≤_ : ∀ {a b c} → a ≡ b → b ≤ c → a ≤ c
  refl ≡≤ p = p

  _≤≡_ : ∀ {a b c} → a ≤ b → b ≡ c → a ≤ c
  p ≤≡ refl = p

  _≤≤_ : ∀ {a b c} → a ≤ b → b ≤ c → a ≤ c
  _≤≤_ = ≤-trans

  +-monoˡ : ∀ {x y} z → x ≤ y → z + x ≤ z + y
  +-monoˡ zero p = p
  +-monoˡ (suc z) p = s≤s (+-monoˡ z p)

  +-cancelˡ : ∀ {x y} z → z + x ≤ z + y → x ≤ y
  +-cancelˡ zero p = p
  +-cancelˡ (suc z) p = +-cancelˡ z (≤-pred p)

  +-monoʳ : ∀ {x y} z → x ≤ y → x + z ≤ y + z
  +-monoʳ {x} {y} z p = ≤-cong (+-comm z x) (+-comm z y) (+-monoˡ z p)

  +-cancelʳ : ∀ {x y} z → x + z ≤ y + z → x ≤ y
  +-cancelʳ {x} {y} z p = +-cancelˡ z (≤-cong (+-comm x z) (+-comm y z) p)

  -- The Boolean order of Agda.Builtin.Nat against the inductive one.
  <-false : ∀ x y → (x < y) ≡ false → y ≤ x
  <-false x zero h = z≤n
  <-false (suc x) (suc y) h = s≤s (<-false x y h)

  <-true : ∀ x y → (x < y) ≡ true → ¬ (y ≤ x)
  <-true zero (suc y) h ()
  <-true (suc x) (suc y) h (s≤s p) = <-true x y h p

  ≤-false : ∀ x y → y ≤ x → (x < y) ≡ false
  ≤-false x zero p = refl
  ≤-false (suc x) (suc y) (s≤s p) = ≤-false x y p

  min : ℕ → ℕ → ℕ
  min zero b = zero
  min (suc a) zero = zero
  min (suc a) (suc b) = suc (min a b)

  ≤-min : ∀ {k} a b → k ≤ min a b ⇔ (k ≤ a × k ≤ b)
  ≤-min {k} a b = equivalence (to a b) (from a b)
    where
    to : ∀ {k} a b → k ≤ min a b → k ≤ a × k ≤ b
    to zero b z≤n = z≤n , z≤n
    to (suc a) zero z≤n = z≤n , z≤n
    to (suc a) (suc b) z≤n = z≤n , z≤n
    to (suc a) (suc b) (s≤s p) with to a b p
    ... | l , r = s≤s l , s≤s r
    from : ∀ {k} a b → k ≤ a × k ≤ b → k ≤ min a b
    from zero b (z≤n , r) = z≤n
    from (suc a) zero (l , z≤n) = z≤n
    from (suc a) (suc b) (z≤n , r) = z≤n
    from (suc a) (suc b) (s≤s l , s≤s r) = s≤s (from a b (l , r))

  +-min : ∀ y a b → y + min a b ≡ min (y + a) (y + b)
  +-min zero a b = refl
  +-min (suc y) a b = cong suc (+-min y a b)

  ----------------------------------------------------------------------
  -- Weights and labels

  infix 6 _⊖_
  record Weight : Set where
    constructor _⊖_
    field
      plus minus : ℕ
  open Weight using (plus; minus)

  -- x ≼ y + w states x ≤ y + (plus w - minus w).
  infix 4 _≼_+_
  _≼_+_ : ℕ → ℕ → Weight → Set
  x ≼ y + (p ⊖ n) = x + n ≤ y + p

  record Label : Set where
    constructor label
    field
      cmp : Cmp
      offset : Weight

  -- An edge X --(R, w)--> Y means X R Y + w. A strict comparison is the
  -- non-strict comparison of the successor.
  Holds : Label → ℕ → ℕ → Set
  Holds (label le w) x y = x ≼ y + w
  Holds (label lt w) x y = suc x ≼ y + w

  -- edge_of_constraint: left = source + n and right = target + m give
  -- the label (cmp, m - n). This is exact by construction.
  Compare : Cmp → ℕ → ℕ → Set
  Compare le a b = a ≤ b
  Compare lt a b = suc a ≤ b

  edge-of-constraint : ∀ c x n y m →
    Holds (label c (m ⊖ n)) x y ≡ Compare c (x + n) (y + m)
  edge-of-constraint le x n y m = refl
  edge-of-constraint lt x n y m = refl

  -- The integer operations used in size_solver.ml.
  pred : Weight → Weight
  pred (p ⊖ n) = p ⊖ suc n

  succ : Weight → Weight
  succ (p ⊖ n) = suc p ⊖ n

  add : Weight → Weight → Weight
  add (p ⊖ n) (p' ⊖ n') = (p + p') ⊖ (n + n')

  minimum : Weight → Weight → Weight
  minimum (p ⊖ n) (p' ⊖ n') = min (p + n') (p' + n) ⊖ (n + n')

  -- w <= w' and w < 0.
  leq : Weight → Weight → Bool
  leq (p ⊖ n) (p' ⊖ n') = p + n' < suc (p' + n)

  below-zero : Weight → Bool
  below-zero (p ⊖ n) = p < n

  ----------------------------------------------------------------------
  -- The functions of size_solver.ml

  -- weight in size_solver.ml: Label (Le, w) -> w | Label (Lt, w) -> w - 1
  label-weight : Label → Weight
  label-weight (label le w) = w
  label-weight (label lt w) = pred w

  -- negative label = weight label < 0
  negative : Label → Bool
  negative l = below-zero (label-weight l)

  -- label_leq, case by case.
  label-leq : Label → Label → Bool
  label-leq (label lt w) (label lt w') = leq w w'
  label-leq (label le w) (label le w') = leq w w'
  label-leq (label lt w) (label le w') = leq (pred w) w'
  label-leq (label le w) (label lt w') = leq (succ w) w'

  -- meet, case by case.
  meet : Label → Label → Label
  meet (label lt w) (label lt w') = label lt (minimum w w')
  meet (label le w) (label le w') = label le (minimum w w')
  meet (label lt w) (label le w') = label lt (minimum w (succ w'))
  meet (label le w) (label lt w') = label lt (minimum (succ w) w')

  -- compose: two strict edges lose one; otherwise a strict edge keeps
  -- the composite strict.
  compose : Label → Label → Label
  compose (label lt w) (label lt w') = label lt (pred (add w w'))
  compose (label lt w) (label le w') = label lt (add w w')
  compose (label le w) (label lt w') = label lt (add w w')
  compose (label le w) (label le w') = label le (add w w')

  ----------------------------------------------------------------------
  -- Semantic lemmas

  -- x ≤ y + (w - 1) is x < y + w.
  holds-pred : ∀ x y w → (x ≼ y + pred w) ⇔ (suc x ≼ y + w)
  holds-pred x y (p ⊖ n) =
    equivalence (≤-cong (+-suc x n) refl) (≤-cong (sym (+-suc x n)) refl)

  -- x < y + (w + 1) is x ≤ y + w.
  holds-succ : ∀ x y w → (suc x ≼ y + succ w) ⇔ (x ≼ y + w)
  holds-succ x y (p ⊖ n) =
    equivalence (λ h → ≤-pred (≤-cong refl (+-suc y p) h))
                (λ h → ≤-cong refl (sym (+-suc y p)) (s≤s h))

  -- Both sides grow by one.
  holds-suc : ∀ x y w → x ≼ y + w → suc x ≼ suc y + w
  holds-suc x y (p ⊖ n) h = s≤s h

  holds-add : ∀ x y z w w' → x ≼ y + w → y ≼ z + w' → x ≼ z + add w w'
  holds-add x y z (p ⊖ n) (p' ⊖ n') h h' =
    sym (+-assoc x n n') ≡≤ (+-monoʳ n' h ≤≡ +-right y p n')
      ≤≤ (+-monoʳ p h' ≤≡ trans (+-assoc z p' p) (cong (z +_) (+-comm p' p)))

  holds-minimum : ∀ x y w w' →
    (x ≼ y + minimum w w') ⇔ ((x ≼ y + w) × (x ≼ y + w'))
  holds-minimum x y (p ⊖ n) (p' ⊖ n') = equivalence to from
    where
    left-sum : x + (n + n') ≡ (x + n) + n'
    left-sum = sym (+-assoc x n n')
    right-sum : x + (n + n') ≡ (x + n') + n
    right-sum = trans left-sum (+-right x n n')
    left-bound : y + (p + n') ≡ (y + p) + n'
    left-bound = sym (+-assoc y p n')
    right-bound : y + (p' + n) ≡ (y + p') + n
    right-bound = sym (+-assoc y p' n)
    to : x + (n + n') ≤ y + min (p + n') (p' + n) → (x + n ≤ y + p) × (x + n' ≤ y + p')
    to h with _⇔_.to (≤-min (y + (p + n')) (y + (p' + n))) (h ≤≡ +-min y (p + n') (p' + n))
    ... | l , r = +-cancelʳ n' (≤-cong left-sum left-bound l)
                , +-cancelʳ n (≤-cong right-sum right-bound r)
    from : (x + n ≤ y + p) × (x + n' ≤ y + p') → x + (n + n') ≤ y + min (p + n') (p' + n)
    from (l , r) =
      _⇔_.from (≤-min (y + (p + n')) (y + (p' + n)))
        (≤-cong (sym left-sum) (sym left-bound) (+-monoʳ n' l)
        , ≤-cong (sym right-sum) (sym right-bound) (+-monoʳ n r))
      ≤≡ sym (+-min y (p + n') (p' + n))

  -- The Boolean comparison in leq against the inductive order.
  leq-≤ : ∀ a b → (a < suc b) ≡ true → a ≤ b
  leq-≤ zero b h = z≤n
  leq-≤ (suc a) (suc b) h = s≤s (leq-≤ a b h)

  ≤-leq : ∀ a b → a ≤ b → (a < suc b) ≡ true
  ≤-leq zero b p = refl
  ≤-leq (suc a) (suc b) (s≤s p) = ≤-leq a b p

  leq-false : ∀ a b → (a < suc b) ≡ false → ¬ (a ≤ b)
  leq-false (suc a) zero h ()
  leq-false (suc a) (suc b) h (s≤s p) = leq-false a b h p

  holds-leq : ∀ x y w w' → leq w w' ≡ true → x ≼ y + w → x ≼ y + w'
  holds-leq x y (p ⊖ n) (p' ⊖ n') h e = +-cancelʳ n
    (+-right x n' n ≡≤ (+-monoʳ n' e ≤≡ +-assoc y p n')
      ≤≤ (+-monoˡ y (leq-≤ (p + n') (p' + n) h) ≤≡ sym (+-assoc y p' n)))

  ⇔-refl : {A : Set} → A ⇔ A
  ⇔-refl = equivalence (λ a → a) (λ a → a)

  ⇔-sym : {A B : Set} → A ⇔ B → B ⇔ A
  ⇔-sym (equivalence f g) = equivalence g f

  ⇔-trans : {A B C : Set} → A ⇔ B → B ⇔ C → A ⇔ C
  ⇔-trans (equivalence f g) (equivalence f' g') =
    equivalence (λ a → f' (f a)) (λ c → g (g' c))

  ×-cong : {A B C D : Set} → A ⇔ C → B ⇔ D → (A × B) ⇔ (C × D)
  ×-cong (equivalence f g) (equivalence f' g') =
    equivalence (λ { (a , b) → f a , f' b }) (λ { (c , d) → g c , g' d })

  ----------------------------------------------------------------------
  -- Contracts of weight, negative, label_leq, meet and compose

  -- weight: every label is a non-strict bound by its weight.
  weight-sound : ∀ l x y → Holds l x y ⇔ (x ≼ y + label-weight l)
  weight-sound (label le w) x y = ⇔-refl
  weight-sound (label lt w) x y = ⇔-sym (holds-pred x y w)

  -- negative_loop: a self-loop is satisfiable exactly when its label
  -- is not negative. The size on the loop is irrelevant.
  loop-weight : ∀ x w → (x ≼ x + w) ⇔ (below-zero w ≡ false)
  loop-weight x (p ⊖ n) =
    equivalence (λ e → ≤-false p n (+-cancelˡ x e)) (λ h → +-monoˡ x (<-false p n h))

  self-loop : ∀ l x → Holds l x x ⇔ (negative l ≡ false)
  self-loop l x = ⇔-trans (weight-sound l x x) (loop-weight x (label-weight l))

  -- label_leq compares weights, whatever the two comparisons are.
  label-leq-weight : ∀ l l' → label-leq l l' ≡ leq (label-weight l) (label-weight l')
  label-leq-weight (label lt (p ⊖ n)) (label lt (p' ⊖ n'))
    rewrite +-suc p n' | +-suc p' n = refl
  label-leq-weight (label le w) (label le w') = refl
  label-leq-weight (label lt w) (label le w') = refl
  label-leq-weight (label le (p ⊖ n)) (label lt (p' ⊖ n'))
    rewrite +-suc p n' = refl

  label-leq-sound : ∀ l l' x y → label-leq l l' ≡ true → Holds l x y → Holds l' x y
  label-leq-sound l l' x y h e =
    _⇔_.from (weight-sound l' x y)
      (holds-leq x y (label-weight l) (label-weight l')
        (trans (sym (label-leq-weight l l')) h)
        (_⇔_.to (weight-sound l x y) e))

  -- A rejected comparison has a counterexample: the sizes realising the
  -- first weight exactly.
  record Counterexample (l l' : Label) : Set where
    constructor counterexample
    field
      x y : ℕ
      holds : Holds l x y
      fails : ¬ Holds l' x y

  weight-false : ∀ w w' → leq w w' ≡ false →
    (plus w ≼ minus w + w) × ¬ (plus w ≼ minus w + w')
  weight-false (p ⊖ n) (p' ⊖ n') h =
    ≤-cong refl (+-comm p n) ≤-refl
    , λ e → leq-false (p + n') (p' + n) h (e ≤≡ +-comm n p')

  label-leq-complete : ∀ l l' → label-leq l l' ≡ false → Counterexample l l'
  label-leq-complete l l' h with
    weight-false (label-weight l) (label-weight l') (trans (sym (label-leq-weight l l')) h)
  ... | e , f = counterexample (plus (label-weight l)) (minus (label-weight l))
    (_⇔_.from (weight-sound l _ _) e)
    (λ g → f (_⇔_.to (weight-sound l' _ _) g))

  -- Hence label_leq decides entailment between labels over all sizes.
  label-leq-exact : ∀ l l' →
    (label-leq l l' ≡ true) ⇔ (∀ x y → Holds l x y → Holds l' x y)
  label-leq-exact l l' = equivalence (λ h x y → label-leq-sound l l' x y h) from
    where
    from : (∀ x y → Holds l x y → Holds l' x y) → label-leq l l' ≡ true
    from entails with label-leq l l' in h
    ... | true = refl
    ... | false with label-leq-complete l l' h
    ...   | counterexample x y e f with f (entails x y e)
    ...     | ()

  -- meet: the label kept for two parallel edges is their conjunction.
  meet-sound : ∀ l l' x y → Holds (meet l l') x y ⇔ (Holds l x y × Holds l' x y)
  meet-sound (label lt w) (label lt w') x y = holds-minimum (suc x) y w w'
  meet-sound (label le w) (label le w') x y = holds-minimum x y w w'
  meet-sound (label lt w) (label le w') x y =
    ⇔-trans (holds-minimum (suc x) y w (succ w')) (×-cong ⇔-refl (holds-succ x y w'))
  meet-sound (label le w) (label lt w') x y =
    ⇔-trans (holds-minimum (suc x) y (succ w) w') (×-cong (holds-succ x y w) ⇔-refl)

  -- compose: following two edges yields an edge every model satisfies.
  compose-sound : ∀ l l' x y z → Holds l x y → Holds l' y z → Holds (compose l l') x z
  compose-sound (label lt w) (label lt w') x y z h h' =
    _⇔_.from (holds-pred (suc x) z (add w w'))
      (holds-add (suc (suc x)) (suc y) z w w' (holds-suc (suc x) y w h) h')
  compose-sound (label lt w) (label le w') x y z h h' = holds-add (suc x) y z w w' h h'
  compose-sound (label le w) (label lt w') x y z h h' =
    holds-add (suc x) (suc y) z w w' (holds-suc x y w h) h'
  compose-sound (label le w) (label le w') x y z h h' = holds-add x y z w w' h h'

------------------------------------------------------------------------
-- The constraint graph

-- A graph is a list of edges between numbered nodes, and a valuation
-- assigns a finite size to each node. insert keeps one edge per pair
-- as the meet of those inserted, transitive_closure adds composites,
-- and negative_loop looks for a negative self-loop. The Hashtbl order
-- in size_solver.ml does not matter: satisfaction is per edge.
module Graphs where
  open Labels using
    (Label; Holds; meet; compose; negative; meet-sound; compose-sound; self-loop;
     _×_; _,_; _⇔_; equivalence; ⊥; ¬_; sym)

  record Edge : Set where
    constructor edge
    field
      source target : ℕ
      lab : Label

  Satisfied : (ℕ → ℕ) → Edge → Set
  Satisfied ρ (edge s t l) = Holds l (ρ s) (ρ t)

  infixr 5 _∷_
  data All {A : Set} (P : A → Set) : List A → Set where
    [] : All P []
    _∷_ : ∀ {x xs} → P x → All P xs → All P (x ∷ xs)

  Sat : (ℕ → ℕ) → List Edge → Set
  Sat ρ = All (Satisfied ρ)

  and : Bool → Bool → Bool
  and true b = b
  and false b = false

  or : Bool → Bool → Bool
  or true b = true
  or false b = b

  and-left : ∀ {a b} → and a b ≡ true → a ≡ true
  and-left {true} h = refl

  and-right : ∀ {a b} → and a b ≡ true → b ≡ true
  and-right {true} h = h

  ==-sound : ∀ a b → (a == b) ≡ true → a ≡ b
  ==-sound zero zero h = refl
  ==-sound (suc a) (suc b) h = cong suc (==-sound a b h)

  ----------------------------------------------------------------------
  -- lookup and insert

  lookup : ℕ → ℕ → List Edge → Maybe Label
  lookup s t [] = nothing
  lookup s t (edge s' t' l ∷ es) with and (s' == s) (t' == t)
  ... | true = just l
  ... | false = lookup s t es

  lookup-sound : ∀ ρ s t g l → lookup s t g ≡ just l → Sat ρ g → Holds l (ρ s) (ρ t)
  lookup-sound ρ s t (edge s' t' l' ∷ es) l h (e ∷ rest)
    with and (s' == s) (t' == t) in hit
  ... | true with ==-sound s' s (and-left hit) | ==-sound t' t (and-right hit) | h
  ...   | refl | refl | refl = e
  lookup-sound ρ s t (edge s' t' l' ∷ es) l h (e ∷ rest)
      | false = lookup-sound ρ s t es l h rest

  insert : ℕ → ℕ → Label → List Edge → List Edge
  insert s t l [] = edge s t l ∷ []
  insert s t l (edge s' t' l' ∷ es) with and (s' == s) (t' == t)
  ... | true = edge s' t' (meet l' l) ∷ es
  ... | false = edge s' t' l' ∷ insert s t l es

  -- Inserting an edge adds exactly its constraint to the models.
  insert-sat : ∀ ρ s t l g → Sat ρ (insert s t l g) ⇔ (Sat ρ g × Holds l (ρ s) (ρ t))
  insert-sat ρ s t l [] =
    equivalence (λ { (h ∷ []) → [] , h }) (λ { ([] , h) → h ∷ [] })
  insert-sat ρ s t l (edge s' t' l' ∷ es) with and (s' == s) (t' == t) in hit
  ... | true with ==-sound s' s (and-left hit) | ==-sound t' t (and-right hit)
  ...   | refl | refl = equivalence to from
    where
    to : Sat ρ (edge s t (meet l' l) ∷ es) → Sat ρ (edge s t l' ∷ es) × Holds l (ρ s) (ρ t)
    to (h ∷ rest) with _⇔_.to (meet-sound l' l (ρ s) (ρ t)) h
    ... | old , new = (old ∷ rest) , new
    from : Sat ρ (edge s t l' ∷ es) × Holds l (ρ s) (ρ t) → Sat ρ (edge s t (meet l' l) ∷ es)
    from ((old ∷ rest) , new) = _⇔_.from (meet-sound l' l (ρ s) (ρ t)) (old , new) ∷ rest
  insert-sat ρ s t l (edge s' t' l' ∷ es) | false = equivalence to from
    where
    to : Sat ρ (edge s' t' l' ∷ insert s t l es) → Sat ρ (edge s' t' l' ∷ es) × Holds l (ρ s) (ρ t)
    to (h ∷ rest) with _⇔_.to (insert-sat ρ s t l es) rest
    ... | rest' , new = (h ∷ rest') , new
    from : Sat ρ (edge s' t' l' ∷ es) × Holds l (ρ s) (ρ t) → Sat ρ (edge s' t' l' ∷ insert s t l es)
    from ((h ∷ rest) , new) = h ∷ _⇔_.from (insert-sat ρ s t l es) (rest , new)

  -- List.iter insert, as in graph_of_constraints and each closure step.
  insert-all : List Edge → List Edge → List Edge
  insert-all [] g = g
  insert-all (edge s t l ∷ es) g = insert-all es (insert s t l g)

  insert-all-sat : ∀ ρ es g → Sat ρ (insert-all es g) ⇔ (Sat ρ g × Sat ρ es)
  insert-all-sat ρ [] g = equivalence (λ h → h , []) (λ { (h , []) → h })
  insert-all-sat ρ (edge s t l ∷ es) g = equivalence to from
    where
    to : Sat ρ (insert-all es (insert s t l g)) → Sat ρ g × Sat ρ (edge s t l ∷ es)
    to h with _⇔_.to (insert-all-sat ρ es (insert s t l g)) h
    ... | inserted , rest with _⇔_.to (insert-sat ρ s t l g) inserted
    ...   | old , new = old , (new ∷ rest)
    from : Sat ρ g × Sat ρ (edge s t l ∷ es) → Sat ρ (insert-all es (insert s t l g))
    from (old , (new ∷ rest)) =
      _⇔_.from (insert-all-sat ρ es (insert s t l g))
        (_⇔_.from (insert-sat ρ s t l g) (old , new) , rest)

  -- graph_of_constraints has the models of its edges.
  graph-of-edges : ∀ ρ es → Sat ρ (insert-all es []) ⇔ Sat ρ es
  graph-of-edges ρ es = equivalence
    (λ h → _×_.snd (_⇔_.to (insert-all-sat ρ es []) h))
    (λ h → _⇔_.from (insert-all-sat ρ es []) ([] , h))

  ----------------------------------------------------------------------
  -- transitive_closure

  concat-map : {A B : Set} → (A → List B) → List A → List B
  concat-map f [] = []
  concat-map f (x ∷ xs) = f x ++ concat-map f xs

  filter-map : {A B : Set} → (A → Maybe B) → List A → List B
  filter-map f [] = []
  filter-map f (x ∷ xs) with f x
  ... | nothing = filter-map f xs
  ... | just y = y ∷ filter-map f xs

  all-++ : ∀ {A : Set} {P : A → Set} xs ys → All P xs → All P ys → All P (xs ++ ys)
  all-++ [] ys [] q = q
  all-++ (x ∷ xs) ys (p ∷ ps) q = p ∷ all-++ xs ys ps q

  all-concat-map : ∀ {A B : Set} {P : B → Set} (f : A → List B) xs →
    (∀ x → All P (f x)) → All P (concat-map f xs)
  all-concat-map f [] h = []
  all-concat-map f (x ∷ xs) h = all-++ (f x) (concat-map f xs) (h x) (all-concat-map f xs h)

  data Optional {B : Set} (P : B → Set) : Maybe B → Set where
    absent : Optional P nothing
    present : ∀ {y} → P y → Optional P (just y)

  all-filter-map : ∀ {A B : Set} {P : B → Set} (f : A → Maybe B) xs →
    (∀ x → Optional P (f x)) → All P (filter-map f xs)
  all-filter-map f [] h = []
  all-filter-map f (x ∷ xs) h with f x | h x
  ... | nothing | absent = all-filter-map f xs h
  ... | just y | present p = p ∷ all-filter-map f xs h

  -- The edges one step adds through via, read from the graph before
  -- the step, as in the List.concat_map of transitive_closure.
  composite : Label → ℕ → ℕ → Maybe Label → Maybe Edge
  composite first s t nothing = nothing
  composite first s t (just second) = just (edge s t (compose first second))

  from-source : List Edge → ℕ → List ℕ → ℕ → Maybe Label → List Edge
  from-source g via all s nothing = []
  from-source g via all s (just first) =
    filter-map (λ t → composite first s t (lookup via t g)) all

  added : List Edge → ℕ → List ℕ → List Edge
  added g via all = concat-map (λ s → from-source g via all s (lookup s via g)) all

  added-sound : ∀ ρ g via all → Sat ρ g → Sat ρ (added g via all)
  added-sound ρ g via all sat = all-concat-map _ all source
    where
    second : ∀ s first → Holds first (ρ s) (ρ via) → ∀ t m →
      (∀ l → m ≡ just l → Holds l (ρ via) (ρ t)) →
      Optional (Satisfied ρ) (composite first s t m)
    second s first h t nothing k = absent
    second s first h t (just l) k =
      present (compose-sound first l (ρ s) (ρ via) (ρ t) h (k l refl))
    sources : ∀ s m → (∀ l → m ≡ just l → Holds l (ρ s) (ρ via)) →
      Sat ρ (from-source g via all s m)
    sources s nothing k = []
    sources s (just first) k = all-filter-map _ all (λ t →
      second s first (k first refl) t (lookup via t g)
        (λ l e → lookup-sound ρ via t g l e sat))
    source : ∀ s → Sat ρ (from-source g via all s (lookup s via g))
    source s = sources s (lookup s via g) (λ l e → lookup-sound ρ s via g l e sat)

  step : List ℕ → List Edge → ℕ → List Edge
  step all g via = insert-all (added g via all) g

  -- transitive_closure reads the node list once, then visits each node.
  closure-from : List ℕ → List ℕ → List Edge → List Edge
  closure-from all [] g = g
  closure-from all (via ∷ vias) g = closure-from all vias (step all g via)

  transitive-closure : List ℕ → List Edge → List Edge
  transitive-closure all g = closure-from all all g

  step-sat : ∀ ρ all g via → Sat ρ (step all g via) ⇔ Sat ρ g
  step-sat ρ all g via = equivalence
    (λ h → _×_.fst (_⇔_.to (insert-all-sat ρ (added g via all) g) h))
    (λ h → _⇔_.from (insert-all-sat ρ (added g via all) g) (h , added-sound ρ g via all h))

  closure-from-sat : ∀ ρ all vias g → Sat ρ (closure-from all vias g) ⇔ Sat ρ g
  closure-from-sat ρ all [] g = equivalence (λ h → h) (λ h → h)
  closure-from-sat ρ all (via ∷ vias) g = equivalence
    (λ h → _⇔_.to (step-sat ρ all g via) (_⇔_.to (closure-from-sat ρ all vias (step all g via)) h))
    (λ h → _⇔_.from (closure-from-sat ρ all vias (step all g via)) (_⇔_.from (step-sat ρ all g via) h))

  -- The closure has exactly the models of the original graph, for any
  -- list of intermediate nodes.
  closure-sat : ∀ ρ all g → Sat ρ (transitive-closure all g) ⇔ Sat ρ g
  closure-sat ρ all g = closure-from-sat ρ all all g

  ----------------------------------------------------------------------
  -- negative_loop

  negative-loop : List Edge → Bool
  negative-loop [] = false
  negative-loop (edge s t l ∷ es) = or (and (s == t) (negative l)) (negative-loop es)

  bool-clash : false ≡ true → ⊥
  bool-clash ()

  negative-loop-unsat : ∀ ρ g → negative-loop g ≡ true → ¬ Sat ρ g
  negative-loop-unsat ρ (edge s t l ∷ es) h (e ∷ rest) with and (s == t) (negative l) in loop
  ... | true with ==-sound s t (and-left loop)
  ...   | refl = bool-clash (trans (sym (_⇔_.to (self-loop l (ρ s)) e)) (and-right loop))
  negative-loop-unsat ρ (edge s t l ∷ es) h (e ∷ rest) | false = negative-loop-unsat ρ es h rest

  -- Hence the Error of hypothesis_graph and constraint_graph after
  -- transitive_closure finds no assignment of finite sizes.
  closure-negative-loop : ∀ ρ all g → negative-loop (transitive-closure all g) ≡ true → ¬ Sat ρ g
  closure-negative-loop ρ all g h sat =
    negative-loop-unsat ρ (transitive-closure all g) h (_⇔_.from (closure-sat ρ all g) sat)
