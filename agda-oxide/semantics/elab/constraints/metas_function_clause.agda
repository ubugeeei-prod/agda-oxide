{-# OPTIONS --safe --without-K #-}
module metas_function_clause where

open import Agda.Builtin.Equality using (_≡_; refl)

data Index : Set where
  base : Index
  step : Index → Index

Family : Set → Index → Set
Family A base = Index
Family A (step n) = A → Family A n

record Operations : Set₁ where
  field
    Carrier : Set → Index → Set
    apply : {A : Set} {n : Index} → Family (Carrier A n) n

module _ (ops : Operations) where
  open Operations ops using (Carrier; apply)

  -- An explicit argument selects the only function clause.
  -- Its type determines the predecessor left open by that selection.
  inferred : {A : Set} (n : Index) → Carrier A (step n) → Family (Carrier A (step n)) n
  inferred n x = apply x

  agrees : {A : Set} (n : Index) (x : Carrier A (step n)) →
           inferred n x ≡ apply {A} {step n} x
  agrees n x = refl

-- When the result family depends on a hidden pair, the second field
-- is fixed in the outer context before the argument is specialized.
module ProjectedFamily where
  open import Agda.Builtin.Sigma using (Σ; _,_; fst)
  ap : ∀ {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
  ap f refl = refl
  data N : Set where
    z : N
    suc : N → N
  data Tag (a : N) : Set where
    tag : Tag a
  record R : Set₁ where
    field T : {b : N} → Σ N (λ _ → N) → Set
  module M (r : R) (a : N) (t : Tag a)
           (op : {p : Σ N (λ _ → N)} → Tag (fst p) → (N → N) → R.T r {a} p) where
    link : {A : Set} (x : A) {y z : A} → x ≡ y → y ≡ z → x ≡ z
    link _ refl refl = refl
    trial : (s b : N) → (λ (x : N) → x) ≡ (λ x → suc x) →
            op {a , s} t (λ x → x) ≡ op {a , s} t (λ x → suc x)
    trial s b p = last
     where
      last = link (op t (λ x → x)) result refl
       where
        result = ap (λ - → op t -) p

    explicit-pair : (s b : N) (p : (λ (x : N) → x) ≡ (λ x → suc x)) →
                    trial s b p ≡ link (op {a , s} t (λ x → x))
                                      (ap (λ f → op {a , s} t f) p) refl
    explicit-pair s b p = refl
