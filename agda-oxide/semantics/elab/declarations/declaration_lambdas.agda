{-# OPTIONS --safe --without-K #-}

module declaration_lambdas where

open import Agda.Builtin.Nat using (zero; suc; _+_) renaming (Nat to ℕ)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)

module GeneralizedClause where
  open import Agda.Builtin.Sigma using (Σ; _,_)
  variable
    P : Bool → Set

  data Holds (F : Σ Bool (λ _ → Bool) → Set) : Set where
    intro : F (true , false) → Holds F

  test : P true → Holds (λ { (x , y) → P x })
  test p = intro p

  computed : (F : Bool → Set) (p : F true) → test {P = F} p ≡ intro p
  computed F p = refl

module LambdaOperands where
  module Boxes where
    data Box : Set where
      ⌞_⌟ : ℕ → Box

  keep-first : ℕ → {extra : ℕ} → Boxes.Box → Boxes.Box → ℕ
  keep-first = λ where p {extra = n} Boxes.⌞ m ⌟ Boxes.⌞ k ⌟ → p + n + m

  separate : ∀ p n m k →
    keep-first p {extra = n} (Boxes.⌞ m ⌟) (Boxes.⌞ k ⌟) ≡ p + n + m
  separate p n m k = refl

  unbox : Boxes.Box → ℕ
  unbox = λ { Boxes.⌞ n ⌟ → n }

  unboxed : ∀ n → unbox (Boxes.⌞ n ⌟) ≡ n
  unboxed n = refl

module LambdaCaptures where
  choose : ℕ → {x y : ℕ} → x ≡ y → ℕ
  choose ignored {x} = λ { refl → x }

  without-first-capture : ∀ {x y : ℕ} (p : x ≡ y) → choose 1 p ≡ choose 2 p
  without-first-capture p = refl

  record Box (size : ℕ) : Set where
    field entry : ℕ

  read : ℕ → (size : ℕ) → Box size → {n : ℕ} → zero ≡ n → ℕ
  read ignored size value = λ { refl → value .Box.entry }

  keep-domain : ∀ size (value : Box size) {n : ℕ} (p : zero ≡ n) →
    read 1 size value p ≡ read 2 size value p
  keep-domain size value p = refl

  data Choice (seed : ℕ) : ℕ → Set where
    marked : ℕ → Choice seed (suc seed)
    unmarked : Choice seed zero

  sum : (seed ignored : ℕ) → {n : ℕ} → Choice seed n → ℕ → ℕ → ℕ
  sum seed ignored =
    λ { (marked delta) → λ x y → seed + delta + x + y
      ; unmarked → λ x y → seed + x + y
      }

  keep-branch-scope : ∀ seed {n : ℕ} (p : Choice seed n) x y →
    sum seed 1 p x y ≡ sum seed 2 p x y
  keep-branch-scope seed p x y = refl

  marked-evaluates : sum 3 10 (marked 4) 5 6 ≡ 18
  marked-evaluates = refl

  unmarked-evaluates : sum 3 10 unmarked 5 6 ≡ 14
  unmarked-evaluates = refl

module CaptureThinning {A : Set} where
  data Selection : List A → List A → Set where
    empty : Selection [] []
    keep : ∀ {value full kept} → Selection full kept →
      Selection (value ∷ full) (value ∷ kept)
    drop : ∀ {value full kept} → Selection full kept →
      Selection (value ∷ full) kept

  data Slot (value : A) : List A → Set where
    newest : ∀ {env} → Slot value (value ∷ env)
    older : ∀ {binder env} → Slot value env → Slot value (binder ∷ env)

  original : ∀ {full kept value} → Selection full kept → Slot value kept → Slot value full
  original empty ()
  original (keep selected) newest = newest
  original (keep selected) (older slot) = older (original selected slot)
  original (drop selected) slot = older (original selected slot)

  _++_ : List A → List A → List A
  [] ++ env = env
  (binder ∷ binders) ++ env = binder ∷ (binders ++ env)

  under : ∀ {full kept} (binders : List A) → Selection full kept →
    Selection (binders ++ full) (binders ++ kept)
  under [] selected = selected
  under (_ ∷ binders) selected = keep (under binders selected)

  shift : ∀ {env value} (binders : List A) → Slot value env →
    Slot value (binders ++ env)
  shift [] slot = slot
  shift (_ ∷ binders) slot = older (shift binders slot)

  preserves-slots : ∀ {full kept value} (binders : List A)
    (selected : Selection full kept) (slot : Slot value kept) →
    original (under binders selected) (shift binders slot)
      ≡ shift binders (original selected slot)
  preserves-slots [] selected slot = refl
  preserves-slots (_ ∷ binders) selected slot
    rewrite preserves-slots binders selected slot = refl

module ConstructorChoice where
  data Left : Set where
    wrap : Bool → Left
  data Right : Set where
    wrap : Bool → Right
  data Result : Set where
    step : Bool → Left → Result
  data Other : Set where
    step : Bool → Right → Other

  apply : {A : Set} {P : A → Set} → ((x : A) → P x) → (x : A) → P x
  apply f x = f x

  case : {A B : Set} → A → (A → B) → B
  case x f = f x

  choose : Bool → Result
  choose x = apply (step x) (case x λ where
    true  → wrap true
    false → wrap false)

  preserves-input : ∀ x → choose x ≡ Result.step x (Left.wrap x)
  preserves-input true  = refl
  preserves-input false = refl
