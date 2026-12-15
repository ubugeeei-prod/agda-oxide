{-# OPTIONS --safe --without-K #-}

module expression where

open import Agda.Builtin.Nat using (zero; suc; _+_) renaming (Nat to ℕ)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)

open import expression_context public
  using (module CheckedWitness; module DifferentArgument; module HiddenEvidence)
open import expression_waiting public
  using (module RecordPattern; module HiddenSplits; at-zero; omitted-pattern; module DeferredAbsurd)
open import expression_binders public
  using (module ArrowScope; second; second-projection; at-two; hidden-pattern)
open import expression_records public
  using (module InferredRecord; module RecordUpdates; module InferredRecordInstance)
open import expression_relations public
  using (join; inferred; same)
open import expression_arguments public
  using (Visibility; explicit; hidden; Telescope; map; consume; explicits; hiddens;
         consume-explicits; +-suc; consume-size; too-many; module Application; none)
open import expression_trees public
  using (Term; atom; _·_; pure; _⊛_; idiom; bracket; apply; erase; erase-all;
         erase-idiom; bracket-identity; stars; length; stars-idiom; +-zero; stars-bracket)
open import expression_systems public
  using (module Boundary)

module InferredLocal where
  id : {A : Set} → A → A
  id x = x

  apply-first : List (ℕ → ℕ) → ℕ
  apply-first [] = zero
  apply-first (f ∷ _) = f 4

  value : ℕ
  value = let functions = id ∷ [] in apply-first functions

  computed : value ≡ 4
  computed = refl

mixed-radices : 0x3_E8 + 0b1_1000 ≡ 1_024
mixed-radices = refl

match-hex : ℕ → ℕ
match-hex 0xA = 1
match-hex _   = 0

matching-radices : match-hex 0b1010 ≡ 1
matching-radices = refl

-- The operators are arbitrary parameters. These equations fix the grouping
-- and the scope of the name introduced by each ordinary bind.
module _ (_>>=_ : ℕ → (ℕ → ℕ) → ℕ) (_>>_ : ℕ → ℕ → ℕ) where

  do-binds-and-sequences : (n : ℕ) →
    (do
      n ← suc n
      3
      x <- suc n
      _ ← 9
      n + x) ≡
    _>>=_ (suc n) (λ y → _>>_ 3 (_>>=_ (suc y) (λ x → _>>=_ 9 (λ _ → y + x))))
  do-binds-and-sequences n = refl

do-terminal-expression : (n : ℕ) → (do n) ≡ n
do-terminal-expression n = refl

-- Two instances can supply bind and both operations. The result chooses
-- the same monad for all three before the hidden argument is looked up.
module NamedContinuation where
  open import Agda.Primitive using (Setω)
  record Monad (M : ∀ {ℓ} → Set ℓ → Set ℓ) : Setω where
    field _>>=_ : ∀ {a b} {A : Set a} {B : Set b} → M A → (A → M B) → M B
  open Monad ⦃ ... ⦄ using (_>>=_)

  record Ops (M : ∀ {ℓ} → Set ℓ → Set ℓ) : Setω where
    field
      get : ∀ {a} {A : Set a} → ℕ → M A
      put : ∀ {a} {A : Set a} → A → M ℕ
  open Ops ⦃ ... ⦄ using (get; put)

  module _ {M : ∀ {ℓ} → Set ℓ → Set ℓ} ⦃ bind : Monad M ⦄ ⦃ actions : Ops M ⦄
           {N : ∀ {ℓ} → Set ℓ → Set ℓ} ⦃ _ : Monad N ⦄ ⦃ _ : Ops N ⦄
           {a b} (A : Set a) (B : A → Set b) where
    demo : ℕ → A → M ℕ
    demo m x = do
      f ← get {A = ∀ {y : A} → B y} m
      put (f {y = x})

    resolves : (n : ℕ) (x : A) →
      demo n x ≡ Monad._>>=_ bind (Ops.get actions {A = ∀ {y : A} → B y} n)
        (λ f → Ops.put actions (f {y = x}))
    resolves n x = refl

module LeftFixity where
  infixl 1 _>>_

  _>>_ : ℕ → ℕ → ℕ
  x >> y = suc x

  do-keeps-its-grouping : (do
    1
    2
    3) ≡ 2
  do-keeps-its-grouping = refl

module OperatorShadowing where
  _>>=_ : {A B : Set} → A → (A → B) → B
  x >>= k = k x

  _>>_ : ℕ → ℕ → ℕ
  x >> y = x + y

  sequence-shadowing : (do
    _>>_ ← (λ (_ _ : ℕ) → 7)
    1
    2) ≡ 7
  sequence-shadowing = refl

  bind-shadowing : (do
    _>>=_ ← (λ (_ : ℕ) (_ : ℕ → ℕ) → 8)
    x ← 1
    x) ≡ 8
  bind-shadowing = refl

module LiteralOverloading where
  open import Agda.Builtin.Int using (Int; negsuc)
  open import Agda.Builtin.String using (String)
  open import Agda.Builtin.Unit using (⊤; tt)
  open import Agda.Builtin.FromNat using (Number)
  open import Agda.Builtin.FromNeg using (Negative)
  open import Agda.Builtin.FromString using (IsString)

  data Wrapped : Set where
    number : ℕ → Wrapped
    label : String → Wrapped

  negate : ℕ → Int
  negate zero = negsuc zero
  negate (suc n) = negsuc n

  instance
    numbers : Number Wrapped
    numbers = record { Constraint = λ _ → ⊤; fromNat = λ n → number n }

    negatives : Negative Int
    negatives = record { Constraint = λ _ → ⊤; fromNeg = λ n → negate n }

    strings : IsString Wrapped
    strings = record { Constraint = λ _ → ⊤; fromString = λ s → label s }

    trivial : ⊤
    trivial = tt

  -- Positive and string literals use their native types without an
  -- unqualified conversion function. Negative literals use FROMNEG.
  ten : ℕ
  ten = 10

  spelling : String
  spelling = "label"

  negative-proof : -0xA ≡ negsuc 9
  negative-proof = refl

  module Renamed where
    open Agda.Builtin.FromNat using () renaming (fromNat to convert-number)
    open Agda.Builtin.FromString using () renaming (fromString to convert-string)

    number-proof : 0b1010 ≡ number ten
    number-proof = refl

    negative-zero : -0 ≡ number zero
    negative-zero = refl

    string-proof : "label" ≡ label spelling
    string-proof = refl
