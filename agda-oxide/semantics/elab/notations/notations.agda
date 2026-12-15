{-# OPTIONS --safe --without-K #-}

module notations where

open import Agda.Builtin.Nat using (zero; suc; _==_) renaming (Nat to ℕ)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)

-- A `syntax` declaration gives a notation as a row of tokens. A token that
-- names an argument of the declaration is a hole; every other token is a
-- part of the notation's name. Tokens and names are numbers here.

infix 4 _∈ᵇ_

_∈ᵇ_ : ℕ → List ℕ → Bool
x ∈ᵇ [] = false
x ∈ᵇ (y ∷ ys) with x == y
... | true = true
... | false = x ∈ᵇ ys

data Piece : Set where
  hole part : ℕ → Piece

pieces : List ℕ → List ℕ → List Piece
pieces names [] = []
pieces names (t ∷ ts) with t ∈ᵇ names
... | true = hole t ∷ pieces names ts
... | false = part t ∷ pieces names ts

length : {A : Set} → List A → ℕ
length [] = zero
length (_ ∷ xs) = suc (length xs)

-- Every token is one piece of the notation: a hole or a name part.
pieces-length : ∀ names ts → length (pieces names ts) ≡ length ts
pieces-length names [] = refl
pieces-length names (t ∷ ts) with t ∈ᵇ names
... | true rewrite pieces-length names ts = refl
... | false rewrite pieces-length names ts = refl

-- The holes of a notation, in its order.
holes : List Piece → List ℕ
holes [] = []
holes (hole x ∷ ps) = x ∷ holes ps
holes (part _ ∷ ps) = holes ps

==-sound : ∀ m n → (m == n) ≡ true → m ≡ n
==-sound zero zero r = refl
==-sound (suc m) (suc n) r rewrite ==-sound m n r = refl

==-refl : ∀ n → (n == n) ≡ true
==-refl zero = refl
==-refl (suc n) = ==-refl n

-- A hole is a name of the declaration,
holes-named : ∀ names ts x →
  (x ∈ᵇ holes (pieces names ts)) ≡ true → (x ∈ᵇ names) ≡ true
holes-named names (t ∷ ts) x q with t ∈ᵇ names in known
holes-named names (t ∷ ts) x q | true with x == t in same
holes-named names (t ∷ ts) x q | true | true rewrite ==-sound x t same = known
holes-named names (t ∷ ts) x q | true | false = holes-named names ts x q
holes-named names (t ∷ ts) x q | false = holes-named names ts x q

-- and a name of the declaration that the notation mentions is a hole of it.
named-hole : ∀ names ts x → (x ∈ᵇ names) ≡ true → (x ∈ᵇ ts) ≡ true →
  (x ∈ᵇ holes (pieces names ts)) ≡ true
named-hole names (t ∷ ts) x named q with x == t in same
named-hole names (t ∷ ts) x named q | true
  rewrite ==-sound x t same | named | ==-refl t = refl
named-hole names (t ∷ ts) x named q | false with t ∈ᵇ names
... | true rewrite same = named-hole names ts x named q
... | false = named-hole names ts x named q

-- Two name parts in a row are refused: between two parts stands a hole.
separated : List Piece → Bool
separated [] = true
separated (hole _ ∷ ps) = separated ps
separated (part _ ∷ []) = true
separated (part _ ∷ hole _ ∷ ps) = separated ps
separated (part _ ∷ part _ ∷ ps) = false

separated-tail : ∀ p ps → separated (p ∷ ps) ≡ true → separated ps ≡ true
separated-tail (hole _) ps q = q
separated-tail (part _) [] q = refl
separated-tail (part _) (hole _ ∷ ps) q = q

-- That every hole occurs once, the fixity of the notation, and its use in
-- expressions are covered by the executable cases.

-- Like a fixity, a notation can be declared before its target in the same
-- block. It is in scope from the target's declaration on, so the
-- constructors of a datatype can use the notation of the datatype itself.
module EarlySyntax where
  open import Agda.Builtin.Nat using (_+_)

  infix 4 Step
  syntax Step R x y = x ⟨ R ⟩⁺ y

  data Step (R : ℕ → ℕ → Set) : ℕ → ℕ → Set where
    [_]  : ∀ {x y} → R x y → x ⟨ R ⟩⁺ y
    _∷⁺_ : ∀ {x y z} → R x y → y ⟨ R ⟩⁺ z → x ⟨ R ⟩⁺ z

  steps : ∀ {R x y} → x ⟨ R ⟩⁺ y → ℕ
  steps [ _ ] = 1
  steps (_ ∷⁺ rest) = suc (steps rest)

  data Next : ℕ → ℕ → Set where
    next : ∀ n → Next n (suc n)

  two : 0 ⟨ Next ⟩⁺ 2
  two = next 0 ∷⁺ [ next 1 ]

  _ : steps two ≡ 2
  _ = refl

  -- A notation over a module parameter waits for the target there too.
  module _ (k : ℕ) where
    syntax Shift k m = m ≫[ k ]

    Shift : ℕ → ℕ → ℕ
    Shift k m = m + k

    shifted : ℕ → ℕ
    shifted m = m ≫[ k ]

  _ : shifted 3 4 ≡ 7
  _ = refl

-- The syntax binder projects the two indices of the same pair.
module PairBinder where
  open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)

  infix 2 Σ-syntax
  Σ-syntax : (A : Set) → (A → Set) → Set
  Σ-syntax = Σ
  syntax Σ-syntax A (λ x → B) = Σ[ x ∈ A ] B

  EqualPair : Set
  EqualPair = Σ[ (m , n) ∈ (Σ ℕ (λ _ → ℕ)) ] m ≡ n

  equal : (p : EqualPair) → fst (fst p) ≡ snd (fst p)
  equal p = snd p

  diagonal : (n : ℕ) → EqualPair
  diagonal n = (n , n) , refl

  computes : (n : ℕ) → equal (diagonal n) ≡ refl
  computes n = refl

  ∂_ : ℕ → ℕ
  ∂ n = suc n

  shadow : (n : ℕ) → Σ[ ∂ ∈ ℕ ] (n ≡ ∂)
  shadow n = n , refl

  restored : (n : ℕ) → ∂ (fst (shadow n)) ≡ suc n
  restored n = refl

-- A binder written `_` binds nothing the notation mentions, so several
-- arguments may each have one.
module AnonymousBinders where
  data Unit : Set where
    unit : Unit

  select : {A : Set} → Bool → (Unit → A) → (Unit → A) → A
  select true x y = x unit
  select false x y = y unit

  syntax select b (λ _ → x) (λ _ → y) = when b then x else y

  _ : (when true then 1 else 2) ≡ 1
  _ = refl

  _ : (when false then 1 else 2) ≡ 2
  _ = refl
