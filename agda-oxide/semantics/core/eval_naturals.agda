{-# OPTIONS --safe --without-K #-}

module eval_naturals where

open import Agda.Builtin.Nat using (zero; suc; _+_; _-_) renaming (Nat to ℕ)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Char using (Char; primCharToNat)
open import Agda.Builtin.Char.Properties using (primCharToNatInjective)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.String using (String; primStringToList; primStringFromList)
open import Agda.Builtin.String.Properties
  using (primStringToListInjective; primStringFromListInjective)
open import Agda.Builtin.Strict using (primForce; primForceLemma)
open import Agda.Builtin.Word using (Word64; primWord64FromNat; primWord64ToNat)
open import Agda.Builtin.Word.Properties using (primWord64ToNatInjective)
open import eval_bounds using (+-suc; +-∸-cancelˡ)

-- A numeral has a ready head. A variable needs the propositional witness.
strict-ready : ∀ (f : ℕ → ℕ) → primForce 2 f ≡ f 2
strict-ready f = refl

strict-witness : ∀ (x : ℕ) (f : ℕ → ℕ) → primForce x f ≡ f x
strict-witness x f = primForceLemma x f

word-zero : primWord64ToNat (primWord64FromNat 0) ≡ 0
word-zero = refl

word-low-boundary : primWord64ToNat (primWord64FromNat 4294967295) ≡ 4294967295
word-low-boundary = refl

word-high-boundary : primWord64ToNat (primWord64FromNat 4294967296) ≡ 4294967296
word-high-boundary = refl

word-tagged-maximum : primWord64ToNat (primWord64FromNat 4611686018427387903) ≡ 4611686018427387903
word-tagged-maximum = refl

-- A simultaneous predecessor call can change the accumulator's type.
-- Its result for strictly ordered inputs is independent of that argument.
module StrictDescent {a b} (P : ℕ → ℕ → Set a) (B : Set b)
    (base : B) (other : (n : ℕ) → P n zero → B)
    (step : (n m : ℕ) → P (suc n) (suc m) → P n m) where
  open import Agda.Builtin.Nat using (_<_)

  run : (n m : ℕ) → P n m → B
  run n zero p = other n p
  run zero (suc m) p = base
  run (suc n) (suc m) p = run n m (step n m p)

  strict : (n m : ℕ) (p : P n m) → (n < m) ≡ true → run n m p ≡ base
  strict zero zero p ()
  strict (suc n) zero p ()
  strict zero (suc m) p lt = refl
  strict (suc n) (suc m) p lt = strict n m (step n m p) lt

-- A tail call on both predecessors preserves the result after removing
-- the common successor prefix. Both terminal cases stay with the caller.
module CommonDescent where
  common : ℕ → ℕ → ℕ
  common m zero = zero
  common zero (suc n) = zero
  common (suc m) (suc n) = suc (common m n)

  chain : ∀ {a} {A : Set a} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
  chain refl q = q

  reduce : ∀ {a} {A : Set a} (f : ℕ → ℕ → A)
    → (∀ m n → f (suc m) (suc n) ≡ f m n)
    → ∀ m n → f m n ≡ f (m - common m n) (n - common m n)
  reduce f step m zero = refl
  reduce f step zero (suc n) = refl
  reduce f step (suc m) (suc n) = chain (step m n) (reduce f step m n)

module WideNaturals where
  open import Agda.Builtin.Nat using (_*_; div-helper; mod-helper)
  open import Agda.Builtin.String using (primShowNat)

  carry : suc 4611686018427387903 ≡ 4611686018427387904
  carry = refl
  back : 4611686018427387904 - 1 ≡ 4611686018427387903
  back = refl
  product : 4294967296 * 4294967296 ≡ 18446744073709551616
  product = refl
  hex : 0x1_0000_0000_0000_0000 ≡ 18446744073709551616
  hex = refl
  word : primWord64ToNat (primWord64FromNat 18446744073709551615) ≡ 18446744073709551615
  word = refl
  wrap : primWord64ToNat (primWord64FromNat 18446744073709551617) ≡ 1
  wrap = refl
  decimal : primShowNat 18446744073709551616 ≡ "18446744073709551616"
  decimal = refl
  quotient : div-helper 0 2 18446744073709551616 2 ≡ 6148914691236517205
  quotient = refl
  remainder : mod-helper 0 2 18446744073709551616 2 ≡ 1
  remainder = refl
  pred : ℕ → ℕ
  pred zero = zero
  pred (suc n) = n
  boundary : pred 4611686018427387904 ≡ 4611686018427387903
  boundary = refl

word-injective-refl : ∀ (word : Word64) →
  primWord64ToNatInjective word word refl ≡ refl
word-injective-refl word = refl

char-code : primCharToNat 'λ' ≡ 955
char-code = refl

char-injective-refl : ∀ (char : Char) →
  primCharToNatInjective char char refl ≡ refl
char-injective-refl char = refl

string-to-list-injective-refl : ∀ (text : String) →
  primStringToListInjective text text refl ≡ refl
string-to-list-injective-refl text = refl

string-from-list-injective-refl : ∀ (chars : List Char) →
  primStringFromListInjective chars chars refl ≡ refl
string-from-list-injective-refl chars = refl

string-list-round-trip : primStringFromList (primStringToList "λ😀") ≡ "λ😀"
string-list-round-trip = refl

list-string-round-trip : primStringToList (primStringFromList ('λ' ∷ [])) ≡ ('λ' ∷ [])
list-string-round-trip = refl

module OpenAddition where
  predecessor : ∀ {x y} → suc x ≡ suc y → x ≡ y
  predecessor refl = refl

  -- Peeling the same suspended prefix preserves the original obligation.
  cancel : ∀ k {x y} → k + x ≡ k + y → x ≡ y
  cancel zero p = p
  cancel (suc k) p = cancel k (predecessor p)

  extend : ∀ k {x y} → x ≡ y → k + x ≡ k + y
  extend k refl = refl

  -- In an open context, the tail is a rigid head with its eliminations.
  -- The caller supplies the typed comparison of those complete tails.
  -- Addition here splits on its first argument.
  module Rigid (Tail : Set) (same : Tail → Tail → Set) where
    data Normal : Set where
      z : Normal
      var : Tail → Normal
      s : Normal → Normal

    prefix : ℕ → Normal → Normal
    prefix zero t = t
    prefix (suc n) t = s (prefix n t)

    data Converts : Normal → Normal → Set where
      zeros : Converts z z
      rigid : ∀ {x y} → same x y → Converts (var x) (var y)
      step : ∀ {u v} → Converts u v → Converts (s u) (s v)

    -- After the common successors, unequal counts would compare a
    -- successor against a rigid head. Neither can convert to the other.
    counts : ∀ m n {x y} →
      Converts (prefix m (var x)) (prefix n (var y)) → m ≡ n
    counts zero zero (rigid eq) = refl
    counts zero (suc n) ()
    counts (suc m) zero ()
    counts (suc m) (suc n) (step eq) rewrite counts m n eq = refl

    tails : ∀ n {x y} →
      Converts (prefix n (var x)) (prefix n (var y)) → same x y
    tails zero (rigid eq) = eq
    tails (suc n) (step eq) = tails n eq

    restore : ∀ n {x y} → same x y →
      Converts (prefix n (var x)) (prefix n (var y))
    restore zero eq = rigid eq
    restore (suc n) eq = step (restore n eq)

    data Empty : Set where

    -- A numeral reaches zero instead of a rigid tail.
    no-literal : ∀ m n {x} → Converts (prefix m (var x)) (prefix n z) → Empty
    no-literal zero zero ()
    no-literal zero (suc n) ()
    no-literal (suc m) zero ()
    no-literal (suc m) (suc n) (step eq) = no-literal m n eq

    -- One observation returns a predecessor that is still compact.
    data Offset : Set where
      offset : ℕ → Tail → Offset

    data View : Set where
      blocked : Tail → View
      successor : Offset → View

    observe : Offset → View
    observe (offset zero x) = blocked x
    observe (offset (suc n) x) = successor (offset n x)

    expand : Offset → Normal
    expand (offset n x) = prefix n (var x)

    expose : View → Normal
    expose (blocked x) = var x
    expose (successor rest) = s (expand rest)

    observe-correct : ∀ a → expose (observe a) ≡ expand a
    observe-correct (offset zero x) = refl
    observe-correct (offset (suc n) x) = refl

    peel : ℕ → Offset → Maybe Offset
    peel zero a = just a
    peel (suc k) a with observe a
    ... | blocked _ = nothing
    ... | successor rest = peel k rest

    peel-prefix : ∀ k n x → peel k (offset (k + n) x) ≡ just (offset n x)
    peel-prefix zero n x = refl
    peel-prefix (suc k) n x = peel-prefix k n x

    stop-at-tail : ∀ n x → peel (suc n) (offset n x) ≡ nothing
    stop-at-tail zero x = refl
    stop-at-tail (suc n) x = stop-at-tail n x

    -- Re-evaluating the quoted application with a concrete tail gives
    -- the same numeral as substituting through every eager successor.
    substitute : (Tail → ℕ) → Normal → Normal
    substitute ρ z = z
    substitute ρ (var x) = prefix (ρ x) z
    substitute ρ (s t) = s (substitute ρ t)

    concrete : ∀ ρ n x →
      substitute ρ (expand (offset n x)) ≡ prefix (n + ρ x) z
    concrete ρ zero x = refl
    concrete ρ (suc n) x rewrite concrete ρ n x = refl

    -- An assignment respecting the comparison of the tails preserves
    -- every successful open comparison.
    preserves : ∀ ρ → (∀ {x y} → same x y → ρ x ≡ ρ y) →
      ∀ {u v} → Converts u v → substitute ρ u ≡ substitute ρ v
    preserves ρ respects zeros = refl
    preserves ρ respects (rigid eq) rewrite respects eq = refl
    preserves ρ respects (step eq) rewrite preserves ρ respects eq = refl

  -- A failed open comparison need not stay unequal under substitution.
  -- Assigning 1 to one variable and 0 to the other closes the gap.
  module ClosingExample where
    open Rigid ℕ (λ x y → x ≡ y) using (Converts; counts; Empty; offset; expand; substitute)

    gap : ∀ n → n ≡ suc n → Empty
    gap zero ()
    gap (suc n) eq = gap n (predecessor eq)

    distinct : ∀ n →
      Converts (expand (offset n 1)) (expand (offset (suc n) 0)) → Empty
    distinct n eq = gap n (counts n (suc n) eq)

    coincide : ∀ n →
      substitute (λ x → x) (expand (offset n 1)) ≡
      substitute (λ x → x) (expand (offset (suc n) 0))
    coincide zero = refl
    coincide (suc n) rewrite coincide n = refl
