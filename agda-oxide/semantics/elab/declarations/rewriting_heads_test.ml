let accepts, rejects = Source_cases.(accepts, rejects)
let rewriting = Rewriting_sources_test.rewriting

let register it =
  it "should rule out a projection when another argument is split" (fun () ->
      accepts ~bare:true ~options:rewriting
        {|
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Equality.Rewrite

data D (n : Nat) : Set where
  d : D n

pick : (n : Nat) → D n → Nat → Nat
pick n x zero = n
pick n x (suc i) = n

rule : (n : Nat) (x : D n) (i : Nat) → pick n x i ≡ n
rule n x zero = refl
rule n x (suc i) = refl
{-# REWRITE rule #-}

test : (n : Nat) (x : D n) (i : Nat) → pick n x i ≡ n
test n x i = refl
|});
  it "should match a partial function splitting on its next argument" (fun () ->
      let source =
        {|
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Equality.Rewrite

cons : Nat → (Nat → Nat) → Nat → Nat
cons x xs zero = x
cons x xs (suc i) = xs i

postulate
  read : (Nat → Nat) → Nat
  first : ∀ x xs → read (cons x xs) ≡ x
{-# REWRITE first #-}

test : ∀ x xs → read (cons x xs) ≡ x
test x xs = refl
|}
      in
      accepts ~bare:true ~options:rewriting source;
      rejects ~bare:true ~options:rewriting
        (source
       ^ "wrong : ∀ x xs → read (cons x xs) ≡ suc x\nwrong x xs = refl\n")
        "!=<");
  it "should admit a rule whose function domain uses a type alias" (fun () ->
      accepts ~bare:true ~options:rewriting
        {|
open import Agda.Builtin.Nat using (Nat; zero)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Equality.Rewrite

Family : Set → Set
Family A = Nat → A

abstract
  read : (A : Set) → Family A → A
  read A f = f zero

abstract
  read-zero : (A : Set) (f : Family A) → read A f ≡ f zero
  read-zero A f = refl
{-# REWRITE read-zero #-}

test : (f : Nat → Nat) → read Nat f ≡ f zero
test f = refl
|})
