let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it
    "should check an equivalence over a shared carrier without expanding its \
     tree" (fun () ->
      let source =
        Source.of_string
          {|{-# OPTIONS --cubical --safe #-}
module shared_carrier where

open import Agda.Builtin.Cubical.Equiv
open import Agda.Builtin.Nat
open import Agda.Builtin.Bool

data Pair (A B : Set) : Set where
  both : A → B → Pair A B

tower : Nat → Set → Set
tower zero A = A
tower (suc n) A = tower n (Pair A A)

data Tag (A : Set) : Set where
  tag : Tag A

run : ((A : Set) → Tag A ≃ Tag Bool) → Tag Bool
run f = equivFun (f (tower 24 Bool)) tag
|}
      in
      let check max_steps = Check.run ~max_steps source in
      ignore (Result.get_ok (check 100_000));
      Test.assert_eq ~expected:Check.Resource
        (Result.get_error (check 100)).kind);
  it "should use both declared carriers of a checked equivalence" (fun () ->
      let options = "{-# OPTIONS --cubical --safe #-}\n" in
      let family =
        {|
open import Agda.Builtin.Cubical.Equiv
left : ℕ → Set
left m = m ≡ m
right : ℕ → Set
right n = suc n ≡ suc n
module _ (f : (m n : ℕ) → left m ≃ right n) where
  use : (m n : ℕ) → left m → right n
  use m n a = equivFun (f m n) a
|}
      in
      accepts ~options family;
      let global =
        {|
open import Agda.Builtin.Cubical.Equiv
pass : {n : ℕ} → (A : Set) → A ≃ (n ≡ n) → A ≃ (n ≡ n)
pass A e = e
run : (i : ℕ) (e : Bool ≃ (i ≡ i)) → i ≡ i
run i e = equivFun (pass Bool e) |}
      in
      accepts ~options (global ^ "true\n");
      rejects ~options (global ^ "zero\n") "!=<";
      rejects ~options (global ^ "_\n") "unsolved metavariable");
  it "should keep local equivalence captures in their original scope" (fun () ->
      let options = "{-# OPTIONS --cubical --safe #-}\n" in
      let local input =
        {|
open import Agda.Builtin.Cubical.Equiv
use : (P : ℕ → Set) (n : ℕ) → ((k : ℕ) → P k ≃ P n)
    → (m : ℕ) → P m → P n
use P n f m x = equivFun (f |}
        ^ input ^ ") x\n"
      in
      accepts ~options (local "m");
      rejects ~options (local "n") "!=<";
      accepts ~options
        {|
open import Agda.Builtin.Cubical.Equiv
use : (e : ℕ ≃ ℕ) (x : ℕ) → ℕ
use e x = equivFun {A = ℕ} {B = ℕ} e x
|})
