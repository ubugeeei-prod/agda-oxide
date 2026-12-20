let require, equal_int, failf = Test.(require, equal_int, failf)
let accepts, check, rejects = Source_cases.(accepts, check, rejects)

let register it =
  let diagnostic body =
    match check body with
    | Error diagnostic -> diagnostic
    | Ok _ -> failf "accepted:\n%s" body
  in
  it "should use a refined first projection when inferring the second's type"
    (fun () ->
      let declaration =
        {|
open import Agda.Builtin.Sigma

module _ {I : Set} {A : I → Set}
         (R : {i j : I} → A i → A j → Set)
         (g : {i : I} {x y : A i} → R {i} {i} x y → R {i} {i} x y) where
  f : {x y : Σ I A} → fst x ≡ fst y → R (snd x) (snd y) → R (snd x) (snd y)
|}
      in
      accepts (declaration ^ "  f refl p = g p\n");
      accepts
        (declaration ^ "  f {x} {y} refl p = g {x = snd x} {y = snd y} p\n");
      rejects (declaration ^ "  f q p = g p\n") "!=<";
      rejects
        (declaration ^ "  f {x} {y} refl p = g {x = snd y} {y = snd x} p\n")
        "!=<");
  it "should retain the free fields between two indexed constructor refinements"
    (fun () ->
      let source ?(index = "∀ {n} → Nat → W n") ?(suffix = "Nat") rhs =
        Printf.sprintf
          {|
{-# OPTIONS --safe --without-K #-}
module test where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import Agda.Builtin.Nat using (Nat; zero; suc)
case_of_ : {A B : Set} → A → (A → B) → B
case x of f = f x
infixr 2 _×_
_×_ : Set → Set → Set
A × B = Σ A (λ _ → B)
singleton : {A : Set} → (x : A) → Σ A (λ y → x ≡ y)
singleton x = x , refl
data W : Nat → Set where
  z : %s
  s : ∀ {n} → W (suc n)
T : Set
T = Σ Nat λ u → Σ Nat λ v → Nat × Nat × Nat × W u × W v × %s
law : T → Nat
law = λ (_ , _ , _ , _ , _ , wu , wv , rest) →
  case singleton wu of λ where
    (z _ , refl) → zero
    (s , refl) → case singleton wv of λ {
        (z _ , refl) → zero ;
        (s , refl) → %s }
|}
          index suffix rhs
      in
      let last rhs =
        source ~suffix:"(u ≡ v) × Nat"
          ("case rest of λ { (refl , value) → " ^ rhs ^ " }")
      in
      accepts ~bare:true (source ~index:"Nat → W zero" "rest");
      accepts ~bare:true (source ~index:"Nat → W (suc zero)" "rest");
      rejects ~bare:true (source ~index:"Nat → W zero" "refl") "!=<";
      accepts ~bare:true (last "value");
      rejects ~bare:true (last "refl") "!=<";
      rejects ~bare:true (last "_") "unsolved metavariable";
      accepts ~bare:true (source "rest");
      rejects ~bare:true (source "refl") "!=<";
      rejects ~bare:true (source "_") "unsolved metavariable");
  it "should ensure that diagnostics point at the offending token" (fun () ->
      let found = diagnostic "x : ℕ\nx = missing\n" in
      equal_int ~expected:8 found.line;
      equal_int ~expected:5 found.column;
      equal_int ~expected:7 found.length;
      require (found.kind = Check.Typing) "the wrong category";
      require (found.file = None) "a failure in the checked source named a file");
  it "should ensure that unsupported constructs are named" (fun () ->
      rejects "macro\n  postulate m : ℕ\n" "unsupported")
