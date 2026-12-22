let require, equal_int, failf = Test.(require, equal_int, failf)
let accepts, check, rejects = Source_cases.(accepts, check, rejects)

let register it =
  let diagnostic body =
    match check body with
    | Error diagnostic -> diagnostic
    | Ok _ -> failf "accepted:\n%s" body
  in
  it "should instantiate the local signature with the declared prefix only"
    (fun () ->
      let source options depth result local =
        Printf.sprintf
          {|{-# OPTIONS --safe --without-K %s #-}
module Demo where
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
data Tree : Set where
  leaf : Nat → Tree
  fork : Tree → Tree → Tree
grow : Nat → Nat → Tree
grow zero n = leaf n
grow (suc k) n = fork (grow k n) (grow k (suc n))
data Input (t : Tree) : Set where
  accept : Input t
test : (n : Nat) → Input (grow %d n) → (k : Nat) → %s
test n _ = λ k → aux k
  where
    aux : Nat → %s
    aux _ = refl
|}
          options depth result local
      in
      List.iter
        (fun (options, budget) ->
          List.iter
            (fun eval_mode ->
              let check max_steps depth result local =
                Check.run ~eval_mode ~max_steps ~path:"Demo.agda"
                  (Source.of_string (source options depth result local))
              in
              require
                (Result.is_ok (check budget 8 "n ≡ n" "n ≡ n"))
                "reopened the unused intermediate domain";
              Test.assert_eq ~expected:Check.Resource
                (Result.get_error (check 100 8 "n ≡ n" "n ≡ n")).kind;
              Test.assert_eq ~expected:Check.Typing
                (Result.get_error (check 5_000 2 "k ≡ k" "n ≡ n")).kind;
              Test.assert_eq ~expected:Check.Typing
                (Result.get_error (check 5_000 2 "n ≡ n" "n ≡ suc n")).kind)
            [ Term.Reference; Term.Cached; Term.Projection; Term.Native ])
        [ ("", 5_000); ("--lossy-unification", 8_000) ]);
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
  it "should infer the hidden fields after resolving both constructor tags"
    (fun () ->
      let source ?(same = false) ?(evidence = "") result =
        let variables, right = if same then ("t", "t") else ("t u", "u") in
        Printf.sprintf
          {|
{-# OPTIONS --safe --without-K --hidden-argument-puns #-}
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
open import Agda.Builtin.Bool using (Bool; true)
data T : Set where
  prod : Bool → Nat → Nat → T
data W : T → Set where
  w : ∀ {s p t} → W (prod s p t)
data R (p : Nat) : T → T → Set where
  w : ∀ {%s} → Nat → Nat → R p (prod true p t) (prod true p %s)
P : ∀ p {a b} → W a → W b → Set
P p (w {s = s} {p = q}) (w {s = s′} {p = r}) = (s ≡ true) × (s′ ≡ true) × (q ≡ p) × (r ≡ p) × Nat × Nat
U : Nat → Set
U p = Σ T λ u → Σ T λ v → Nat × Nat × Nat × Σ (W u) (λ wu → Σ (W v) (P p wu))
record Evidence : Set where
  field value : Nat
use : ⦃ e : Evidence ⦄ → Nat → Nat
use ⦃ e ⦄ n = Evidence.value e
law : %s∀ p → (t : U p) → R p (fst t) (fst (snd t))
law p = λ (_ , _ , _ , _ , _ , wu , wv , rest) →
  case singleton wu of λ {
    (w , refl) → case singleton wv of λ {
      (w , refl) → case rest of λ {
        (refl , refl , refl , refl , f , g) → %s } } }
|}
          variables right evidence result
      in
      let local = source ~evidence:"⦃ e : Evidence ⦄ → " in
      accepts ~bare:true (local "w (use f) g");
      rejects ~bare:true (local "w (use f) refl") "!=<";
      rejects ~bare:true (local "w (use _) g") "unsolved";
      rejects ~bare:true (source "w (use f) g") "No instance";
      accepts ~bare:true (source "w f g");
      rejects ~bare:true (source "w f refl") "!=<";
      rejects ~bare:true (source "w f _") "unsolved";
      rejects ~bare:true (source ~same:true "w f g") "!=<");
  it "should infer a type after matching a witness of a surviving projection"
    (fun () ->
      let source result =
        Printf.sprintf
          {|
{-# OPTIONS --safe --without-K --hidden-argument-puns #-}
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
open import Agda.Builtin.Bool using (Bool; true)
data T : Set where
  prod : Bool → Nat → Nat → T
data W : T → Set where
  w : ∀ {s p t} → W (prod s p t)
  ne : ∀ {u} → Nat → W u
U : Set
U = Σ T λ u → Σ T λ v → Nat × Nat × Nat × W u × W v × Nat
id : ∀ {A : Set} → A → A
id x = x
law : U → Nat
law = λ (_ , _ , _ , _ , _ , wu , wv , rest) →
  case singleton wu of λ {
    (ne x , refl) → case singleton wv of λ {
      (w , refl) → id rest ;
      (ne y , refl) → id y } ;
    (w , refl) → case singleton wv of λ {
      (ne y , refl) → id %s ;
      (w , refl) → rest } }
|}
          result
      in
      accepts ~bare:true (source "rest");
      accepts ~bare:true (source "y");
      rejects ~bare:true (source "true") "!=<";
      rejects ~bare:true (source "_") "unsolved");
  it "should infer two free endpoints from their refined witnesses" (fun () ->
      let source result =
        Printf.sprintf
          {|
{-# OPTIONS --safe --without-K --hidden-argument-puns #-}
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
open import Agda.Builtin.Bool using (Bool; true)
data T : Set where
  tm : Nat → T
data W : T → Set where
  ne : ∀ {u} → Nat → W u
data D : Set where
  d : T → T → D
data In : ∀ (x : T) → W x → (y : T) → W y → Set where
  ne : ∀ {x y} (a b : Nat) → In x (ne a) y (ne b)
data Out : T → T → Set where
  ne : ∀ {x y} → Nat → Nat → Out x y
U : Set
U = Σ T λ x → Σ T λ y → Nat × Nat × Σ (W x) λ a → W y × Nat
view : (p : U) → In (fst p) (fst (snd (snd (snd (snd p))))) (fst (snd p)) (fst (snd (snd (snd (snd (snd p))))))
view (_ , _ , _ , _ , ne a , ne b , _) = ne a b
law : (p : D × U) → Out (fst (snd p)) (fst (snd (snd p)))
law = λ (v , p) → case singleton v of λ where
  (d (tm _) (tm _) , refl) → case view p of λ {
    (ne a b) → ne a %s }
|}
          result
      in
      accepts ~bare:true (source "b");
      rejects ~bare:true (source "true") "!=<";
      rejects ~bare:true (source "_") "unsolved");
  it "should infer two reductions after matching both endpoints" (fun () ->
      let source result =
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
data R : Nat → Nat → Set where
  r : ∀ {i j} → R i j
data P : Nat → Set where
  p : ∀ {i} → P i
red : ∀ {x y} → R x y → P x
red _ = p
U : Nat → Nat → Set
U a b = Σ Nat λ u → Σ Nat λ v → R a u × R b v × a ≡ u × b ≡ v
law : (a b : Nat) → U a b → P a × P b
law a b = λ (_ , _ , v , w , e , e′) → case e of λ {
  refl → case e′ of λ {
    refl → red v , %s }}
|}
          result
      in
      accepts ~bare:true (source "red w");
      rejects ~bare:true (source "red v") "!=";
      rejects ~bare:true (source "red _") "unsolved");
  it "should infer a witness after a later split keeps three fields" (fun () ->
      let source result =
        Printf.sprintf
          {|{-# OPTIONS --safe --without-K #-}
module test where
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
infixr 2 _×_
_×_ : Set → Set → Set
A × B = Σ A λ _ → B
∃ : {A : Set} → (A → Set) → Set
∃ = Σ _
case_of_ : ∀ {A B : Set} → A → (A → B) → B
case x of f = f x
data N : Set where z f : N
data Rel (x y B : N) : Set where rel : Rel x y B

check : ∀ {b t u : N} →
  (∃ λ c → ∃ λ d → (N × N × c ≡ b × d ≡ u × N) × Rel t d z) → N × N × (∃ λ B → Rel t u B)
check ξ =
  case ξ of λ (_ , _ , eq , t~) →
  case eq of λ {
    (p , q , refl , refl , _) →
  p , q , %s }
|}
          result
      in
      accepts ~bare:true (source "_ , t~");
      accepts ~bare:true (source "z , t~");
      rejects ~bare:true (source "f , t~") "!=<";
      rejects ~bare:true (source "_ , _") "unsolved");
  it "should ensure that diagnostics point at the offending token" (fun () ->
      let found = diagnostic "x : ℕ\nx = missing\n" in
      equal_int ~expected:8 found.line;
      equal_int ~expected:5 found.column;
      equal_int ~expected:7 found.length;
      require (found.kind = Check.Typing) "the wrong category";
      require (found.file = None) "a failure in the checked source named a file");
  it "should ensure that unsupported constructs are named" (fun () ->
      rejects "macro\n  postulate m : ℕ\n" "unsupported")
