let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it "should keep a rigid family alias while refining equality indices"
    (fun () ->
      let check eval_mode depth body =
        let source =
          Printf.sprintf
            {|{-# OPTIONS --safe --without-K --lossy-unification #-}
module Demo where
open import Agda.Builtin.Nat using (Nat; zero; suc)

data Tree : Set where
  leaf : Nat → Tree
  fork : Tree → Tree → Tree
  later : (Nat → Tree) → Tree
grow : Nat → Nat → Tree
grow zero x = leaf x
grow (suc n) x = later (λ y → fork (grow n x) (grow n x))
data Same {A : Set} : A → A → Set where
  refl : {x : A} → Same x x
module _ (i : Nat) (F : Tree → Set) where
  Alias : Set
  Alias = F (grow %d i)
%s
|}
            depth body
        in
        Check.run ~eval_mode ~path:"Demo.agda" ~max_steps:40_000
          (Source.of_string source)
      in
      List.iter
        (fun mode ->
          let invert =
            {|  test : (x y : Alias) → Same x y → Same y x
  test x .x refl = refl|}
          in
          Test.require
            (Result.is_ok (check mode 10 invert))
            "expanded the derived family";
          let reject body message =
            let err = Result.get_error (check mode 2 body) in
            Test.assert_eq ~expected:Check.Typing err.kind;
            Test.require (Test.contains err.message message) err.message
          in
          reject
            {|  test : (x y z : Alias) → Same x y → Same y z
  test x .x z refl = refl|}
            "!=<";
          reject
            {|  test : (x : Alias) → Same x x → Same x x
  test x refl = refl|}
            "without K")
        [ Term.Reference; Term.Cached; Term.Projection; Term.Native ]);
  it "should refresh a forced call when a later equation fixes its input"
    (fun () ->
      let check eval_mode depth body =
        let source =
          Printf.sprintf
            {|{-# OPTIONS --safe --without-K --lossy-unification #-}
module Demo where
open import Agda.Builtin.Nat using (Nat; zero; suc)

data Tree : Set where
  leaf : Nat → Tree
  fork : Tree → Tree → Tree
  later : (Nat → Tree) → Tree
grow : Nat → Nat → Tree
grow zero x = leaf x
grow (suc n) x = later (λ y → fork (grow n x) (grow n x))
data Same {A : Set} : A → A → Set where
  refl : {x : A} → Same x x
module _ (i : Nat) (G : Tree → Nat → Nat) where
  emit : Nat → Nat
  emit n = G (grow %d i) n
%s
|}
            depth body
        in
        Check.run ~eval_mode ~path:"Demo.agda" ~max_steps:40_000
          (Source.of_string source)
      in
      List.iter
        (fun mode ->
          Test.require
            (Result.is_ok
               (check mode 14
                  {|  test : (x n : Nat) → Same x (emit n) → Nat
  test _ n refl = n|}))
            "expanded the forced field";
          let solve endpoint =
            check mode 2
              (Printf.sprintf
                 {|  test : (x n : Nat) → Same x (emit n) → Same n zero → Same x (emit %s)
  test _ n refl refl = refl|}
                 endpoint)
          in
          Test.require (Result.is_ok (solve "zero")) "kept the old argument";
          let err = Result.get_error (solve "(suc zero)") in
          Test.assert_eq ~expected:Check.Typing err.kind;
          Test.require (Test.contains err.message "!=<") err.message)
        [ Term.Reference; Term.Cached; Term.Projection; Term.Native ]);
  it "should keep local injections in a fresh constructor index" (fun () ->
      let source body =
        {|{-# OPTIONS --safe --without-K --lossy-unification #-}
module Demo where
data Bit : Set where lo hi : Bit
data Box : Set where wrap : Bit → Box
data Eq : Bit → Bit → Set where same : ∀ {x} → Eq x x
pick : Bit → Bit → Bit
pick lo x = lo
pick hi x = x
use : Bit → Bit
use b = b
 where
  f : Box → Bit
  f (wrap x) = pick b x
|}
        ^ body
      in
      rejects ~bare:true
        (source "  check : Eq (f (wrap hi)) lo → Bit\n  check same = lo\n")
        "lo ≟ f b (wrap hi)";
      rejects ~bare:true
        (source
           "  check : Eq (f (wrap hi)) (f (wrap hi)) → Bit\n  check same = lo\n")
        "without K";
      accepts ~bare:true
        (source
           "  check : (v : Bit) → Eq (f (wrap hi)) v → Eq v (pick b hi)\n\
           \  check .(pick b hi) same = same\n"));
  it "should keep the bundle behind a mapped pair in an index" (fun () ->
      let source options goal proof =
        Printf.sprintf
          {|{-# OPTIONS --without-K%s #-}
module Demo where
open import Agda.Builtin.Equality using (_≡_)
open import Agda.Builtin.Nat using (Nat; zero)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Sigma using (Σ; _,_; snd)
Pair = Σ Nat (λ _ → Nat)
postulate Law : (Nat → Pair) → Set
Bundle = Σ (Nat → Pair) Law
run : Bundle → Nat → Pair
run (f , p) = f
evidence : (e : Bundle) → Law (run e)
evidence = snd
postulate cancel : (f : Nat → Pair) → Law f → {x y : Nat} → f x ≡ f y → x ≡ y
postulate valid : Law (λ x → x , zero)
embed : Bundle
embed = (λ x → x , zero) , valid
map : (Nat → Pair) → List Nat → List Pair
map f [] = []
map f (x ∷ xs) = f x ∷ map f xs
data Same : List Pair → List Pair → Set where
  cons : ∀ {x y xs ys} → x ≡ y → Same (x ∷ xs) (y ∷ ys)
test : (x y : Nat) →
  Same (map (run embed) (x ∷ [])) (map (run embed) (y ∷ [])) → %s
test x y (cons r) = cancel _ %s r
|}
          options goal proof
      in
      let mapped = source " --lossy-unification" in
      accepts ~bare:true (mapped "x ≡ y" "(evidence _)");
      rejects ~bare:true (mapped "y ≡ x" "(evidence _)") "!=<";
      rejects ~bare:true (mapped "x ≡ y" "_") "unsolved metavariable";
      rejects ~bare:true
        (source "" "x ≡ y" "(evidence _)")
        "unsolved metavariable");
  it "should refine a first projection by an earlier second under a constructor"
    (fun () ->
      let source ?(vars = "vars") ?(tail = "Nat") equation result =
        Printf.sprintf
          {|{-# OPTIONS --safe --without-K --erasure #-}
module test where
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
record C (A : Set) : Set where
  constructor mk
  field
    defs : Nat
    %s : A
open C
T = Σ Nat λ n → %s
test : (Γ : C Nat) (w : T) → %s → %s
|}
          vars tail equation result
      in
      let eq = "suc (vars Γ) ≡ suc (fst w)" in
      let use ?vars equation result =
        source ?vars equation result ^ "test Γ w refl = refl\n"
      in
      let good = "fst w ≡ vars Γ" in
      accepts ~bare:true (use eq good);
      accepts ~bare:true (use "suc (fst w) ≡ suc (vars Γ)" good);
      List.iter
        (fun bad -> rejects ~bare:true (use eq bad) "!=<")
        [ "snd w ≡ defs Γ"; "snd w ≡ vars Γ"; "fst w ≡ defs Γ" ];
      let dependent result =
        source ~tail:"n ≡ n" eq result ^ "test Γ w refl = snd w\n"
      in
      accepts ~bare:true (dependent "vars Γ ≡ vars Γ");
      rejects ~bare:true (dependent "vars Γ ≡ defs Γ") "!=<";
      rejects ~bare:true
        (source (eq ^ " → " ^ eq) good ^ "test Γ w refl refl = refl\n")
        "without K";
      rejects ~bare:true (use ~vars:".vars" eq good) "irrelevant field";
      List.iter
        (fun vars ->
          rejects ~bare:true
            (use ~vars eq "snd w ≡ defs Γ")
            "cannot decide whether")
        [ "{vars}"; "@0 vars" ]);
  it "should match a nested projected index from a rigid neutral call"
    (fun () ->
      let source arg lhs rhs result =
        {|{-# OPTIONS --safe --without-K #-}
module test where

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
case_of_ : {A B : Set} → A → (A → B) → B
case v of f = f v

data E : Nat → Set where
  ez : E zero

same : {m n : Nat} → E m → E n → m ≡ n
same ez ez = refl

T = Σ Nat λ _ → Σ Nat λ _ → Σ Nat λ n → Σ Nat λ _ → E n

module _ where
  inv : Nat → T
  inv zero = zero , zero , zero , zero , ez
  inv (suc n) = inv n
  opaque
    hidden : Nat → T
    hidden n = inv n

  use : {m n : Nat} → m ≡ n → Nat
  use _ = zero
  test : Nat → T → Nat
  test w = λ (l , m , a , b , e) →
|}
        ^ Printf.sprintf
            "    let r , s , c , d , f = %s in\n\
            \    case same %s %s of λ { refl → %s }\n"
            arg lhs rhs result
      in
      List.iter
        (fun head ->
          let check arg = source (head ^ " " ^ arg) in
          accepts ~bare:true (check "w" "e" "f" "use {a} {c} refl");
          accepts ~bare:true (check "w" "f" "e" "use {c} {a} refl");
          rejects ~bare:true (check "w" "e" "f" "use {b} {d} refl") "!=<";
          rejects ~bare:true (check "a" "e" "f" "zero") "cannot decide whether")
        [ "inv"; "hidden" ];
      rejects ~bare:true
        (source "hidden zero" "e" "f" "use {a} {zero} refl")
        "!=<");
  it "should infer identity on the five copied indices of a pair" (fun () ->
      let source arg =
        {|{-# OPTIONS --safe --without-K #-}
module test where

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
case_of_ : {A B : Set} → A → (A → B) → B
case v of f = f v

data Q : Nat → Nat → Nat → Nat → Nat → Set where
  only : Q zero zero zero zero zero

data Row : Set where
  row : Nat → Nat → Nat → Nat → Nat → Row

all : ∀ {l m n j k a b c f g} → Q l m n j k → Q a b c f g → row l m n j k ≡ row a b c f g
all only only = refl

U = Σ Nat λ l → Σ Nat λ m → Σ Nat λ n → Σ Nat λ j → Σ Nat λ k → Q l m n j k

get : U → Row
get (l , m , n , j , k , _) = row l m n j k

id : {A : Set} → A → A
id x = x

test : (P : Row → Set) → (x y : U) → P (get x) → P (get y)
test P = λ (_ , _ , _ , _ , _ , e) (_ , _ , _ , _ , _ , f) →
|}
        ^ Printf.sprintf "  case all %s of λ { refl → id }\n" arg
      in
      accepts ~bare:true (source "e f");
      accepts ~bare:true (source "f e");
      rejects ~bare:true (source "e e") "without K");
  it "should match the same nested field of two dependent pairs" (fun () ->
      let source left right result =
        {|{-# OPTIONS --safe --without-K #-}
module test where

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
case_of_ : {A B : Set} → A → (A → B) → B
case v of f = f v

data E : Nat → Set where
  ez : E zero

same : {m n : Nat} → E m → E n → m ≡ n
same ez ez = refl

T = Σ Nat λ _ → Σ Nat λ _ → Σ Nat λ n → Σ Nat λ _ → E n

use : {m n : Nat} → m ≡ n → Nat
use _ = zero

test : T → T → Nat
test = λ (l , m , a , b , e) (r , s , c , d , f) →
|}
        ^ Printf.sprintf "  case same %s %s of λ { refl → %s }\n" left right
            result
      in
      accepts ~bare:true (source "e" "f" "use {a} {c} refl");
      accepts ~bare:true (source "f" "e" "use {c} {a} refl");
      rejects ~bare:true (source "e" "e" "zero") "without K";
      List.iter
        (fun result -> rejects ~bare:true (source "e" "f" result) "!=<")
        [ "use {b} {d} refl"; "use {a} {d} refl"; "use {l} {r} refl" ]);
  it "should infer an earlier parameter after refining the first field"
    (fun () ->
      let source body =
        {|{-# OPTIONS --safe --without-K #-}
module test where
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
data Box : Set where
  box : Nat → Box
data Key : Box → Set where
  key : ∀ {n} → Key (box n)
pattern tag = box _
check : ∀ {n} → Key (box n) → ((p : Σ Box (λ _ → Nat)) → fst p ≡ box n → Nat) → Nat
check {n} k f = f (box n , zero) refl
finish : (n : Nat) → Key (box n) → Nat
finish n k = n
use : (m : Nat) → Key tag → Nat
use m k = check k λ where
  p refl → |}
        ^ body ^ "\n"
      in
      accepts ~bare:true (source "finish m k");
      rejects ~bare:true (source "zero") "unsolved metavariable";
      rejects ~bare:true (source "finish (snd p) k") "unsolved metavariable";
      rejects ~bare:true (source "finish zero (key {suc zero})") "!=<");
  it "should block a constructor parameter that can capture the pair" (fun () ->
      rejects ~bare:true
        {|{-# OPTIONS --safe --without-K #-}
module test where
open import Agda.Builtin.Nat using (Nat; zero)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; fst)
data Box : Set where
  box : Nat → Box
pattern tag = box _
use : (p : Σ Box (λ _ → Nat)) → fst p ≡ tag → fst p ≡ box zero
use p refl = refl
|}
        "cannot decide whether the constructor refl applies")
