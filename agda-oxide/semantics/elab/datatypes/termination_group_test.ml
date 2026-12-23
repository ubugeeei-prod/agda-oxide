let describe = Test.describe
let accepts, rejects = Source_cases.(accepts, rejects)

let run () =
  describe "termination components" @@ fun it ->
  it "should check recursive calls under both function fields" (fun () ->
      let source first last =
        Printf.sprintf
          {|{-# OPTIONS --safe --without-K #-}
module Demo where
open import Agda.Builtin.Nat using (Nat; zero; suc)
data Product (A B : Set) : Set where
  pair : A → B → Product A B
first : ∀ {A B} → Product A B → A
first (pair x y) = x
second : ∀ {A B} → Product A B → B
second (pair x y) = y
Map : Set
Map = Nat → Nat
triple : Nat → Product Map (Product Map Map)
triple n = pair (λ x → x) (pair (λ y → suc y) (λ z → n))
walk : Nat → Product Map Map
walk zero = second (triple zero)
walk (suc n) = pair (λ x → first (walk %s) x) (λ y → second (walk %s) y)
|}
          first last
      in
      accepts ~bare:true (source "n" "n");
      let reject a b =
        rejects ~bare:true (source a b) "termination checking failed for walk"
      in
      reject "(suc n)" "n";
      reject "n" "(suc n)");
  Termination_eliminations_test.register it;
  Termination_instances_test.register it;
  Termination_mentions_test.register it;
  let grove_with options =
    options
    ^ {|
module Grove where
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Nat using (Nat; suc; zero)
data Tree : Set where
  leaf : Tree
  node : Tree → Tree → Tree
grow : Nat → Tree → Tree
grow zero x = x
grow (suc n) x = node (grow n x) (grow n x)
data Box : Tree → Set where
  box : (t : Tree) → Box t
unbox : {t : Tree} → Box t → Tree
unbox {t} _ = t
|}
  in
  let grove =
    grove_with "{-# OPTIONS --safe --cubical --lossy-unification #-}"
  in
  it "should avoid expanding a solved tree again to find a self-call" (fun () ->
      let source =
        Source.of_string
          (grove ^ "example : Tree → Tree\nexample x = unbox (box (grow 8 x))\n")
      in
      let check eval_mode =
        match
          Check.run ~eval_mode ~max_steps:8000 ~path:"Grove.agda" source
        with
        | Ok checked -> Test.assert_eq ~expected:8 (Check.declarations checked)
        | Error diagnostic -> Test.failf "%s" diagnostic.message
      in
      List.iter check
        [ Term.Reference; Term.Cached; Term.Projection; Term.Native ]);
  let rec tree n =
    if n = 0 then "x" else "((λ (z : Tree) → node z z) " ^ tree (n - 1) ^ ")"
  in
  it "should find calls behind two inferred arguments of a local consumer"
    (fun () ->
      let source depth last =
        Printf.sprintf
          {|{-# OPTIONS --safe --without-K #-}
module Grove where
data Tree : Set where
  leaf : Tree
  node : Tree → Tree → Tree
data Box : Tree → Set where
  box : (t : Tree) → Box t
Consumer : Set
Consumer = {a b : Tree} → Box a → Box b → Tree
example : Tree → Consumer → Tree
example x k = k (box %s) (box %s)
|}
          (tree depth) last
      in
      let check eval_mode =
        match
          Check.run ~eval_mode ~max_steps:5700 ~path:"Grove.agda"
            (Source.of_string (source 17 "x"))
        with
        | Ok checked -> Test.assert_eq ~expected:7 (Check.declarations checked)
        | Error diagnostic -> Test.failf "%s" diagnostic.message
      in
      List.iter check
        [ Term.Reference; Term.Cached; Term.Native; Term.Projection ];
      rejects ~bare:true (source 3 "(example x k)")
        "termination checking failed for example");
  it "should retain a recursive solution after an ordinary instance scan"
    (fun () ->
      let source argument =
        Printf.sprintf
          {|{-# OPTIONS --safe --without-K #-}
module Demo where
open import Agda.Builtin.Nat using (Nat; zero; suc)
data Tree : Set where
  leaf : Tree
  node : Tree → Tree → Tree
record Step : Set where
  field next : Tree → Tree
open Step ⦃ ... ⦄ using (next)
instance
  identity : Step
  identity .Step.next t = t
data Box : Tree → Set where
  box : (t : Tree) → Box t
unbox : {t : Tree} → Box t → Tree
unbox {t} _ = t
f : Nat → Tree → Tree
f zero x = leaf
f (suc n) x = unbox (box (node (next %s) (f %s x)))
|}
          (tree 16) argument
      in
      accepts ~bare:true (source "n");
      rejects ~bare:true (source "(suc n)") "termination checking failed for f");
  it "should inspect shared solutions without lossy unification" (fun () ->
      let prefix = grove_with "{-# OPTIONS --safe --cubical #-}" in
      let prefix = prefix ^ "example : Tree → Tree\nexample x = unbox (box " in
      let shared = tree 17 in
      let source = Source.of_string (prefix ^ shared ^ ")\n") in
      let check eval_mode =
        match
          Check.run ~eval_mode ~max_steps:4000 ~path:"Grove.agda" source
        with
        | Ok checked -> Test.assert_eq ~expected:8 (Check.declarations checked)
        | Error diagnostic -> Test.failf "%s" diagnostic.message
      in
      List.iter check
        [ Term.Reference; Term.Cached; Term.Projection; Term.Native ];
      rejects ~bare:true
        (prefix ^ "(node " ^ shared ^ " (example x)))\n")
        "termination checking failed for example");
  it "should keep completed solutions when a later helper needs inspection"
    (fun () ->
      let prefix = grove_with "{-# OPTIONS --safe --cubical #-}" in
      let example body =
        prefix ^ "example : Tree → Tree\nexample x = node (unbox (box " ^ body
        ^ ")) (helper x)\n  where\n    helper : Tree → Tree\n    helper t = t\n"
      in
      let source = Source.of_string (example (tree 17)) in
      let check eval_mode =
        match
          Check.run ~eval_mode ~max_steps:3000 ~path:"Grove.agda" source
        with
        | Ok checked -> Test.assert_eq ~expected:9 (Check.declarations checked)
        | Error diagnostic -> Test.failf "%s" diagnostic.message
      in
      List.iter check
        [ Term.Reference; Term.Cached; Term.Projection; Term.Native ];
      rejects ~bare:true
        (example "(node x (example x))")
        "termination checking failed for example");
  it "should bound a large solved argument without losing a later call"
    (fun () ->
      let source =
        Source.of_string
          (grove ^ "example : Tree → Tree\nexample x = unbox (box " ^ tree 16
         ^ ")\n")
      in
      let check eval_mode =
        match
          Check.run ~eval_mode ~max_steps:3000 ~path:"Grove.agda" source
        with
        | Ok checked -> Test.assert_eq ~expected:8 (Check.declarations checked)
        | Error diagnostic -> Test.failf "%s" diagnostic.message
      in
      List.iter check
        [ Term.Reference; Term.Cached; Term.Projection; Term.Native ];
      rejects ~bare:true
        (grove ^ "f : Tree → Tree\nf x = unbox (box (node " ^ tree 16
       ^ " (f x)))\n")
        "termination checking failed for f");
  it "should keep recursive calls inside Cubical constructor arguments"
    (fun () ->
      let program call =
        grove ^ "g : Nat → Tree\ng zero = leaf\ng (suc n) = unbox (box (" ^ call
        ^ "))\n"
      in
      accepts ~bare:true (program "g n");
      rejects ~bare:true (program "g (suc n)")
        "termination checking failed for g");
  it "should count only fields in the recursive positivity component" (fun () ->
      let options = "{-# OPTIONS --safe --cubical --guardedness #-}\n" in
      let program head value =
        {|
open import Agda.Primitive
open import Agda.Builtin.Bool
record R (b : Bool) : Set
record D (b : Bool) : Set
F : Bool → Set
F true = R true
F false = Bool
record R b where
  coinductive
  field
    head : Bool
    out : D b
record D b where
  coinductive
  field get : F b
open D
open R
f : R true
g : D true
head f = |}
        ^ head ^ "\nout f = g\nget g = " ^ value ^ "\n"
      in
      accepts ~bare:true ~options (program "true" "f");
      rejects ~bare:true ~options (program "head f" "f")
        "termination checking failed for f-head";
      rejects ~bare:true ~options
        (program "true" "get (out f)")
        "termination checking failed");
  Termination_components_test.register it;
  it "should count a decrease up to the termination depth" (fun () ->
      (* [f → g] decreases by two and [g → f] increases by one. Agda accepts
         this at depth 2 and rejects it at the default depth 1. *)
      let body =
        {|f : ℕ → ℕ
g : ℕ → ℕ
f zero = zero
f (suc zero) = suc zero
f (suc (suc x)) = g x
g y = f (suc y)
|}
      in
      accepts ~options:"{-# OPTIONS --termination-depth=2 #-}\n" body;
      rejects body "termination checking failed")
