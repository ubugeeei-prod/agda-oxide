let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it "should settle local pattern lambdas in their opaque body" (fun () ->
      let source ?(nested = false) value block =
        let field, pattern =
          if nested then ("(Pair A)", "(x , _)") else ("A", "x")
        in
        Printf.sprintf
          {|{-# OPTIONS --safe #-}
module Demo where
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Equality using (_≡_; refl)

record Pair (A : Set) : Set where
  constructor _,_
  field left right : A

use : {A : Set} → (Pair %s → Nat) → Nat
use _ = 1

sample : Nat
sample = helper
  where
  opaque
    secret : Nat
    secret = %d

    need : Nat → secret ≡ 0 → Nat
    need x _ = x

%s    helper : Nat
    helper = use (λ { (%s , _) → need x refl })
|}
          field value block pattern
      in
      accepts ~bare:true (source 0 "");
      accepts ~bare:true (source ~nested:true 0 "");
      rejects ~bare:true (source ~nested:true 1 "") "!=<";
      rejects ~bare:true (source ~nested:true 0 "  opaque\n") "!=<";
      accepts ~bare:true (source 0 "  opaque\n    unfolding secret\n");
      rejects ~bare:true (source 1 "") "!=<";
      rejects ~bare:true (source 0 "  opaque\n") "!=<";
      rejects ~bare:true
        (source 0 "" ^ "  leak : secret ≡ 0\n  leak = refl\n")
        "!=<");
  it "should let the enclosing use determine a nested local split" (fun () ->
      let source pattern result =
        Printf.sprintf
          {|record Pair : Set where
  constructor pair
  field first second : Bool
pick : Pair → Bool
pick = outer where
  outer : _ → Bool
  outer = inner where
    inner : _ → Bool
    inner (pair %s y) = %s
|}
          pattern result
      in
      let proof = "test : pick (pair true false) ≡ true\ntest = refl\n" in
      accepts (source "x" "x" ^ proof);
      rejects (source "x" "y" ^ proof) "false ≡ true";
      rejects (source "true" "true") "incomplete pattern matching";
      rejects (source "x" "?") "unsolved goal";
      rejects (source "x" "pick (pair x y)") "termination checking failed");
  it "should keep the endpoints of an inferred equality in a let" (fun () ->
      let source depth arg =
        Source.of_string
          (Printf.sprintf
             {|{-# OPTIONS --safe --without-K --lossy-unification #-}
module Demo where
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
data Tree : Set where
  leaf : Nat → Tree
  fork : Tree → Tree → Tree
  later : (Nat → Tree) → Tree
grow : Nat → Nat → Tree
grow zero x = leaf x
grow (suc k) x = later (λ y → fork (grow k x) (grow k y))
build : Nat → Nat → Tree
build n = λ z → fork (leaf n) (grow %d z)
make : (n : Nat) → build n ≡ build n
make n = refl
test : (n : Nat) → build n ≡ build n
test n = let step = make %s in step
|}
             depth arg)
      in
      List.iter
        (fun eval_mode ->
          let check max_steps depth arg =
            Check.run ~eval_mode ~max_steps ~path:"Demo.agda" (source depth arg)
          in
          Test.require
            (Result.is_ok (check 5_000 7 "n"))
            "expanded the endpoints of a local equality";
          List.iter
            (fun arg ->
              Test.assert_eq ~expected:Check.Typing
                (Result.get_error (check 5_000 3 arg)).kind)
            [ "zero"; "(suc n)" ];
          Test.assert_eq ~expected:Check.Resource
            (Result.get_error (check 100 7 "n")).kind)
        [ Term.Reference; Term.Cached; Term.Projection; Term.Native ]);
  it "should infer a pair's second component before specializing a catch-all"
    (fun () ->
      let options = "{-# OPTIONS --safe --without-K #-}\n" in
      let detect input fallback =
        {|
open import Agda.Builtin.Maybe using (Maybe; just)
open import Agda.Builtin.Sigma using (_,_)
case_of_ : {A B : Set} → A → (A → B) → B
case x of f = f x
extract : ℕ → Maybe ℕ
extract zero = just 0
extract (suc n) = just n
detect : ℕ → ℕ → ℕ
detect (suc _) o = 2
detect z o = case (extract |}
        ^ input ^ " , extract o) of λ where\n  (just 0 , just 1) → 1\n"
        ^ fallback
      in
      accepts ~options
        (detect "z" "  _ → 0\n" ^ "law : detect 0 2 ≡ 1\nlaw = refl\n");
      let reject = rejects ~options in
      reject (detect "zero" "  _ → 0\n") "cannot match on a value of type";
      reject (detect "z" "") "incomplete pattern matching";
      reject (detect "z" "  _ → _\n") "unsolved metavariable";
      reject (detect "z" "  _ → detect z o\n") "termination checking failed");
  it "should reject a catch-all whose proof depends on a previous split"
    (fun () ->
      rejects
        {|
case_of_ : {A B : Set} → A → (A → B) → B
case x of f = f x
Target : ℕ → Set
Target zero = zero ≡ zero
Target (suc n) = ℕ
bad : ∀ n → Target n
bad (suc n) = n
bad z = case z of λ where
  _ → refl
|}
        "!=< Target z");
  it "should keep the distinct branches sharing a pattern lambda's token"
    (fun () ->
      let branch result =
        {|
case_of_ : {A B : Set} → A → (A → B) → B
case x of f = f x
test : ℕ → ℕ
test = λ where
  zero → |}
        ^ result ^ "\n  n → case n of λ where\n    _ → zero\n"
      in
      accepts (branch "1" ^ "good : test zero ≡ 1\ngood = refl\n");
      rejects (branch "1" ^ "wrong : test zero ≡ 0\nwrong = refl\n") "!=<";
      rejects (branch "true") "Bool !=< Nat");
  it
    "should wait for a local path's second binder before checking its endpoints"
    (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let source ?(right = "f j") ?(use = "test") domain body =
        let result = "f ≡ (λ j → " ^ right ^ ")" in
        {|open import Agda.Builtin.Cubical.Path
open import Agda.Primitive.Cubical
open import Agda.Builtin.Nat
outer : (f : |}
        ^ domain ^ ") → " ^ result
        ^ {|
outer f = use
  module _ where
  test : (λ i → f i) ≡ (λ j → |}
        ^ right ^ ")\n  test i j = " ^ body ^ "\n  use : " ^ result
        ^ "\n  use = " ^ use ^ "\n"
      in
      accepts ~bare:true ~options (source "I → Nat" "f j");
      accepts ~bare:true ~options (source "zero ≡ zero" "f j");
      let reject = rejects ~bare:true ~options in
      reject (source ~use:"λ i → f" "I → Nat" "f j") "too many arguments";
      reject (source "I → Nat" "zero") "at the endpoint i0";
      reject (source ~right:"zero" "I → Nat" "f j") "at the endpoint i1";
      reject (source "zero ≡ zero" "_") "unsolved metavariable");
  it "should learn a projected path family before checking a nested helper"
    (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let source field body =
        {|
open import Agda.Builtin.Cubical.Path
open import Agda.Primitive.Cubical
open import Agda.Builtin.Sigma
open import Agda.Builtin.Nat
record Cat : Set₁ where
  field Hom : Set
open Cat
record Map (C : Cat) : Set where
  field fun : Hom C
open Map
c : Cat
c .Hom = Nat → Nat
f : Map c
f .fun n = n
Pair : Nat → Set
Pair n = Σ (|}
        ^ field
        ^ {|) (λ _ → Nat)
pick : Σ Nat Pair → zero ≡ zero
pick = aux where
  aux : Σ Nat _ → zero ≡ zero
  aux (n , pair) = result where
    p = fst pair
    result : zero ≡ zero
    result = |}
        ^ body ^ "\n"
      in
      let apply = "λ i → fun (p i) zero" in
      accepts ~bare:true ~options (source "f ≡ f" apply);
      rejects ~bare:true ~options (source "Nat → Map c" apply) "I !=< Nat";
      rejects ~bare:true ~options
        (source "f ≡ f" "λ i → fun (p i) (suc zero)")
        "1 != 0";
      rejects ~bare:true ~options (source "f ≡ f" "_") "unsolved metavariable");
  it "should stop at the open family before reading a local pair's index"
    (fun () ->
      let source branch =
        Source.of_string
          (Printf.sprintf
             {|{-# OPTIONS --safe --without-K --lossy-unification #-}
module Demo where
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
data Tree : Set where
  leaf : Nat → Tree
  fork : Tree → Tree → Tree
  later : (Nat → Tree) → Tree
grow : Nat → Nat → Tree
grow zero n = leaf n
grow (suc k) n = later (λ y → fork (grow k n) (grow k y))
data Input (t : Tree) : Set where
  accept : Input t
open import Agda.Builtin.Sigma using (Σ; _,_)
open import Agda.Builtin.Bool using (Bool; false; true)
pick : (n : Nat) → Σ (Input (grow 8 n)) (λ _ → Bool) → Nat
pick n = aux where
  aux : Σ (Input (grow 8 n)) _ → Nat
  aux (_ , true) = %s
  aux (_ , false) = zero
proof : pick 2 (accept , true) ≡ 2
proof = refl
|}
             branch)
      in
      List.iter
        (fun eval_mode ->
          let check max_steps branch =
            Check.run ~eval_mode ~max_steps ~path:"Demo.agda" (source branch)
          in
          Test.require
            (Result.is_ok (check 1_000 "n"))
            "expanded the tree before finding the open family";
          Test.assert_eq ~expected:Check.Typing
            (Result.get_error (check 1_000 "zero")).kind;
          Test.assert_eq ~expected:Check.Resource
            (Result.get_error (check 100 "n")).kind)
        [ Term.Reference; Term.Cached; Term.Projection; Term.Native ]);
  it "should learn a local record family before a nested constructor split"
    (fun () ->
      let options = "{-# OPTIONS --safe --without-K #-}\n" in
      let source family use clauses =
        {|open import Agda.Builtin.Sigma
T = Σ ℕ (λ n → |} ^ family
        ^ ")\npick : T → ℕ\npick " ^ use ^ {| where
  aux : Σ ℕ _ → ℕ
|}
        ^ clauses
      in
      let first = "  aux (n , true) = n\n" in
      let both = first ^ "  aux (_ , false) = 0\n" in
      let ordinary = source "Bool" "= aux" in
      accepts ~options
        (ordinary both ^ "proof : pick (2 , true) ≡ 2\nproof = refl\n");
      accepts ~options
        (source "n ≡ 0" "= aux" "  aux (n , refl) = n\n"
        ^ "proof : pick (0 , refl) ≡ 0\nproof = refl\n");
      rejects ~options (ordinary first) "incomplete pattern matching";
      rejects ~options
        (ordinary (first ^ "  aux (_ , false) = true\n"))
        "Bool !=< Nat";
      rejects ~options
        (ordinary (first ^ "  aux (_ , false) = _\n"))
        "unsolved metavariable";
      rejects ~options (source "Bool" "_ = 0" both) "cannot match on a value";
      rejects ~options
        (source "n ≡ n" "= aux" "  aux (n , refl) = n\n")
        "cannot eliminate the reflexive equation");
  it "should auto-inline only linear bodies that drop a parameter" (fun () ->
      let options = "{-# OPTIONS --safe --auto-inline #-}\n" in
      let down =
        "down : ℕ → ℕ\ndown zero = zero\ndown (suc n) = compose suc down n\n"
      in
      let compose = "compose : {A : Set} → (A → A) → (A → A) → A → A\n" in
      let body = "compose f g = λ x → f (g x)\n" in
      let ordinary = compose ^ body in
      let fails source =
        rejects ~options (source ^ down) "termination checking failed for down"
      in
      accepts ~options (ordinary ^ down);
      rejects ~options:"{-# OPTIONS --auto-inline --no-auto-inline #-}\n"
        (ordinary ^ down) "termination checking failed for down";
      fails (ordinary ^ "{-# NOINLINE compose #-}\n");
      fails (compose ^ "compose f g = λ x → f (f (g x))\n");
      let monomorphic = "compose : (ℕ → ℕ) → (ℕ → ℕ) → ℕ → ℕ\n" ^ body in
      fails monomorphic;
      accepts ~options
        ("module Helpers (spare : ℕ) where\n"
        ^ String.concat "\n"
            (List.map
               (fun line -> "  " ^ line)
               (String.split_on_char '\n' (monomorphic ^ down)))));
  it "should follow auto-inlined field selectors through earlier copatterns"
    (fun () ->
      let options = "{-# OPTIONS --safe --without-K --auto-inline #-}\n" in
      let source ?(pragma = "") ?(first = "zero") selector =
        {|module Selectors where
open import Agda.Builtin.Nat using (Nat; zero)
open import Agda.Builtin.Sigma using (Σ; fst; snd)
W : Set → Set
W A = Σ A (λ _ → Nat)
F : Set → Set
F A = W (W A)
get : {A : Set} → W A → A
get x = fst x
step : {A : Set} → F A → W A
step x = fst x
both : {A : Set} → F A → A
both x = get (step x)
|}
        ^ pragma ^ selector ^ "\ntest : F Nat\nfst (fst test) = " ^ first
        ^ "\nsnd (fst test) = zero\nsnd test = use test\n"
      in
      let poly = "use : {A : Set} → F A → A\n" in
      let applied = poly ^ "use x = both x" in
      let fail ?(options = options) text =
        rejects ~bare:true ~options text "termination checking failed for test"
      in
      accepts ~bare:true ~options (source applied);
      accepts ~bare:true ~options (source (poly ^ "use = both"));
      fail ~options:"{-# OPTIONS --safe --without-K --no-auto-inline #-}\n"
        (source applied);
      fail (source ~pragma:"{-# NOINLINE both #-}\n" applied);
      fail (source "use : F Nat → Nat\nuse x = both x");
      fail (source ~first:"use test" applied));
  it "should still inspect discarded arguments and recursive bodies" (fun () ->
      let options = "{-# OPTIONS --auto-inline #-}\n" in
      rejects ~options
        "keep : ℕ → ℕ → ℕ\n\
         keep x y = x\n\
         loop : ℕ → ℕ\n\
         loop n = keep zero (loop n)\n"
        "termination checking failed for loop";
      rejects ~options "loop : ℕ → ℕ\nloop n = loop zero\n"
        "termination checking failed for loop");
  it "should skip the termination check under --no-termination-check" (fun () ->
      (* Pinned Agda 2.8.0 accepts this module without a warning. Its
         [termMutual] does nothing, so [stuck zero] still unfolds. *)
      let source =
        "stuck : ℕ → ℕ\n\
         stuck zero = zero\n\
         stuck (suc n) = stuck (suc n)\n\
         law : stuck zero ≡ zero\n\
         law = refl\n"
      in
      accepts ~options:"{-# OPTIONS --no-termination-check #-}\n" source;
      rejects source "termination checking failed for stuck";
      rejects ~options:"{-# OPTIONS --safe --no-termination-check #-}\n" source
        "--safe mode does not allow OPTIONS pragma --no-termination-check";
      (* A later option turns the check back on. *)
      rejects
        ~options:
          "{-# OPTIONS --no-termination-check #-}\n\
           {-# OPTIONS --termination-check #-}\n"
        source "termination checking failed for stuck");
  it "should defer an unused recursive field when termination is disabled"
    (fun () ->
      let options = "{-# OPTIONS --no-termination-check #-}\n" in
      let source result =
        {|
data Pair : Set where
  pair : ℕ → ℕ → Pair
first : Pair → ℕ
first (pair x y) = x
repeat : ℕ → ℕ
repeat n = first (pair n (repeat (suc n)))
law : repeat zero ≡ |}
        ^ result ^ "\nlaw = refl\n"
      in
      accepts ~options (source "zero");
      rejects ~options (source "suc zero") "!=<";
      rejects (source "zero") "termination checking failed for repeat");
  it "should observe the outer constructor of a recursive instance" (fun () ->
      let source pragma result =
        Printf.sprintf
          {|
data Fuel : Set where
  stop : Fuel
  more : {{Fuel}} → Fuel
instance
  %s
  fuel : Fuel
  fuel = more {{fuel}}
take : Fuel → ℕ
take stop = zero
take (more {{_}}) = suc zero
law : take fuel ≡ %s
law = refl
|}
          pragma result
      in
      let pragma = "{-# TERMINATING #-}" in
      accepts (source pragma "suc zero");
      let proof endpoint =
        source pragma "suc zero" ^ "\nGoal : Set\nproof : Goal\nGoal = fuel ≡ "
        ^ endpoint ^ "\nproof = refl\n"
      in
      accepts (proof "_");
      rejects (proof "stop") "!=<";
      rejects
        (proof "_" ^ "loop : ℕ → ℕ\nloop n = loop n\n")
        "termination checking failed";
      rejects (source pragma "zero") "!=<";
      rejects (source "" "suc zero") "termination checking failed");
  it "should exhaust resources when a recursive call is demanded" (fun () ->
      let options = "{-# OPTIONS --no-termination-check #-}\n" in
      let source =
        "loop : ℕ → ℕ\n\
         loop n = loop (suc n)\n\
         bad : loop zero ≡ zero\n\
         bad = refl\n"
      in
      match Source_cases.check ~options source with
      | Error { Check.kind = Check.Resource; _ } -> ()
      | _ -> Test.failf "expected a resource diagnostic")
