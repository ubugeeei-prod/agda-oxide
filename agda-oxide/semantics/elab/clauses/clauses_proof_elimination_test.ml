let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it "should split a hidden index forced by the first constructor" (fun () ->
      let source ?(left = "om (suc n)") ?(right = "lv (suc n)") ?(body = "b")
          ?(tail = "check {l = om _} ()") ?(extra = "") ?(extra_case = "") () =
        Printf.sprintf
          {|{-# OPTIONS --safe --without-K --no-infer-absurd-clauses #-}
module Demo where
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Nat using (Nat; suc)
data T : Bool → Nat → Set where
  om : ∀ {k} → Nat → T false k
  lv : ∀ {k} → Nat → T false k
  tm : ∀ {k} → Nat → T true k
%s
up : ∀ {b k} → T b k → T b k
up {b = true} (tm n) = tm (suc n)
up (om n) = %s
up (lv n) = %s
%s
data R {k} : T false k → T false k → Set where
  tm : ∀ {n m} → Bool → R (lv n) (lv m)
  lit : ∀ {l} → R l l

check : ∀ {k} {l : T false k} → R l (up l) → Bool
check (tm b) = %s
%s
|}
          extra left right extra_case body tail
      in
      let reject src = rejects ~bare:true src in
      accepts ~bare:true (source ());
      reject (source ~left:"om n" ()) "without K";
      reject (source ~right:"lv n" ()) "without K";
      reject (source ~body:"suc b" ()) "Bool !=< Nat";
      reject (source ~tail:"check {l = lv _} ()" ()) "not absurd";
      reject (source ~tail:"" ()) "cannot decide";
      reject
        (source ~extra:"  free : ∀ {k} → Nat → T false k"
           ~extra_case:"up (free n) = free (suc n)" ())
        "incomplete pattern matching");
  let family depth =
    Printf.sprintf
      {|{-# OPTIONS --safe --without-K #-}
module Demo where
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_)
data Tree : Set where
  leaf : Nat → Tree
  fork : Tree → Tree → Tree
grow : Nat → Nat → Tree
grow zero n = leaf n
grow (suc k) n = fork (grow k n) (grow k (suc n))
data Wrap (P : Nat → Set) : Set where
  box : Wrap P
F : Nat → Set
F n = Wrap (λ k → grow %d n ≡ grow %d k)
|}
      depth depth
  in
  it "should retain a completed family across top-level and nested splits"
    (fun () ->
      let source depth index =
        family depth
        ^ Printf.sprintf
            {|
choose : (n : Nat) → F n
choose n = aux zero
  where
    aux : Nat → F %s
    aux zero = box
    aux (suc k) = box
|}
            index
      in
      let direct =
        family 12
        ^ {|
split : (n : Nat) → Nat → Nat → F n
split n zero _ = box
split n (suc k) _ = box
|}
      in
      List.iter
        (fun eval_mode ->
          Test.require
            (Result.is_ok
               (Check.run ~eval_mode ~max_steps:6_500 ~path:"Demo.agda"
                  (Source.of_string direct)))
            "expanded the top-level result family";
          let check max_steps depth index =
            Check.run ~eval_mode ~max_steps ~path:"Demo.agda"
              (Source.of_string (source depth index))
          in
          Test.require
            (Result.is_ok (check 6_500 8 "n"))
            "expanded the local result family";
          Test.assert_eq ~expected:Check.Resource
            (Result.get_error (check 200 8 "n")).kind;
          Test.assert_eq ~expected:Check.Typing
            (Result.get_error (check 6_500 2 "(suc n)")).kind)
        [ Term.Reference; Term.Cached; Term.Projection; Term.Native ]);
  it "should substitute completed families in a sum parameter" (fun () ->
      let check eval_mode depth clauses =
        let source =
          family depth
          ^ {|
data Either (A B : Set) : Set where
  left : A → Either A B
  right : B → Either A B
w : F zero
w = box
|}
          ^ clauses
        in
        Check.run ~eval_mode ~max_steps:6_500 ~path:"Demo.agda"
          (Source.of_string source)
      in
      List.iter
        (fun mode ->
          let shared =
            {|split : (n : Nat) → Nat → Either (F n) Nat
split n zero = left box
split n (suc k) = right k
|}
          in
          Test.require
            (Result.is_ok (check mode 13 shared))
            "expanded the sum parameter";
          let refine rhs =
            check mode 2
              ({|split : (n : Nat) → Either (F n) Nat
split zero = left w
split (suc k) = |}
             ^ rhs ^ "\n")
          in
          Test.require
            (Result.is_ok (refine "right k"))
            "lost the refined zero argument";
          let err = Result.get_error (refine "left w") in
          Test.assert_eq ~expected:Check.Typing err.kind;
          Test.require (Test.contains err.message "!=<") err.message)
        [ Term.Reference; Term.Cached; Term.Projection; Term.Native ]);
  it "should recheck both indices of a relation after a split" (fun () ->
      let check eval_mode depth clauses =
        let source =
          family depth
          ^ {|
data Same : Set → Set → Set₁ where
  here : {A : Set} → Same A A
w : Same (F zero) (F zero)
w = here {F zero}
|}
          ^ clauses
        in
        Check.run ~eval_mode ~max_steps:6_500 ~path:"Demo.agda"
          (Source.of_string source)
      in
      let shared =
        {|split : (n : Nat) → Nat → Same (F n) (F n)
split n zero = here {F n}
split n (suc k) = here {F n}
|}
      in
      let mismatch left right =
        Printf.sprintf
          {|split : (n : Nat) → Same (F %s) (F %s)
split zero = w
split (suc k) = w
|}
          left right
      in
      List.iter
        (fun mode ->
          Test.require
            (Result.is_ok (check mode 12 shared))
            "expanded the completed family inside both indices";
          let reject left right =
            let error = Result.get_error (check mode 2 (mismatch left right)) in
            Test.assert_eq ~expected:Check.Typing error.kind;
            Test.require (Test.contains error.message "!=<") error.message
          in
          reject "n" "zero";
          reject "zero" "n")
        [ Term.Reference; Term.Cached; Term.Projection; Term.Native ]);
  it "should reuse fresh field types in an unindexed argument split" (fun () ->
      let source depth rhs =
        family depth
        ^ Printf.sprintf
            {|
data Choice (A : Set) : Set where
  left : A → Choice A
  right : A → Choice A
use : (n : Nat) → F n → Nat
use n _ = n
module _ (n : Nat) where
  split : Choice (F n) → Nat
  split (left p) = %s
  split (right q) = n
|}
            rhs
      in
      List.iter
        (fun eval_mode ->
          let check max_steps depth body =
            Check.run ~eval_mode ~max_steps ~path:"Demo.agda"
              (Source.of_string (source depth body))
          in
          Test.require
            (Result.is_ok (check 6500 11 "n"))
            "expanded the type of a fresh argument";
          Test.require
            (Result.is_ok (check 6500 2 "use n p"))
            "lost the parameter";
          Test.assert_eq ~expected:Check.Resource
            (Result.get_error (check 200 11 "n")).kind;
          List.iter
            (fun body ->
              Test.assert_eq ~expected:Check.Typing
                (Result.get_error (check 6500 2 body)).kind)
            [ "use (suc n) p"; "use n _" ])
        [ Term.Reference; Term.Cached; Term.Projection; Term.Native ]);
  it "should substitute through completed field types after a second split"
    (fun () ->
      let source depth rhs =
        family depth
        ^ Printf.sprintf
            {|
open import Agda.Builtin.Sigma using (Σ; _,_)
T : Set
T = Σ Nat (λ n → Σ Nat (λ m → F n))
use : (n : Nat) → F n → Nat
use n _ = n
split : Nat → T → Nat
split zero (n , m , p) = %s
split (suc k) (n , m , p) = m
|}
            rhs
      in
      List.iter
        (fun eval_mode ->
          let check max_steps depth body =
            Check.run ~eval_mode ~max_steps ~path:"Demo.agda"
              (Source.of_string (source depth body))
          in
          Test.require
            (Result.is_ok (check 6500 11 "n"))
            "expanded the earlier field";
          Test.require
            (Result.is_ok (check 6500 2 "use n p"))
            "lost the refined index";
          Test.assert_eq ~expected:Check.Resource
            (Result.get_error (check 200 11 "n")).kind;
          List.iter
            (fun body ->
              Test.assert_eq ~expected:Check.Typing
                (Result.get_error (check 6500 2 body)).kind)
            [ "use m p"; "use n _" ])
        [ Term.Reference; Term.Cached; Term.Projection; Term.Native ]);
  it "should preserve a retained call when restricting either path endpoint"
    (fun () ->
      let source depth left right =
        Printf.sprintf
          {|{-# OPTIONS --safe --cubical --lossy-unification #-}
module Demo where
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Cubical.Path using (_≡_)
data Tree : Set where
  leaf : Nat → Tree
  fork : Tree → Tree → Tree
grow : Nat → Nat → Tree
grow zero n = leaf n
grow (suc k) n = fork (grow k n) (grow k n)
f : Nat → Tree
f n = grow %d n
test : (n : Nat) → f %s ≡ f %s
test n i = f n
|}
          depth left right
      in
      let check mode fuel depth left right =
        Check.run ~eval_mode:mode ~max_steps:fuel ~path:"Demo.agda"
          (Source.of_string (source depth left right))
      in
      List.iter
        (fun mode ->
          let run = check mode 10_000 in
          Test.require (Result.is_ok (run 12 "n" "n")) "expected a shared call";
          Test.assert_eq ~expected:Check.Resource
            (Result.get_error (check mode 100 12 "n" "n")).kind;
          let reject left right endpoint =
            let diagnostic = Result.get_error (run 2 left right) in
            Test.assert_eq ~expected:Check.Typing diagnostic.kind;
            Test.require
              (Test.contains diagnostic.message endpoint)
              diagnostic.message
          in
          reject "(suc n)" "n" "at the endpoint i0";
          reject "n" "(suc n)" "at the endpoint i1")
        [ Term.Reference; Term.Cached; Term.Native; Term.Projection ]);
  it "should split another argument before a type that is still computed"
    (fun () ->
      (* [Levels n] is a pair only once the [Fin n] split makes [n] a
         successor. *)
      accepts
        {|
open import Agda.Builtin.Sigma
open import Agda.Builtin.Unit
data Fin : ℕ → Set where
  zero : ∀ {n} → Fin (suc n)
  suc : ∀ {n} → Fin n → Fin (suc n)
Levels : ℕ → Set
Levels zero = ⊤
Levels (suc n) = Σ ℕ (λ _ → Levels n)
pick : ∀ {n} → Levels n → Fin n → ℕ
pick (l , _) zero = l
pick (_ , ls) (suc k) = pick ls k
check : pick {2} (1 , 2 , tt) (suc zero) ≡ 2
check = refl
|};
      rejects
        {|
open import Agda.Builtin.Sigma
Levels : ℕ → Set
Levels zero = ℕ
Levels (suc n) = Σ ℕ (λ _ → Levels n)
first : ∀ {n} → Levels n → ℕ
first (l , _) = l
|}
        "it is not a defined datatype");
  it "should eliminate from Prop as the Prop elimination model" (fun () ->
      (* [PropElimination] in patterns.agda (decision 0508). Pinned Agda
         2.8.0 gives the same five answers. *)
      let declarations =
        "data Two : Prop where\n\
        \  l r : Two\n\
         data Empty : Prop where\n\
         record Unit : Set where\n\
         data Void : Set where\n\
         data Boxed : Prop where\n\
        \  box : ℕ → Boxed\n"
      in
      let prop = "{-# OPTIONS --prop #-}\n" in
      let rule =
        "cannot split on a datatype in Prop unless the target is in Prop"
      in
      (* A large elimination from two constructors. *)
      rejects ~options:prop
        (declarations ^ "f : Two → Set\nf l = Unit\nf r = Void\n")
        rule;
      (* From an empty proposition, even into Set. *)
      accepts ~options:prop (declarations ^ "g : Empty → Set\ng ()\n");
      (* Into a proposition. *)
      accepts ~options:prop (declarations ^ "h : Two → Two\nh l = r\nh r = l\n");
      (* Projecting a relevant field. *)
      rejects ~options:prop
        (declarations ^ "u : Boxed → ℕ\nu (box n) = n\n")
        rule;
      accepts ~options:prop (declarations ^ "k : Boxed → Two\nk (box n) = l\n"));
  it "should reject a later proof when a cubical split transports arguments"
    (fun () ->
      let declarations =
        "data S : Set where s : S\n\
         data P : Prop where proof : P\n\
         data At : S → Set where here : At s\n"
      in
      let indexed =
        declarations ^ "f : (x : S) → At x → P → S\nf .s here q = s\n"
      in
      List.iter
        (fun mode ->
          let options =
            "{-# OPTIONS " ^ mode ^ " --prop -WnoUnsupportedIndexedMatch #-}\n"
          in
          rejects ~options indexed
            "cannot generate a transport clause for f: a later argument has \
             type P in Prop";
          accepts ~options
            (declarations ^ "f : (x : S) → P → At x → S\nf .s q here = s\n");
          accepts ~options (declarations ^ "g : S → P → S\ng s q = s\n"))
        [ "--cubical"; "--erased-cubical"; "--cubical-compatible" ];
      accepts ~options:"{-# OPTIONS --prop --without-K #-}\n" indexed);
  it "should split a proof only for a proof, unless no case is left" (fun () ->
      let prop = "{-# OPTIONS --prop #-}\n" in
      let two = "data Two : Prop where\n  one two : Two\n" in
      let rule =
        "cannot split on a datatype in Prop unless the target is in Prop"
      in
      rejects ~options:prop
        (two ^ "which : Two → Bool\nwhich one = true\nwhich two = false\n")
        rule;
      rejects ~options:prop
        (two
       ^ "which : Two → Bool\n\
          which t with t\n\
          ... | one = true\n\
          ... | two = false\n")
        rule;
      rejects ~options:prop
        (two ^ "which : Two → Bool\nwhich = λ { one → true ; two → false }\n")
        rule;
      rejects ~options:prop
        (two
       ^ "record Box : Set where\n\
         \  constructor box\n\
         \  field unbox : Two\n\
          which : Box → Bool\n\
          which (box one) = true\n\
          which (box two) = false\n")
        rule;
      rejects ~options:prop
        {|
record Acc : Prop where
  inductive
  constructor acc
  field next : ℕ → Acc

depth : Acc → ℕ
depth (acc next) = 0
|}
        rule;
      accepts ~options:prop
        {|
data Either (P Q : Prop) : Prop where
  left  : P → Either P Q
  right : Q → Either P Q

swap : {P Q : Prop} → Either (Either P Q) Q → Either Q P
swap (left (left p))  = right p
swap (left (right q)) = left q
swap (right q)        = left q

data Empty : Prop where

data _≐_ (x : ℕ) : ℕ → Prop where
  same : x ≐ x

absurd : 0 ≐ 1 → ℕ
absurd ()

record ⊤ : Prop where
  constructor tt

unit : ⊤ → ℕ
unit tt = 0
|});
  it "should require evidence for a hidden proof" (fun () ->
      let prop = "{-# OPTIONS --prop #-}\n" in
      let empty = "data Empty : Prop where\n" in
      rejects ~options:prop
        (empty ^ "f : {p : Empty} → ℕ\nf = 0\n\ng : ℕ\ng = f\n")
        "unsolved metavariable";
      rejects ~options:prop
        (empty
       ^ "record R : Set where\n\
         \  field\n\
         \    n : ℕ\n\
         \    p : Empty\n\
          r : R\n\
          r = record { n = 0 }\n")
        "unsolved metavariable";
      accepts ~options:prop
        "record ⊤ : Prop where\n\
        \  constructor tt\n\
         f : {p : ⊤} → ℕ\n\
         f = 0\n\n\
         g : ℕ\n\
         g = f\n");
  it "should prove a missing case empty only without a proof to decide"
    (fun () ->
      let prop = "{-# OPTIONS --prop #-}\n" in
      accepts ~options:prop
        "data Zero : ℕ → Prop where\n\
        \  zero! : Zero 0\n\
         f : (n : ℕ) → Zero n → ℕ\n\
         f zero _ = 0\n";
      rejects ~options:prop
        "data Small : ℕ → Prop where\n\
        \  zero! : Small 0\n\
        \  one! : Small 1\n\
         f : (n : ℕ) → Small n → ℕ\n\
         f zero _ = 0\n"
        "incomplete pattern matching")
