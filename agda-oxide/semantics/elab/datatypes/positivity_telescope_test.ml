let describe = Test.describe
let accepts, rejects = Source_cases.(accepts, rejects)

let () =
  describe "positivity telescopes" @@ fun it ->
  it "should track polarity through a closed builder without expanding its tree"
    (fun () ->
      let source carrier =
        Source.of_string
          ({|{-# OPTIONS --safe --cubical --lossy-unification #-}
module Probe where
open import Agda.Builtin.Unit using (⊤)

open import Agda.Builtin.Nat using (Nat; zero; suc)

data Tree : Set where
  leaf : Tree
  fork : Tree → Tree → Tree

grow : Nat → Tree → Tree
grow zero t = t
grow (suc n) t = grow n (fork t t)

data Tagged (A : Set) (t : Tree) : Set where
  tag : A → Tagged A t

record Pack : Set₁ where
  constructor pack
  field
    X : Set
    tree : Tree

make : Set → Pack
make A = pack |}
         ^ carrier
         ^ {| (grow 12 leaf)

read : Pack → Set
read p = Tagged (Pack.X p) (Pack.tree p)

record R (A : Set) : Set where
  field
    a : ⊤
    b : read (make A)

data D : Set where
  wrap : R D → D
|}
          )
      in
      let check eval_mode =
        let run carrier max_steps =
          Check.run ~eval_mode ~max_steps ~path:"Probe.agda" (source carrier)
        in
        (match run "A" 800 with
        | Ok result -> Test.assert_eq ~expected:18 (Check.declarations result)
        | Error diagnostic -> Test.failf "%s" diagnostic.message);
        let negative = Result.get_error (run "(A → ⊤)" 800) in
        Test.assert_eq ~expected:Check.Typing negative.kind;
        Test.require
          (String.starts_with ~prefix:"D is not strictly positive"
             negative.message)
          "a negative parameter escaped through the builder";
        Test.assert_eq ~expected:Check.Resource
          (Result.get_error (run "A" 300)).kind
      in
      List.iter check
        [ Term.Reference; Term.Cached; Term.Projection; Term.Native ]);
  it "should open both remaining binders of a record predicate" (fun () ->
      let source clauses fields =
        Printf.sprintf
          {|{-# OPTIONS --safe --without-K #-}
module Demo where
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_)
record R : Set₁ where
  field A B : Set
open R using (A; B)
data Pack (P : Bool → Bool → Set) : Set where
  pack : P true false → Pack P
Cond : R → Bool → Bool → Set
%s
data D : Set where
  node : Pack (Cond (record { %s })) → D
|}
          clauses fields
      in
      let body = "Cond r x y = x ≡ y → B r → A r" in
      let positive = "A = D ; B = Bool" in
      accepts ~bare:true (source body positive);
      rejects ~bare:true
        (source body "A = Bool ; B = D")
        "to the left of an arrow in the first argument of Pack";
      rejects ~bare:true
        (source "Cond r x true = B r → A r\nCond r x false = A r → B r" positive)
        "in the first argument of Cond in the first argument of Pack")
