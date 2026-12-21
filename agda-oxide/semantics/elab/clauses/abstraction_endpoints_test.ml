let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it "should expose a projection under a partially applied path argument"
    (fun () ->
      let source definition =
        {|{-# OPTIONS --safe --cubical --postfix-projections #-}
module Endpoint where
open import Agda.Builtin.Cubical.Path using (_≡_)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Nat using (Nat)

record Box : Set where
  field value : Bool
open Box

read : Box → Nat → Bool
read d n with d .value
... | true = true
... | false = false

data Wrapper : Set where
  use : (Nat → Bool) → Wrapper

|}
        ^ definition
      in
      let path left right =
        source
          ({|
test : (d e : Box) → use (|} ^ left ^ ") ≡ use (" ^ right
         ^ {|)
test d e i with d .value
... | true = use (λ _ → true)
... | false = use (λ _ → false)
|}
          )
      in
      accepts ~bare:true (path "read d" "read d");
      rejects ~bare:true (path "read e" "read d") "at the endpoint i0";
      rejects ~bare:true (path "read d" "read e") "at the endpoint i1";
      rejects ~bare:true (path "read d" "λ _ → true") "at the endpoint i1";
      accepts ~bare:true
        (source
           {|
test : (d : Box) → Wrapper
test d with d .value
... | true = use (read d)
... | false = use (λ _ → false)
|}));
  it "should replay both faces through a recursive observation" (fun () ->
      let source receiver =
        {|{-# OPTIONS --cubical --guardedness --postfix-projections #-}
module Observation where
open import Agda.Builtin.Cubical.Path using (_≡_)
open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Nat using (Nat; zero; suc)

data Either (A B : Set) : Set where
  now : A → Either A B
  later : B → Either A B

record Delay : Set where
  coinductive
  field view : Either Bool Delay
open Delay

decode : Delay → Nat → Either Bool Bool
decode d n with d .view
decode d zero | now b = now b
decode d (suc n) | now b = later false
decode d zero | later _ = later false
decode d (suc n) | later d' = decode d' n

encode : (Nat → Either Bool Bool) → Delay
encode f .view with f zero
... | now b = now b
... | later _ = later (encode λ n → f (suc n))

retr : (d : Delay) → encode (decode d) ≡ d
retr d i .view with d .view
... | now b = now b
... | later d' = later (retr |}
        ^ receiver ^ " i)\n"
      in
      accepts ~bare:true (source "d'");
      rejects ~bare:true (source "d") "at the endpoint i0");
  it "should check both path faces while binding a with-equation" (fun () ->
      let source clause =
        {|{-# OPTIONS --safe --cubical #-}
module Equation where
open import Agda.Builtin.Cubical.Path using (_≡_)
open import Agda.Builtin.Bool using (Bool; true; false)
import Agda.Builtin.Equality as Eq

use : (x y : Bool) → x Eq.≡ y → Bool → Bool
use x y q b = b

|}
        ^ clause
      in
      let path endpoints lhs proof =
        source
          ({|test : (f : Bool → Bool) (x : Bool) → |} ^ endpoints
         ^ {|
test f x i with f x in eq
... | true  = use |} ^ lhs
         ^ {| eq true
... | false = use (f x) false |} ^ proof ^ " true\n")
      in
      let body = "(f x) true" in
      accepts ~bare:true (path "true ≡ true" body "eq");
      rejects ~bare:true (path "false ≡ true" body "eq") "at the endpoint i0";
      rejects ~bare:true (path "true ≡ false" body "eq") "at the endpoint i1";
      rejects ~bare:true (path "true ≡ true" body "_") "unsolved metavariable";
      rejects ~bare:true (path "true ≡ true" "true (f x)" "eq") "!=<";
      rejects ~bare:true (path "true ≡ true" "x true" "eq") "!=<";
      rejects ~bare:true (path "true ≡ f x" body "eq") "binds an interval";
      rejects ~bare:true
        (source
           {|test : (p : true ≡ true) → true ≡ true
test p i with p i in eq
... | true  = use (p i) true eq true
... | false = use (p i) false eq true
|})
        "binds an interval")
