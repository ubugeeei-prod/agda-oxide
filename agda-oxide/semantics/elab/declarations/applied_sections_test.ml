let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it "should keep a copied submodule indexed by its parent's argument"
    (fun () ->
      let source options argument result =
        Printf.sprintf
          {|{-# OPTIONS --safe --without-K%s #-}
module Demo (A : Set) (P : A → Set) where
family : A → Set
family x = P x
module Outer (x : A) where
  module Inner (p : family x) where
    get : P x
    get = p
module Use (x y : A) (px : P x) (py : P y) where
  module Applied = Outer x
  module Field = Applied.Inner %s
  result : P %s
  result = Field.get
|}
          options argument result
      in
      List.iter
        (fun options ->
          accepts ~bare:true (source options "px" "x");
          rejects ~bare:true (source options "py" "x") "!=<";
          rejects ~bare:true (source options "px" "y") "!=<")
        [ ""; " --lossy-unification" ]);
  it
    "should keep remaining parent arguments explicit when opening a copied \
     record" (fun () ->
      let source arguments =
        Printf.sprintf
          {|{-# OPTIONS --safe #-}
module Demo where
open import Agda.Builtin.Nat using (Nat; zero)

module M (A : Set) (a : A) where
  record R (X : Set) : Set where
    field
      get : {i j : Nat} → Nat → Nat

open M Nat using (R)
test : R zero Nat → Nat
test r = get {zero} {zero} zero
  where
  open R %s using (get)
|}
          arguments
      in
      accepts ~bare:true (source "_ r");
      accepts ~bare:true (source "zero r");
      rejects ~bare:true (source "r") "!=<";
      rejects ~bare:true (source "{zero} r") "unexpected hidden argument");
  it "should use the parent visibility even when a method precedes the fields"
    (fun () ->
      let source arguments =
        Printf.sprintf
          {|module Demo where
open import Agda.Builtin.Bool using (Bool)
open import Agda.Builtin.Nat using (Nat)
module Outer (A : Set) (B : Set) where
  record Nested : Set where
    field
      get : B
    alias : B
    alias = get
open Outer Bool

use : Nested Nat → Nat
use r = alias
  where
    open Nested %s
|}
          arguments
      in
      accepts ~bare:true (source "Nat r");
      accepts ~bare:true (source "_ r");
      rejects ~bare:true (source "Bool r") "!=<";
      rejects ~bare:true (source "r") "!=<";
      rejects ~bare:true (source "{Nat} r") "unexpected hidden argument")
