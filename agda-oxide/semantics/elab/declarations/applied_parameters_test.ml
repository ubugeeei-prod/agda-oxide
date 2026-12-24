let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it "should keep a publicly opened record module applicable locally" (fun () ->
      let source =
        {|{-# OPTIONS --safe --without-K #-}
module Wrapper (A : Set) where
open import Agda.Builtin.Nat using (Nat)
module M (n : Nat) where
  record R : Set where
    field a : Nat
open M public renaming (module R to S)
f : ∀ n → M.R n → Nat
f n r = let open S |}
      in
      accepts ~bare:true (source ^ "r in a\n");
      rejects ~bare:true (source ^ "n in a\n") "Nat !=< R";
      rejects ~bare:true (source ^ "n r in a\n") "Nat !=< R");
  it "should retain the record receiver after applying its re-exporter"
    (fun () ->
      let source =
        {|{-# OPTIONS --safe --without-K #-}
module Foreign where
open import Agda.Builtin.Nat using (Nat)
module Wrapper (A : Set) where
  module M (n : Nat) where
    record R : Set where
      field a : A
  open M public renaming (module R to S)
module Applied = Wrapper Nat
f : ∀ n → Applied.M.R n → Nat
f n r = let open Applied.|}
      in
      accepts ~bare:true (source ^ "S r in a\n");
      accepts ~bare:true (source ^ "M.R r in a\n");
      rejects ~bare:true (source ^ "S n in a\n") "Nat !=< R";
      rejects ~bare:true (source ^ "S r r in a\n") "not a function type");
  it "should specialize only the lexical captures of a re-export" (fun () ->
      accepts
        {|
module Parent (base : ℕ) where
  module Original (x : ℕ) where
    from-original : ℕ
    from-original = base + x
  module Container (k : ℕ) where
    open Original public
    own : ℕ
    own = base + k
  anchor : ℕ
  anchor = base

module Direct = Parent.Container 4 5
keeps-foreign : Direct.from-original 6 ≡ 10
keeps-foreign = refl
gets-both : Direct.own ≡ 9
gets-both = refl

module Applied = Parent 4
module Then = Applied.Container 5
same-foreign : Then.from-original 6 ≡ 10
same-foreign = refl
|});
  it "should keep the arguments of a foreign submodule under a public open"
    (fun () ->
      let source member expected =
        Printf.sprintf
          {|
module Test where
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Equality using (_≡_; refl)
module Base where
%s
  module At (n : Nat) where
    value : Nat
    value = n
module Export (m : Nat) where
  open Base public
  module Own (n : Nat) where
    first : Nat
    first = m
    second : Nat
    second = n
module Applied = Export 1
module Chosen = Applied.At 2
module Local = Applied.Own 3
first : Local.first ≡ 1
first = refl
second : Local.second ≡ 3
second = refl
check : Chosen.value ≡ %d
check = refl
|}
          member expected
      in
      List.iter
        (fun member ->
          Source_cases.accepts ~bare:true (source member 2);
          Source_cases.rejects ~bare:true (source member 1) "!=<")
        [ ""; "  a : Nat\n  a = 4" ]);
  it "should keep the outer parameters of a submodule under a public open"
    (fun () ->
      let source expected =
        Printf.sprintf
          {|
module Library (base : ℕ) where
  module Outer (p : ℕ) where
    sum : ℕ
    sum = base + p
    module Inner (q : ℕ) where
      all : ℕ
      all = base + p + q
  open Outer public
  inside : Inner.all 1 2 ≡ base + 1 + 2
  inside = refl

module Whole = Library.Inner 1 2 4
whole : Whole.all ≡ %d
whole = refl
module Applied = Library 1
sum : Applied.sum 2 ≡ 3
sum = refl
module Rest = Applied.Inner 2 4
rest : Rest.all ≡ 7
rest = refl
module Part = Applied.Inner 2
part : Part.all 4 ≡ 7
part = refl
|}
          expected
      in
      accepts (source 7);
      rejects (source 8) "!=<");
  it "should preserve a foreign record parameter under a public open" (fun () ->
      let source result =
        {|
module Base where
  record R (A : Set) : Set where
    field get : A
module Outer (B : Set) where
  open Base public
module Inner (X Y : Set) where
  open Outer X
  use : R Y → |}
        ^ result ^ {|
  use = R.get
|}
      in
      Source_cases.accepts (source "Y");
      Source_cases.rejects (source "X") "!=<")
