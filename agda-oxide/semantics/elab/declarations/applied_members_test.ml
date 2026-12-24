let accepts = Source_cases.accepts

let register it =
  it "should pass on the submodules of an applied module it re-exports"
    (fun () ->
      (* What the record module of an applied module still takes are its own
         parameters, so applying the re-export to a record value works.
         Re-exporting a module that still takes its parameters keeps them
         out of the re-exporting module's. Pinned Agda 2.8.0 checks both. *)
      accepts
        {|
module Base (X : Set) where
  record R (A : Set) : Set where
    field get : A → X
  postulate other : X → X

module Core (Y : Set) where
  module B = Base Y
  module Short where
    open B public using (module R)
  module Aliased where
    open module A = B public using (module R)
  module Unapplied where
    open Base public using (module R)
  same : Y → Y
  same y = y

module Use = Core ℕ

read : Base.R ℕ ℕ → ℕ
read r = U.get 0
  where module U = Use.Short.R r

aliased : Base.R ℕ ℕ → ℕ
aliased r = V.get 0
  where module V = Use.Aliased.R r

unapplied : Base.R ℕ ℕ → ℕ
unapplied r = Use.Unapplied.R.get r 0
|});
  it "should compute the type of a copied instance once for all searches"
    (fun () ->
      let searches count goal =
        let use index =
          Printf.sprintf "  use%d : Nat\n  use%d = pick {%d} {%s}\n" index index
            index goal
        in
        Source.of_string
          ({|{-# OPTIONS --safe --without-K #-}
module Demo where
open import Agda.Builtin.Nat using (Nat; zero; suc)
data Unit : Set where
  unit other : Unit
slow : Nat → Unit → Unit
slow zero x = x
slow (suc n) x = slow n (slow n x)
record Box : Set where
  field value : Unit
box : Box
box .Box.value = slow 10 unit
data Witness (n : Nat) (x : Unit) : Set where
  proof : Witness n x
module Use (b : Box) where
  instance
    found : {n : Nat} → Witness n (Box.value b)
    found = proof
pick : {n : Nat} {x : Unit} ⦃ _ : Witness n x ⦄ → Nat
pick = zero
answer : Nat
answer = zero
  where
  open module Opened = Use box
|}
          ^ String.concat "" (List.init count use))
      in
      let check max_steps input =
        Check.run ~max_steps ~path:"Demo.agda" input
      in
      (* Sixteen searches took more than 67,000 steps when each of them
         computed the field again. *)
      ignore (Result.get_ok (check 6000 (searches 16 "unit")));
      let error = Result.get_error (check 6000 (searches 1 "other")) in
      Test.assert_eq ~expected:Check.Typing error.kind;
      Test.require
        (Test.contains error.message "No instance of type")
        error.message)
