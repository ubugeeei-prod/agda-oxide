let describe = Test.describe
let accepts, rejects = Source_cases.(accepts, rejects)

let () =
  describe "head elimination" @@ fun it ->
  it "should honor erased parameters while keeping constructor fields live"
    (fun () ->
      let source field body =
        {|{-# OPTIONS --erasure #-}
module test where
data N : Set where z : N
data Box (@0 n : N) : Set where
  pack : |}
        ^ field
        ^ {|Box n
data Wrap (A : Set) : Set where wrap : A → Wrap A
f : (@0 n : N) → Wrap (Box n)
f n = |}
        ^ body ^ "\n"
      in
      accepts ~bare:true (source "" "let v = pack in wrap v");
      accepts ~bare:true (source "" "wrap (pack {n})");
      rejects ~bare:true (source "" "wrap (pack {z})") "z !=< n";
      rejects ~bare:true (source "" "wrap (pack {Box n})") "Set !=< N";
      rejects ~bare:true
        (source "N → " "wrap (pack {n} n)")
        "[VariableIsErased]");
  it "should infer a hidden projection parameter from the principal argument"
    (fun () ->
      let source result =
        Printf.sprintf
          {|
open import Agda.Builtin.Bool using (Bool)
open import Agda.Builtin.Nat using (Nat)

record Box (A : Set) : Set where
  field unbox : A
open Box using (unbox)

read : Box Nat → %s
read x = x .unbox
|}
          result
      in
      accepts ~bare:true (source "Nat");
      rejects ~bare:true (source "Bool") "!=<")
