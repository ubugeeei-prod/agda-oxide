let describe = Test.describe
let accepts, rejects = Source_cases.(accepts, rejects)

let () =
  describe "head elimination" @@ fun it ->
  it "should infer the partial family and check both sides on the overlap"
    (fun () ->
      let options = "{-# OPTIONS --safe --erased-cubical #-}\n" in
      let source ?(target = "A") faces right =
        Printf.sprintf
          {|
open import Agda.Primitive.Cubical
  using (I; Partial; PartialP; IsOne1; IsOne2; primPOr)
  renaming (primIMax to _∨_)
test : (i j : I) (A B : Partial (i ∨ j) Set) (u v : PartialP (i ∨ j) A)
     → PartialP (i ∨ j) %s
test i j A B u v = primPOr %s (λ z → u (IsOne1 i j z)) (λ z → %s)
|}
          target faces right
      in
      let rhs = "u (IsOne2 i j z)" in
      accepts ~bare:true ~options (source "i j" rhs);
      let reject faces right =
        rejects ~bare:true ~options (source faces right)
      in
      reject "i j" "v (IsOne2 i j z)" "on the overlap";
      reject "i i" rhs "IsOne i !=< IsOne j";
      reject "i j" "_" "unsolved metavariable";
      let foreign faces =
        rejects ~bare:true ~options (source ~target:"B" faces rhs) "!=<"
      in
      foreign "i j";
      foreign "i j {A = A}");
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
