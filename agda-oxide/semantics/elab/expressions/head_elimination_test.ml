let describe = Test.describe
let accepts, rejects = Source_cases.(accepts, rejects)

let () =
  describe "head elimination" @@ fun it ->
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
