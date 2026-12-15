let describe = Test.describe
let accepts, rejects = Source_cases.(accepts, rejects)

let () =
  describe "head names" @@ fun it ->
  it "should resolve a shadowing argument before the global definition"
    (fun () ->
      let source result =
        Printf.sprintf
          {|
open import Agda.Builtin.Bool using (Bool)
open import Agda.Builtin.Nat using (Nat; zero)

key : Nat
key = zero

read : Bool → %s
read key = key
|}
          result
      in
      accepts ~bare:true (source "Bool");
      rejects ~bare:true (source "Nat") "!=<")
