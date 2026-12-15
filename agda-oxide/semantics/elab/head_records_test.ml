let describe = Test.describe
let accepts, rejects = Source_cases.(accepts, rejects)

let () =
  describe "head records" @@ fun it ->
  it
    "should check record fields in dependency order despite reversed \
     assignments" (fun () ->
      let source element =
        Printf.sprintf
          {|
open import Agda.Builtin.Bool using (Bool; true)
open import Agda.Builtin.Nat using (Nat; zero)

record Pair : Set₁ where
  field
    carrier : Set
    element : carrier

value : Pair
value = record { element = %s ; carrier = Nat }
|}
          element
      in
      accepts ~bare:true (source "zero");
      rejects ~bare:true (source "true") "!=<")
