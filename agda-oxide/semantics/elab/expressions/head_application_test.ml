let describe = Test.describe
let accepts, rejects = Source_cases.(accepts, rejects)

let () =
  describe "head application" @@ fun it ->
  it "should check a dependent result against its written index" (fun () ->
      let source result =
        Printf.sprintf
          {|
open import Agda.Builtin.Nat using (Nat; zero; suc)

data Tag (n : Nat) : Set where
  tag : Tag n

move : (n : Nat) → Tag n → Tag (suc n)
move n x = tag

result : Tag %s
result = move zero tag
|}
          result
      in
      accepts ~bare:true (source "(suc zero)");
      rejects ~bare:true (source "zero") "!=<")
