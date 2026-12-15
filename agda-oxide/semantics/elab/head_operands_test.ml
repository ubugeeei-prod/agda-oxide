let describe = Test.describe
let accepts, rejects = Source_cases.(accepts, rejects)

let () =
  describe "head operands" @@ fun it ->
  it "should infer a lambda domain from the operand that follows it" (fun () ->
      let source result =
        Printf.sprintf
          {|
open import Agda.Builtin.Bool using (Bool)
open import Agda.Builtin.Nat using (Nat; zero)

data Box (A : Set) : Set where
  box : A → Box A

apply : {A B : Set} → (A → B) → Box A → B
apply f (box x) = f x

run : Box ({n : Nat} → Nat → Nat) → %s
run f = apply (λ g → g {zero} zero) f
|}
          result
      in
      accepts ~bare:true (source "Nat");
      rejects ~bare:true (source "Bool") "!=<")
