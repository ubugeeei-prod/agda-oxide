let describe = Test.describe
let accepts, rejects = Source_cases.(accepts, rejects)

let () =
  describe "head order" @@ fun it ->
  it "should use the result of composition to select the constructor" (fun () ->
      let source result =
        Printf.sprintf
          {|
open import Agda.Builtin.Bool using (Bool)
open import Agda.Builtin.Nat using (Nat)

data L : Set where
  pack : Nat → L

data R : Set where
  pack : Bool → R

compose : {A B C : Set} → (B → C) → (A → B) → A → C
compose f g x = f (g x)

make : (Nat → Nat) → Nat → %s
make g = compose pack g
|}
          result
      in
      accepts ~bare:true (source "L");
      rejects ~bare:true (source "R") "!=<")
