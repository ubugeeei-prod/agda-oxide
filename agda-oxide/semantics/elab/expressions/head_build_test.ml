let describe = Test.describe
let accepts, rejects = Source_cases.(accepts, rejects)

let () =
  describe "head build" @@ fun it ->
  it "should infer a relation from its source before checking the clauses"
    (fun () ->
      let options = "{-# OPTIONS --safe --erased-cubical #-}\n" in
      let source branch =
        Printf.sprintf
          {|
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Nat using (zero)
data Box (A : Set) : Set where
  box : Box A
via : {A B : Set} (P : A → B → Set)
    → ((x : A) (y : B) → P x y → B)
    → Box A → Box B
via _ _ _ = box
test : Box Bool → Box Bool
test src = via (λ { true _ → Bool ; false _ → Bool })
               (λ { true y p → %s ; false y p → p }) src
|}
          branch
      in
      accepts ~options ~bare:true (source "p");
      rejects ~options ~bare:true (source "zero") "Nat !=< Bool");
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
