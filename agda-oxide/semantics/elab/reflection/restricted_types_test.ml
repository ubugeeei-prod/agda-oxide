let describe = Test.describe
let accepts, rejects = Source_cases.(accepts, rejects)

let () =
  describe "restricted types" @@ fun it ->
  it "should preserve an excluded function at the head of a reflected goal"
    (fun () ->
      let source names =
        Printf.sprintf
          {|
module test where
open import Agda.Builtin.Reflection
open import Agda.Builtin.Unit
open import Agda.Builtin.Bool
open import Agda.Builtin.List
open import Agda.Builtin.Nat
open import Agda.Builtin.Sigma
F : Set → Set
F X = X
inspect : Term → Term → TC ⊤
inspect (def (quote F) (arg _ (def (quote Nat) []) ∷ [])) h = unify h (lit (nat 1))
inspect _ _ = typeError (strErr "wrong head" ∷ [])
macro
  solve : Term → TC ⊤
  solve h = withReduceDefs (false , %s)
    (bindTC (inferType h) λ t → bindTC (reduce t) λ u → inspect u h)
answer : F Nat
answer = solve
|}
          names
      in
      accepts ~bare:true (source "quote F ∷ []");
      rejects ~bare:true (source "[]") "wrong head");
  it "should preserve a restricted head over module parameters" (fun () ->
      accepts ~bare:true
        {|
module test where
open import Agda.Builtin.Reflection
open import Agda.Builtin.Unit
open import Agda.Builtin.Bool
open import Agda.Builtin.List
open import Agda.Builtin.Nat
open import Agda.Builtin.Sigma
F : Set → Set
F X = X
inspect : Term → Term → TC ⊤
inspect (def (quote F) (arg _ (var 1 []) ∷ [])) h = unify h (var 0 [])
inspect _ _ = typeError (strErr "wrong head" ∷ [])
macro
  solve : Term → TC ⊤
  solve h = withReduceDefs (false , quote F ∷ [])
    (bindTC (inferType h) λ t → bindTC (reduce t) λ u → inspect u h)
module _ {A : Set} (a : A) where
  answer : F A
  answer = solve
|})
