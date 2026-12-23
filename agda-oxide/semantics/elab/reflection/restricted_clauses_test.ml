let describe = Test.describe
let accepts, rejects = Source_cases.(accepts, rejects)

let () =
  describe "restricted clauses" @@ fun it ->
  it "should stop reducing a partial alias at an excluded family" (fun () ->
      let source name n =
        Printf.sprintf
          {|
open import Agda.Builtin.Nat using (Nat; zero)
open import Agda.Builtin.Unit using (⊤)
open import Agda.Builtin.Reflection
open import Agda.Builtin.Bool using (false; true)
open import Agda.Builtin.List
open import Agda.Builtin.Sigma
F : Nat → Set → Set
F n A = Nat
G : Set → Set
G = F 3
observe : Term → Term → TC ⊤
observe h (def (quote F) (arg _ n ∷ arg _ _ ∷ [])) = unify h n
observe _ _ = typeError (strErr "unexpected family" ∷ [])
macro
  solve : Term → TC ⊤
  solve h = withReduceDefs (false , quote %s ∷ []) (bindTC (inferType h) λ t →
    bindTC (reduce t) (observe h))
result : (A : Set) → G A
result A = solve
open import Agda.Builtin.Equality
test : result Nat ≡ %d
test = refl
|}
          name n
      in
      accepts ~bare:true (source "F" 3);
      rejects ~bare:true (source "F" 4) "!=";
      rejects ~bare:true (source "G" 3) "unexpected family")
