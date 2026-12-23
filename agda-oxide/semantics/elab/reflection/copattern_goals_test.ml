let describe = Test.describe
let accepts, rejects = Source_cases.(accepts, rejects)

let () =
  describe "copattern goals" @@ fun it ->
  it "should keep the parent arguments separate from a split field index"
    (fun () ->
      let source =
        Printf.sprintf
          {|
module test where
open import Agda.Builtin.Reflection
open import Agda.Builtin.Unit
open import Agda.Builtin.Bool
open import Agda.Builtin.List
open import Agda.Builtin.Nat
open import Agda.Builtin.Sigma
data Box : Set where
  box : Bool → Box
F : Box → Nat → Set
F b n = Nat
record R (n : Nat) : Set where
  field
    k : Nat
    witness : {x : Box} → F x k
inspect : Term → TC Term
inspect (def (quote F) (arg _ (con (quote %s) (arg _ (var 0 []) ∷ [])) ∷ arg _ (def (quote R.k) _) ∷ [])) = returnTC (lit (nat 1))
inspect _ = typeError (strErr "wrong constructor" ∷ [])
macro
  solve : Term → TC ⊤
  solve h = bindTC (withReduceDefs (false , quote F ∷ [])
    (bindTC (inferType h) λ t → bindTC (reduce t) λ u → inspect u)) (unify h)
answer : (p : Σ Nat (λ _ → Nat)) → R (fst p)
answer (n , k) = go where
  go : R n
  go .R.k = k
  go .R.witness {box x} = solve
|}
      in
      accepts ~bare:true (source "box");
      rejects ~bare:true (source "false") "wrong constructor");
  it "should retain the family, parameter and earlier field of a copattern goal"
    (fun () ->
      let source ?(eta = "")
          ?(definition = "result n .R.k = n\nresult n .R.witness = solve")
          argument =
        Printf.sprintf
          {|
open import Agda.Builtin.Nat using (Nat; zero)
open import Agda.Builtin.Unit using (⊤)
open import Agda.Builtin.Reflection
open import Agda.Builtin.Bool using (false; true)
open import Agda.Builtin.List
open import Agda.Builtin.Sigma
F : Nat → Nat → Set
F n x = Nat
record R (n : Nat) : Set where
%s  field
    k : Nat
    witness : (x : Nat) → F n k
proof : Nat → Nat
proof x = x
observe : Term → Term → TC ⊤
observe h (pi _ (abs _ (def f
  (arg _ (%s) ∷ arg _ (def (quote R.k) _) ∷ [])))) with primQNameEquality f (quote F)
... | true = unify h (def (quote proof) [])
... | false = typeError (strErr "unexpected family" ∷ [])
observe _ _ = typeError (strErr "unexpected family" ∷ [])
macro
  solve : Term → TC ⊤
  solve h = withReduceDefs (false , quote F ∷ []) (bindTC (inferType h) λ t →
    bindTC (reduce t) (observe h))
result : (n : Nat) → R n
%s
|}
          eta argument definition
      in
      let local ?eta index argument =
        let definition =
          Printf.sprintf
            {|result n = go where
  go : R %s
  go .R.k = n
  go .R.witness = solve|}
            index
        in
        source ?eta ~definition argument
      in
      accepts ~bare:true (source "var 1 []");
      rejects ~bare:true (source "var 0 []") "unexpected family";
      let lazy_field = local ~eta:"  no-eta-equality\n" "n" in
      accepts ~bare:true (lazy_field "var 1 []");
      rejects ~bare:true (lazy_field "var 0 []") "unexpected family";
      accepts ~bare:true
        (local "_" "meta _ (arg (arg-info visible _) (var 1 []) ∷ [])");
      rejects ~bare:true (local "_" "var 1 []") "unexpected family");
  it "should apply the parent only to the slots before hidden field arguments"
    (fun () ->
      let source eta index =
        Printf.sprintf
          {|
open import Agda.Builtin.Nat using (Nat; zero)
open import Agda.Builtin.Unit using (⊤)
open import Agda.Builtin.Reflection
open import Agda.Builtin.Bool using (false; true)
open import Agda.Builtin.List
open import Agda.Builtin.Sigma
F : Nat → Nat → Set
F n x = Nat
record R (n : Nat) : Set where
%s  field
    k : Nat
    witness : {x y : Nat} → F x k
observe : Term → Term → TC ⊤
observe h (def f
  (arg _ (var %d []) ∷ arg _ (def (quote R.k)
    (arg _ _ ∷ arg _ (def _ (arg _ (var 2 []) ∷ [])) ∷ [])) ∷ [])) with primQNameEquality f (quote F)
... | true = unify h (con (quote zero) [])
... | false = typeError (strErr "unexpected family" ∷ [])
observe _ _ = typeError (strErr "unexpected family" ∷ [])
macro
  solve : Term → TC ⊤
  solve h = withReduceDefs (false , quote F ∷ []) (bindTC (inferType h) λ t →
    bindTC (reduce t) (observe h))
result : (n : Nat) → R n
result n .R.k = n
result n .R.witness {x} {y} = solve
|}
          eta index
      in
      List.iter
        (fun eta ->
          accepts ~bare:true (source eta 1);
          rejects ~bare:true (source eta 0) "unexpected family")
        [ ""; "  no-eta-equality\n" ])
