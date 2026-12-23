let describe = Test.describe
let accepts, rejects = Source_cases.(accepts, rejects)

let () =
  describe "withheld arguments" @@ fun it ->
  it "should preserve hidden and visible operands after a reduced projection"
    (fun () ->
      let source argument =
        Printf.sprintf
          {|
open import Agda.Builtin.Reflection
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.List
open import Agda.Builtin.Unit
open import Agda.Builtin.Equality
record Ord (A : Set) : Set₁ where
  no-eta-equality
  field rel : {x : A} → A → Set
pick : Term → Term → TC ⊤
pick h (def (quote Ord.rel) (arg _ _ ∷ arg _ _ ∷ arg (arg-info hidden _) x ∷ arg (arg-info visible _) y ∷ [])) =
  unify h %s
pick _ _ = typeError (strErr "expected relation" ∷ [])
macro
  extract : Set → Term → TC ⊤
  extract A h = bindTC (quoteTC A) λ t → bindTC (reduce t) (pick h)
test : (P : Ord Nat) (x y : Nat) → extract (Ord.rel P {x} y) ≡ y
test P x y = refl
|}
          argument
      in
      accepts ~bare:true (source "y");
      rejects ~bare:true (source "x") "!=<")
