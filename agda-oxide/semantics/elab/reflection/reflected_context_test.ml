let describe = Test.describe
let accepts, rejects = Source_cases.(accepts, rejects)

let () =
  describe "reflected context" @@ fun it ->
  it "should normalize context domains before their own binders" (fun () ->
      let source mode pattern signature =
        {|
module test where
open import Agda.Builtin.Nat using (Nat; zero)
open import Agda.Builtin.Unit using (⊤)
open import Agda.Builtin.Bool using (true; false)
open import Agda.Builtin.List using ([]; _∷_)
open import Agda.Builtin.Sigma using (_,_)
open import Agda.Builtin.Reflection
Alias : Set
Alias = Nat
macro
  inspect : Term → TC ⊤
  inspect h = bindTC (withNormalisation |}
        ^ mode ^ {| getContext) λ where
    |} ^ pattern
        ^ {| → unify h (lit (nat 1))
    _ → typeError (strErr "wrong head" ∷ [])
sample : |}
        ^ signature ^ " = inspect\n"
      in
      let alias flag name =
        source flag
          ("((_ , arg _ (def (quote " ^ name ^ ") [])) ∷ [])")
          "Alias → Nat\nsample n"
      in
      let dependent i =
        source "true"
          ("((_ , arg _ (var " ^ i ^ " [])) ∷ _ ∷ [])")
          "(A : Set) → A → Nat\nsample A n"
      in
      accepts ~bare:true (alias "true" "Nat");
      rejects ~bare:true (alias "true" "Alias") "wrong head";
      rejects ~bare:true (alias "false" "Nat") "withheld reflection";
      accepts ~bare:true (dependent "0");
      rejects ~bare:true (dependent "1") "wrong head")
