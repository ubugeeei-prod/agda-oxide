let describe = Test.describe
let accepts, rejects = Source_cases.(accepts, rejects)

let () =
  describe "goal instances" @@ fun it ->
  it "should inspect matching instances of a fresh closed goal" (fun () ->
      let source ?(keep = "false") ?(extra = "") index pattern =
        {|
module test where
open import Agda.Builtin.Nat using (Nat; suc)
open import Agda.Builtin.Unit using (⊤)
open import Agda.Builtin.List
open import Agda.Builtin.Reflection
open import Agda.Builtin.Bool using (true; false)
open import Agda.Builtin.Sigma using (_,_)
record C (i : Nat) : Set where
  constructor wrap
  field n : Nat
instance
  witness : C 0
  witness = wrap 3
|}
        ^ extra
        ^ {|
query : Term → TC (Agda.Builtin.Sigma.Σ Nat λ _ → Agda.Builtin.Bool.Bool)
query (meta m []) = bindTC (getInstances m) λ where
  |}
        ^ pattern ^ {| → returnTC (1 , |} ^ keep
        ^ {|)
  _ → typeError (strErr "wrong candidates" ∷ [])
query _ = typeError (strErr "wrong hole" ∷ [])
macro
  inspect : Term → TC ⊤
  inspect h = bindTC (runSpeculative (bindTC (checkType unknown (quoteTerm (C |}
        ^ index
        ^ {|))) query)) λ n → unify h (lit (nat n))
test : Nat
test = inspect
|}
      in
      let witness = "(def (quote witness) [] ∷ [])" in
      let extra = "  next : {i : Nat} → C (suc i)\n  next {i} = wrap i\n" in
      accepts ~bare:true (source ~extra "1" "(def (quote next) [] ∷ [])");
      accepts ~bare:true (source ~extra "0" witness);
      rejects ~bare:true (source ~extra "1" witness) "wrong candidates";
      accepts ~bare:true (source "0" witness);
      accepts ~bare:true (source "1" "[]");
      rejects ~bare:true
        (source ~keep:"true" "0" witness)
        "runSpeculative with pending obligations";
      rejects ~bare:true (source "1" witness) "wrong candidates")
