let describe = Test.describe
let accepts, rejects = Source_cases.(accepts, rejects)

let () =
  describe "trial telescopes" @@ fun it ->
  it "should expose only the telescope shape of a discarded constructor type"
    (fun () ->
      let query = "withNormalisation true (inferType (con (quote pair) []))" in
      let action ?(before = "") ?(commit = "false") query =
        Printf.sprintf "bindTC (%s) λ t → %sreturnTC (t , %s)" query before
          commit
      in
      let source ?(field = "_") ?(read = "") ?(count = 2) computation =
        Printf.sprintf
          {|
{-# OPTIONS --safe --without-K #-}
module test where
open import Agda.Builtin.Reflection
open import Agda.Builtin.Bool
open import Agda.Builtin.Nat
open import Agda.Builtin.List
open import Agda.Builtin.Sigma
open import Agda.Builtin.Unit
open import Agda.Builtin.Equality
record Pair (A B : Set) : Set where
  constructor pair
  field fst : A
        snd : B
macro
  inspect : Term → TC ⊤
  inspect h = bindTC (runSpeculative
    (%s)) λ where
       (pi %s (abs _ (pi _ _))) → %sunify h (lit (nat %d))
       _ → typeError []
module _ (A B : Set) where
  count : Pair A B → Nat
  count x = inspect
  law : (x : Pair A B) → count x ≡ 2
  law _ = refl
|}
          computation field read count
      in
      let pending = "runSpeculative with pending obligations" in
      let opaque = "a metaprogram that inspects a withheld reflection" in
      let normal = action query in
      accepts ~bare:true (source normal);
      rejects ~bare:true (source ~count:3 normal) "3 ≡ 3 !=< 3 ≡ 2";
      rejects ~bare:true (source (action ~commit:"true" query)) pending;
      rejects ~bare:true
        (source
           (action ~before:"bindTC (checkType unknown unknown) λ _ → " query))
        pending;
      rejects ~bare:true
        (source (action ("runSpeculative (" ^ normal ^ ")")))
        pending;
      rejects ~bare:true (source ~field:"(arg _ (meta _ _))" normal) opaque;
      rejects ~bare:true
        (source ~field:"(arg _ x)" ~read:"bindTC (inferType x) λ _ → " normal)
        opaque)
