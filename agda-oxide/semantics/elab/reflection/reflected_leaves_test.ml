let describe = Test.describe
let accepts, rejects = Source_cases.(accepts, rejects)
let header = Metaprograms_sources_test.header

let () =
  describe "reflected leaves" @@ fun it ->
  it "should keep reflected Nat constructors apart from literals" (fun () ->
      (* Unquoting [suc] applied to a constructor or a literal keeps the
         constructor form, so quoting it back does not give a literal.
         Pinned Agda 2.8.0 rejects both modules; agx used to accept the
         first. *)
      let module_ claim =
        {|
module test where
open import Agda.Builtin.Reflection
open import Agda.Builtin.Equality
open import Agda.Builtin.Nat
open import Agda.Builtin.List
open import Agda.Builtin.Unit

give : Term → Term → TC ⊤
give t hole = unify hole t

vArg : {A : Set} → A → Arg A
vArg = arg (arg-info visible (modality relevant quantity-ω))

_ : quoteTerm (unquote (give |}
        ^ claim ^ {|)) ≡ lit (nat 2)
_ = refl
|}
      in
      rejects ~bare:true (module_ "(quoteTerm (suc (suc zero)))") "lit (nat 2)";
      rejects ~bare:true
        (module_ "(con (quote suc) (vArg (lit (nat 1)) ∷ []))")
        "lit (nat 2)")
  (* Agda 2.8.0 accepts the same file, warning that the tactic of
     [explicit] is ignored. *);
  it "should reflect and unquote canonical float literals" (fun () ->
      accepts
        (header
       ^ {|
open import Agda.Builtin.Float
p : quoteTerm 1.25 ≡ lit (float 1.25)
p = refl
f : Float
f = unquote (λ h → unify h (lit (float 1.25)))
q : f ≡ 1.25
q = refl
|}
        ));
  it "should check a reflected hole type against a supplied sort" (fun () ->
      let source index =
        header
        ^ {|
open import Agda.Primitive using (Setω)
data Large : ℕ → Setω where
  point : Large 1
macro
  build : Term → TC ⊤
  build h =
    bindTC (inferType h) λ goal →
    bindTC (unify (def (quote Large) (vArg (lit (nat |}
        ^ index
        ^ {|)) ∷ [])) goal) λ _ →
    unify h (con (quote point) [])
built = build
check : Large 1
check = built
|}
      in
      accepts (source "1");
      rejects (source "2") "Large 1 !=< Large 2")
