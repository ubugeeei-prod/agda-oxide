let describe = Test.describe
let accepts, rejects = Source_cases.(accepts, rejects)

let () =
  describe "pending checks" @@ fun it ->
  it "should discharge trial instances without catching a delayed mismatch"
    (fun () ->
      let source n action expected =
        Printf.sprintf
          {|
open import Agda.Builtin.Nat using (zero; suc) renaming (Nat to ℕ)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using ([]; _∷_)
open import Agda.Builtin.Unit using (⊤)
open import Agda.Builtin.Reflection using (Arg; arg; arg-info; modality; visible; relevant; quantity-ω; def; con; lit; nat; unify; catchTC; bindTC; typeError)
vArg : {A : Set} → A → Arg A
vArg = arg (arg-info visible (modality relevant quantity-ω))
record Key (A : Set) : Set where
  field read : A → ℕ
open Key {{...}} using (read)
instance
  key : Key ℕ
  key .read x = x
same : ∀ {A : Set} {{k : Key A}} (x : A) → read x ≡ 0 → ℕ
same x eq = 7
test : ℕ
test = unquote λ h →
  let attempt = unify h (def (quote same) (vArg (lit (nat %s)) ∷ vArg (con (quote refl) []) ∷ []))
      fallback = unify h (lit (nat 8))
  in %s
good : test ≡ %s
good = refl
|}
          n action expected
      in
      let direct = "catchTC attempt fallback" in
      let discard =
        "catchTC (bindTC (catchTC attempt (typeError [])) (λ _ → typeError \
         [])) fallback"
      in
      accepts ~bare:true (source "0" direct "7");
      rejects ~bare:true (source "1" direct "8") "leaves constraints";
      accepts ~bare:true (source "0" discard "8"));
  it "should resolve a reflected instance before testing equality in catchTC"
    (fun () ->
      let source ?(outer = false) n =
        let start, finish =
          if outer then ("choose (", ") zero") else ("", "")
        in
        Metaprograms_sources_test.header
        ^ {|
record Key (A : Set) : Set where
  field read : A → ℕ
open Key {{...}}
instance
  key : Key ℕ
  key .read x = x
same : ∀ {A : Set} {{k : Key A}} (x : A) → read x ≡ 0 → ℕ
same x eq = 7
choose : ∀ {A : Set} {{k : Key A}} → ℕ → A → ℕ
choose x y = x + read y
test : ℕ
test = |}
        ^ start
        ^ {|unquote λ h →
  bindTC (checkType unknown unknown) λ p →
  bindTC (unify h (def (quote same) (vArg (lit (nat |}
        ^ n
        ^ {|)) ∷ vArg p ∷ []))) λ _ →
  catchTC (unify p (con (quote refl) [])) (typeError (strErr "different" ∷ []))|}
        ^ finish ^ {|
good : test ≡ 7
good = refl
|}
      in
      accepts (source "0");
      rejects (source "1") "different";
      (* The last argument of choose determines the earlier instance. *)
      accepts (source ~outer:true "0");
      rejects (source ~outer:true "1") "different")
