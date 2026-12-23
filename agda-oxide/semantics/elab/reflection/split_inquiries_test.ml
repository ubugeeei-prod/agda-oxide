let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it "should infer a branch goal under the checked constructor telescope"
    (fun () ->
      let fallback =
        {|clause (("_" , vis unknown) ∷ []) (vis (var 0) ∷ []) unknown ∷ |}
      in
      let source ?(constructor = "pair") ?(variable = 1) ?(body = "unknown")
          ?(rest = fallback) ?(check = "checkType probe target") ?(before = "")
          ?(eta = "") ?(snd_field = "y") ?(tail = "_") ?(escape = false) flag =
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
%s  constructor pair
  field fst : A
        snd : B
vis : ∀ {A : Set} → A → Arg A
vis = arg (arg-info visible (modality relevant quantity-ω))

target : Type
target = pi (vis (def (quote Pair) (vis (var 2 []) ∷ vis (var 1 []) ∷ []))) (abs "_" (var 3 []))

probe : Term
probe = pat-lam
  (clause (("fst" , vis unknown) ∷ ("snd" , vis unknown) ∷ [])
    (vis (con (quote %s) (vis (var %d) ∷ vis (var 0) ∷ [])) ∷ []) %s ∷ %s[]) []

macro
  inspect : Term → TC ⊤
  inspect h = bindTC (runSpeculative
    (bindTC (%s) λ where
       (pat-lam (clause ((n , x) ∷ (m , y) ∷ []) _ t ∷ %s) []) →
         extendContext n x (extendContext m %s (bindTC (inferType t) λ where
           (var 4 []) → %sreturnTC (%s , %s)
           _ → typeError []))
       _ → typeError [])) λ k → unify h %s

module _ (A B : Set) where
  count : Pair A B → Nat
  count x = inspect
  law : (x : Pair A B) → count x ≡ 2
  law _ = refl
|}
          eta constructor variable body rest check tail snd_field before
          (if escape then "t" else "2")
          flag
          (if escape then "k" else "(lit (nat k))")
      in
      let unsupported = "a pattern lambda inside catchTC or runSpeculative" in
      let pending = "runSpeculative with pending obligations" in
      accepts ~bare:true (source "false");
      rejects ~bare:true (source "true") pending;
      rejects ~bare:true
        (source ~before:"bindTC (checkType unknown unknown) λ _ → " "false")
        pending;
      rejects ~bare:true (source ~eta:"  no-eta-equality\n" "false") unsupported;
      rejects ~bare:true
        (source ~escape:true "false")
        "a metavariable escaping runSpeculative";
      rejects ~bare:true
        (source ~tail:"_ ∷ []" "false")
        "a metaprogram that inspects a withheld reflection";
      rejects ~bare:true
        (source ~snd_field:"(vis (var 3 []))" "false")
        "unquoting a metavariable other than the hole of the tactic";
      rejects ~bare:true (source ~variable:0 "false") unsupported;
      rejects ~bare:true (source ~constructor:"zero" "false") unsupported;
      rejects ~bare:true (source ~rest:"" "false") unsupported;
      rejects ~bare:true (source ~body:"(var 0 [])" "false") unsupported;
      rejects ~bare:true
        (source
           ~check:
             "runSpeculative (bindTC (checkType probe target) λ c → returnTC \
              (c , false))"
           "false")
        unsupported)
