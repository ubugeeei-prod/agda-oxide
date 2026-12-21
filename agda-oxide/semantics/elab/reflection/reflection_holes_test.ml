let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it "should use a solved field in the corresponding generated clause slot"
    (fun () ->
      let source ?(first = 1) ?(snd_type = 2) ?(target = 4)
          ?(solve = "bindTC (unify t (var 1 [])) λ _ → ")
          ?(use = "λ t → unify h (result t)") ?(discard = false) result law =
        Printf.sprintf
          {|
{-# OPTIONS --safe --without-K #-}
module test where
open import Agda.Builtin.Reflection
open import Agda.Builtin.Bool
open import Agda.Builtin.List
open import Agda.Builtin.Sigma
open import Agda.Builtin.Unit
open import Agda.Builtin.Equality
record Pair (A B : Set) : Set where
  constructor pair
  field fst : A
        snd : B
vis : ∀ {A : Set} → A → Arg A
vis = arg (arg-info visible (modality relevant quantity-ω))

result : Term → Term
result t = pat-lam
  (clause (("fst" , vis unknown) ∷ ("snd" , vis unknown) ∷ [])
    (vis (con (quote pair) (vis (var %d) ∷ vis (var %d) ∷ [])) ∷ []) t ∷ []) []

macro
  inspect : Term → TC ⊤
  inspect h = bindTC (%sextendContext "fst" (vis (var 2 []))
    (extendContext "snd" (vis (var %d []))
      (bindTC (checkType unknown (var %d [])) λ t →
       %sreturnTC %s))) %s

module _ (A B : Set) where
  project : Pair A B → Pair A B → %s
  project x = inspect
%s
|}
          first (1 - first)
          (if discard then "runSpeculative (" else "")
          snd_type target solve
          (if discard then "(t , false))" else "t")
          use result law
      in
      let law value =
        Printf.sprintf
          {|
  law : (x : Pair A B) (a : A) (b : B) → project x (pair a b) ≡ %s
  law _ _ _ = refl|}
          value
      in
      let other =
        "unquoting a metavariable other than the hole of the tactic"
      in
      accepts ~bare:true (source "A" (law "a"));
      accepts ~bare:true
        (source ~target:3 ~solve:"bindTC (unify t (var 0 [])) λ _ → " "B"
           (law "b"));
      rejects ~bare:true (source ~first:0 "A" "") other;
      rejects ~bare:true (source ~snd_type:3 "A" "") other;
      rejects ~bare:true (source ~solve:"" "A" "") other;
      rejects ~bare:true (source "B" "") "A !=< B";
      rejects ~bare:true
        (source ~discard:true "A" "")
        "a metavariable escaping runSpeculative";
      rejects ~bare:true
        (source
           ~use:
             {|λ where
       (meta m _) → unify h (result (meta m []))
       _ → typeError []|}
           "A" "")
        other);
  it
    "should quote a declaration argument and its inferred type without \
     unfolding" (fun () ->
      let source quoted argument result =
        Metaprograms_sources_test.generating
        ^ Printf.sprintf
            {|
value : ℕ
value = 9
through : ℕ → ℕ
through x = x
setup : {A : Set} → Name → A → TC ⊤
setup {A} n x = bindTC (quoteTC %s) λ where
  (def _ _) → bindTC (declareDef (vArg n) natT) λ _ →
    defineFun n (clause [] [] (lit (nat 1)) ∷ [])
  _ → typeError []
unquoteDecl answer = setup answer %s
ok : answer ≡ %d
ok = refl
|}
            quoted argument result
      in
      List.iter
        (fun argument ->
          accepts (source "x" argument 1);
          accepts (source "A" argument 1))
        [ "value"; "(through value)" ];
      rejects (source "A" "value" 0) "!=<");
  it "should recover a checked type under an equivalent local telescope"
    (fun () ->
      let source domain hole =
        Printf.sprintf
          {|
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Bool using (Bool; false)
open import Agda.Builtin.Unit using (⊤)
open import Agda.Builtin.List using ([]; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Reflection
  using (Term; TC; Arg; arg; arg-info; visible; modality; relevant; quantity-ω;
         bindTC; noConstraints; extendContext; checkType; unknown; meta; var; unify; lam;
         abs; inferType; def; pi; typeError; strErr)
ty : Term
ty = def (quote Nat) []
domain : Arg Term
domain = arg (arg-info visible (modality relevant quantity-ω)) ty

macro
  build : Term → TC ⊤
  build h = bindTC (extendContext "x" domain (checkType unknown (quoteTerm (Bool → Nat)))) λ where
    t@(meta m (arg _ (var 0 []) ∷ [])) →
      bindTC (unify h (lam visible (abs "y" t))) λ _ →
      bindTC (extendContext "z" %s (inferType %s)) λ where
        (pi (arg _ (def (quote Bool) [])) (abs _ (def (quote Nat) []))) →
          noConstraints (extendContext "z" domain (unify t (lam visible (abs "b" (var 1 [])))))
        _ → typeError (strErr "wrong type" ∷ [])
    _ → typeError (strErr "wrong spine" ∷ [])
test : Nat → Bool → Nat
test = build
law : test 3 false ≡ 3
law = refl
|}
          domain hole
      in
      accepts ~bare:true (source "domain" "t");
      let reject domain hole =
        rejects ~bare:true (source domain hole)
          "unquoting a metavariable other than the hole of the tactic"
      in
      reject "domain" "(meta m [])";
      reject
        "(arg (arg-info visible (modality relevant quantity-ω)) (def (quote \
         Bool) []))"
        "t");
  it "should preserve hidden variable arguments of local holes" (fun () ->
      accepts ~bare:true
        {|
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.List using ([]; _∷_)
open import Agda.Builtin.Reflection
open import Agda.Builtin.Unit using (⊤)
open import Agda.Builtin.Equality using (_≡_; refl)
ty : Term
ty = def (quote Nat) []
argTy : Arg Term
argTy = arg (arg-info hidden (modality relevant quantity-ω)) ty
macro
  build : Term → TC ⊤
  build h = bindTC (extendContext "x" argTy (checkType unknown ty)) λ where
    t@(meta _ (arg (arg-info hidden _) (var 0 []) ∷ [])) →
      bindTC (extendContext "z" argTy (unify t (var 0 []))) λ _ → unify h (lit (nat 3))
    _ → typeError (strErr "wrong spine" ∷ [])
test : Nat
test = build
law : test ≡ 3
law = refl
|});
  it "should reject a pending binder domain inside noConstraints" (fun () ->
      rejects ~bare:true
        {|
open import Agda.Builtin.Nat
open import Agda.Builtin.Reflection
open import Agda.Builtin.List
answer : Nat
answer = unquote λ h → bindTC
  (noConstraints (extendContext "z"
    (arg (arg-info visible (modality relevant quantity-ω)) unknown)
    (unify (lit (nat 1)) (lit (nat 1)))))
  (λ _ → unify h (lit (nat 4)))
|}
        "noConstraints with pending obligations")
