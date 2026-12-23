let describe = Test.describe
let accepts, rejects = Source_cases.(accepts, rejects)

let () =
  describe "replayed holes" @@ fun it ->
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
        other)
