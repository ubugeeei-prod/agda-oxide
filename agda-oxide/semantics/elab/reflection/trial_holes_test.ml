let describe = Test.describe
let accepts, rejects = Source_cases.(accepts, rejects)

let () =
  describe "trial holes" @@ fun it ->
  it "should roll back a shared index only after successful unification"
    (fun () ->
      let source ?(after = "") right operands commit result =
        Printf.sprintf
          {|
open import Agda.Builtin.Reflection
open import Agda.Builtin.Bool
open import Agda.Builtin.List
open import Agda.Builtin.Nat
open import Agda.Builtin.Unit
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
data F : Nat → Set where
  here : ∀ {n} → F (suc n)
vis : Term → Arg Term
vis = arg (arg-info visible (modality relevant quantity-ω))
index : Term → Term
index t = def (quote F) (vis t ∷ [])
left right : Term
left = index (con (quote suc) (vis unknown ∷ []))
right = %s
macro
  inspect : Term → TC ⊤
  inspect h = bindTC (runSpeculative
    (catchTC (bindTC (unify %s) λ _ → %sreturnTC (true , %s))
             (returnTC (false , false)))) λ where
    true → unify h (con (quote true) [])
    false → unify h (con (quote false) [])
answer : Bool
answer = inspect
law : answer ≡ %s
law = refl
|}
          right operands after commit result
      in
      let same = source "left" "left right" in
      let pending = "runSpeculative with pending obligations" in
      accepts ~bare:true (same "false" "true");
      accepts ~bare:true
        (source "index (lit (nat 0))" "left right" "false" "false");
      accepts ~bare:true
        (source "index unknown" "(index unknown) right" "false" "true");
      rejects ~bare:true (same "false" "false") "true ≡ true !=< true ≡ false";
      rejects ~bare:true (same "true" "true") pending;
      rejects ~bare:true
        (source "left" "unknown unknown" "false" "true")
        pending;
      rejects ~bare:true
        (source ~after:"bindTC (checkType unknown (quoteTerm Nat)) λ _ → "
           "left" "left right" "false" "true")
        pending);
  it "should compare constructor indices against fresh variables under a binder"
    (fun () ->
      accepts ~bare:true
        {|
open import Agda.Builtin.Reflection
open import Agda.Builtin.Bool
open import Agda.Builtin.List
open import Agda.Builtin.Nat
open import Agda.Builtin.Unit
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
data Wrap : Set where
  mk : Nat → Wrap
data F : Wrap → Bool → Set where
  here : ∀ {n} → F (mk n) true
vis : Term → Arg Term
vis = arg (arg-info visible (modality relevant quantity-ω))
index : Term → Term → Term
index t b = def (quote F) (vis t ∷ vis b ∷ [])
left right : Term
left = index (con (quote mk) (vis unknown ∷ [])) unknown
right = index unknown unknown
macro
  inspect : Term → TC ⊤
  inspect h = bindTC (inContext (("n" , vis (quoteTerm Nat)) ∷ []) (runSpeculative
    (catchTC (bindTC (unify left right) λ _ → returnTC (true , false))
             (returnTC (false , false))))) λ where
    true → unify h (con (quote true) [])
    false → unify h (con (quote false) [])
answer : Bool
answer = inspect
law : answer ≡ true
law = refl
|});
  it "should roll back a fresh argument only after its domain was solved"
    (fun () ->
      let source argument commit result =
        Printf.sprintf
          {|{-# OPTIONS --safe --without-K #-}
module test where
open import Agda.Builtin.Reflection
open import Agda.Builtin.Bool
open import Agda.Builtin.Nat
open import Agda.Builtin.List
open import Agda.Builtin.Sigma
open import Agda.Builtin.Unit
open import Agda.Builtin.Equality
id : Nat → Nat
id n = n
call : Term → Term
call x = def (quote id) (arg (arg-info visible (modality relevant quantity-ω)) x ∷ [])
macro
  probe : Term → TC ⊤
  probe h =
    bindTC (runSpeculative
      (bindTC (checkType unknown unknown) λ x →
       bindTC (checkType (call x) (quoteTerm Nat)) λ _ →
       bindTC (withReconstructed true
         (checkType (con (quote true) []) (quoteTerm Bool))) λ where
       (con (quote true) []) → returnTC (%s , %s)
       _ → typeError []))
      (λ n → unify h (lit (nat %s)))
test : Nat
test = probe
law : test ≡ 7
law = refl
|}
          argument commit result
      in
      accepts ~bare:true (source "7" "false" "n");
      rejects ~bare:true (source "7" "true" "n")
        "runSpeculative with pending obligations";
      rejects ~bare:true (source "x" "false" "7")
        "a metavariable escaping runSpeculative");
  it "should discard unused local domains only when the trial rolls back"
    (fun () ->
      let source action =
        {|
open import Agda.Builtin.Reflection
open import Agda.Builtin.Bool
open import Agda.Builtin.Nat
open import Agda.Builtin.Sigma
v : Arg Term
v = arg (arg-info visible (modality relevant quantity-ω)) unknown
answer : Nat
answer = unquote λ h → bindTC (runSpeculative
  (extendContext "i" v (|}
        ^ action ^ {|))) (λ n → unify h (lit (nat n)))
|}
      in
      accepts ~bare:true (source "returnTC (4 , false)");
      accepts ~bare:true (source {|extendContext "j" v (returnTC (4 , false))|});
      rejects ~bare:true
        (source "returnTC (4 , true)")
        "runSpeculative with pending obligations";
      rejects ~bare:true
        (source "bindTC (checkType unknown unknown) λ _ → returnTC (4 , false)")
        "runSpeculative with pending obligations");
  it "should keep the local spine of an inferred type in a reversible trial"
    (fun () ->
      let source trial result solve =
        Printf.sprintf
          {|
open import Agda.Builtin.Bool
open import Agda.Builtin.Nat
open import Agda.Builtin.Unit
open import Agda.Builtin.List
open import Agda.Builtin.Sigma
open import Agda.Builtin.Reflection
open import Agda.Builtin.Equality
macro
  fetch : Term → TC ⊤
  fetch h =
    bindTC (runSpeculative
      (bindTC (inferType unknown) λ where
        t@(meta m (arg _ (var 0 []) ∷ [])) →
          bindTC (runSpeculative (bindTC (unify %s (def (quote Bool) [])) λ _ →
            returnTC (7 , false))) λ n → returnTC (%s)
        _ → typeError (strErr "wrong type spine" ∷ [])))
      (λ n → unify h (lit (nat %s)))
test : Bool → Nat
test b = fetch
law : test true ≡ 7
law = refl
|}
          trial result solve
      in
      accepts ~bare:true (source "t" "n , false" "n");
      rejects ~bare:true
        (source "t" "n , true" "n")
        "runSpeculative with pending obligations";
      rejects ~bare:true
        (source "t" "t , false" "7")
        "a metavariable escaping runSpeculative";
      rejects ~bare:true
        (source "(meta m [])" "n , false" "n")
        "unquoting a metavariable other than the hole of the tactic")
