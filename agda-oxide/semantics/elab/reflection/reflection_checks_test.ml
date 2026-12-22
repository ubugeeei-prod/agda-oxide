let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it
    "should preserve an alias in a module parameter across inferred local \
     declarations" (fun () ->
      let source name rhs =
        Printf.sprintf
          {|{-# OPTIONS --safe #-}
module ParameterAlias where
open import Agda.Builtin.Reflection using
  (Term; TC; lit; nat; def; var; pi; abs; arg; bindTC; getContext; unify; typeError; strErr)
open import Agda.Builtin.Bool using (Bool; true)
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.List using ([]; _∷_)
open import Agda.Builtin.Sigma using (_,_)
open import Agda.Builtin.Unit using (⊤)

record Family (x y : Nat) : Set where
  field get : Nat

Alias : Nat → Nat → Set
Alias m n = Family m n

macro
  inspect : Term → TC ⊤
  inspect h = bindTC getContext λ where
    (_ ∷ (_ , arg _ (pi _ (abs _ (def (quote %s)
      (arg _ (var 0 []) ∷ arg _ (var 1 []) ∷ []))))) ∷ _ ∷ []) →
        unify h (lit (nat 1))
    _ → typeError (strErr "wrong context" ∷ [])

choose : Nat → Bool
choose n = true

module _ (n : Nat) (f : ∀ {m} → Alias m n) (x : Nat) where
  sample : Bool
  sample = %s
|}
          name rhs
      in
      List.iter
        (fun rhs ->
          accepts ~bare:true (source "Alias" rhs);
          rejects ~bare:true (source "Family" rhs) "wrong context")
        [ "choose inspect"; "result\n    where\n    result = choose inspect" ]);
  it "should keep the module telescope when a nested macro has its own goal"
    (fun () ->
      let source index clauses =
        Printf.sprintf
          {|{-# OPTIONS --safe #-}
module NestedContext where
open import Agda.Builtin.Reflection using
  (Term; TC; lit; nat; def; var; pi; abs; arg; bindTC; getContext; unify; typeError; strErr)
open import Agda.Builtin.Bool using (Bool; true)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.List using ([]; _∷_)
open import Agda.Builtin.Sigma using (_,_)
open import Agda.Builtin.Unit using (⊤)

record Family (x y : Nat) : Set where
  field get : Nat

macro
  inspect : Term → TC ⊤
  inspect h = bindTC getContext λ where
    (_ ∷ _ ∷ (_ , arg _ (pi _ (abs _ (def (quote Family)
      (arg _ (var 0 []) ∷ arg _ (var %d []) ∷ []))))) ∷ _ ∷ []) →
        unify h (lit (nat 1))
    _ → typeError (strErr "wrong context" ∷ [])

choose : Nat → Bool
choose n = true

module _ (n : Nat) (f : ∀ {m} → Family m n) (x : Nat) where
  sample : Nat → Bool
  %s
|}
          index clauses
      in
      let step = "sample (suc k) = choose inspect"
      and base = "sample zero = true" in
      List.iter
        (fun clauses ->
          accepts ~bare:true (source 1 clauses);
          rejects ~bare:true (source 2 clauses) "wrong context")
        [
          "sample y = choose inspect";
          step ^ "\n  " ^ base;
          base ^ "\n  " ^ step;
        ]);
  it "should read a module parameter in the preceding context" (fun () ->
      let source index =
        Printf.sprintf
          {|{-# OPTIONS --safe #-}
module ContextPrefix where
open import Agda.Builtin.Reflection using
  (Term; TC; lit; nat; def; var; pi; abs; arg; bindTC; getContext; unify; typeError; strErr)
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.List using ([]; _∷_)
open import Agda.Builtin.Sigma using (_,_)
open import Agda.Builtin.Unit using (⊤)

record Family (x y : Nat) : Set where
  field get : Nat

macro
  inspect : Term → TC ⊤
  inspect h = bindTC getContext λ where
    (_ ∷ (_ , arg _ (pi _ (abs _ (def (quote Family)
      (arg _ (var 0 []) ∷ arg _ (var %d []) ∷ []))))) ∷ _ ∷ []) →
        unify h (lit (nat 1))
    _ → typeError (strErr "wrong context" ∷ [])

module _ (n : Nat) (f : ∀ {m} → Family m n) (x : Nat) where
  sample : Nat
  sample = inspect
|}
          index
      in
      accepts ~bare:true (source 1);
      rejects ~bare:true (source 2) "wrong context");
  it "should inspect a product while its carrier awaits unification" (fun () ->
      let source head prefix =
        Printf.sprintf
          {|{-# OPTIONS --safe #-}
module PendingCarrier where
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Unit using (⊤; tt)
open import Agda.Builtin.Equality using (_≡_)
open import Agda.Builtin.List using (_∷_; [])
open import Agda.Builtin.Reflection using
  (Term; TC; pi; abs; def; inferType; quoteTC; unify; bindTC; returnTC; reduce;
   extendContext; strErr; typeError)

check : Term → TC ⊤
check (def (quote %s) _) = returnTC tt
check _ = typeError (strErr "wrong result" ∷ [])

inspect : Term → TC ⊤
inspect (pi a (abs x body)) = %s (bindTC (reduce body) check)
inspect _ = typeError (strErr "missing product" ∷ [])

helper : ∀ {a} {A : Set a} → A → Term → TC ⊤
helper {A = A} f h = bindTC (inferType h) λ _ →
                  bindTC (quoteTC A) λ t →
                  bindTC (reduce t) λ v →
                  bindTC (inspect v) λ _ →
                  bindTC (quoteTC f) λ u → unify h u

macro
  solve : ∀ {a} {A : Set a} → A → Term → TC ⊤
  solve f h = helper f h

test : (hyp : {A : Set} → (x : A) → x ≡ x) → (x : Nat) → x ≡ x
test hyp = solve hyp
|}
          head prefix
      in
      let extend = "extendContext x a" in
      accepts ~bare:true (source "_≡_" extend);
      rejects ~bare:true (source "Nat" extend) "wrong result";
      rejects ~bare:true (source "_≡_" "") "outside its binder");
  it "should expose the receiver of an opened field on reduction" (fun () ->
      let source field prefix inspect =
        Printf.sprintf
          {|{-# OPTIONS --safe #-}
module OpenedField where
open import Agda.Builtin.Reflection using
  (Term; TC; lit; nat; def; arg; bindTC; inferType; reduce; unify; typeError; strErr; quoteTC)
open import Agda.Builtin.Nat using (Nat; _+_)
open import Agda.Builtin.List using (_∷_; [])
open import Agda.Builtin.Unit using (⊤)

record Rel : Set₁ where
  field R : Nat → Nat → Set

module _ (r : Rel) (proof : Rel.R r (1 + 2) 3) where
  open Rel r using (R)

  inspect : Term → Term → TC ⊤
  inspect (def (quote %s)
    (%sarg _ (def (quote _+_) _) ∷ arg _ (lit (nat 3)) ∷ [])) h =
    bindTC (quoteTC proof) (unify h)
  inspect _ _ = typeError (strErr "wrong arguments" ∷ [])

  macro
    solve : Term → TC ⊤
    solve h = bindTC (inferType h) λ t → %s

  test : R (1 + 2) 3
  test = solve
|}
          field prefix inspect
      in
      let direct = "inspect t h"
      and reduce = "bindTC (reduce t) λ v → inspect v h" in
      accepts ~bare:true (source "R" "" direct);
      rejects ~bare:true (source "Rel.R" "_ ∷ " direct) "wrong arguments";
      accepts ~bare:true (source "Rel.R" "_ ∷ " reduce);
      rejects ~bare:true (source "R" "" reduce) "wrong arguments");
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
        unsupported);
  it "should preserve the goal and dependent proof of an operator macro"
    (fun () ->
      let source endpoint result rhs expected =
        Printf.sprintf
          {|
open import Agda.Builtin.Reflection using (Term; TC; bindTC; inferType; unify; arg; def; var; con; lit; nat; typeError; strErr)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using ([]; _∷_)
open import Agda.Builtin.Unit using (⊤)

Family : Nat → Set
Family _ = Nat

inspect : Term → Term → Term → TC ⊤
inspect (def (quote _≡_)
          (_ ∷ _ ∷ arg _ (var 2 []) ∷ arg _ (con (quote suc) (arg _ (var 1 []) ∷ [])) ∷ []))
        (def (quote Family) (arg _ (var 2 []) ∷ [])) hole =
  unify hole (lit (nat 7))
inspect _ _ _ = typeError (strErr "unexpected shape" ∷ [])
macro
  _≈:_ : Term → Term → Term → TC ⊤
  (t ≈: _) h = bindTC (inferType h) λ goal → bindTC (inferType t) λ ty → inspect ty goal h

keep : Nat → Nat
keep x = x

f : ∀ {m n : Nat} → m ≡ suc %s → Family %s
f eq = %s

test : f {1} {0} refl ≡ %d
test = refl
|}
          endpoint result rhs expected
      in
      let direct endpoint result = source endpoint result "eq ≈: zero" 7 in
      accepts ~bare:true (direct "n" "m");
      rejects ~bare:true (direct "n" "n") "unexpected shape";
      rejects ~bare:true (direct "m" "m") "unexpected shape";
      rejects ~bare:true
        (source "n" "m" "keep (eq ≈: zero)" 7)
        "withheld reflection";
      rejects ~bare:true (source "n" "m" "eq ≈: zero" 8) "!=<");
  it "should retain the unreduced endpoints of a named equality" (fun () ->
      let source endpoints =
        Printf.sprintf
          {|
open import Agda.Builtin.Reflection using (Term; TC; bindTC; inferType; unify; arg; def; var; con; lit; nat; typeError; strErr)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using ([]; _∷_)
open import Agda.Builtin.Unit using (⊤)

lhs rhs : Nat
lhs = 1
rhs = suc zero
equal : %s
equal = refl

inspect : Term → Term → TC ⊤
inspect (def (quote _≡_)
          (_ ∷ _ ∷ arg _ (def (quote lhs) []) ∷ arg _ (def (quote rhs) []) ∷ [])) hole =
  unify hole (lit (nat 7))
inspect _ _ = typeError (strErr "unexpected shape" ∷ [])
macro
  read : Term → Term → TC ⊤
  read t h = bindTC (inferType t) λ ty → inspect ty h

test : Nat
test = read equal
law : test ≡ 7
law = refl
|}
          endpoints
      in
      accepts ~bare:true (source "lhs ≡ rhs");
      rejects ~bare:true (source "rhs ≡ lhs") "unexpected shape");
  it "should preserve a checked definition until normalisation is requested"
    (fun () ->
      let source expected normal pattern answer =
        Printf.sprintf
          {|
open import Agda.Builtin.Reflection
open import Agda.Builtin.Nat
open import Agda.Builtin.Unit
open import Agda.Builtin.Bool
open import Agda.Builtin.List
open import Agda.Builtin.Equality
record Bundle : Set where
  constructor pack
  field element : Nat
sample : Bundle
sample = pack 7
macro
  inspect : Term → TC ⊤
  inspect h = bindTC (%s (checkType (def (quote sample) []) (quoteTerm %s))) λ where
    %s → unify h (lit (nat 7))
    _ → typeError []
answer : Nat
answer = inspect
law : answer ≡ %d
law = refl
|}
          normal expected pattern answer
      in
      let direct expected = source expected "" "(def (quote sample) [])" in
      accepts ~bare:true (direct "Bundle" 7);
      accepts ~bare:true
        (source "Bundle" "withNormalisation true"
           "(con (quote pack) (arg _ (lit (nat 7)) ∷ []))" 7);
      rejects ~bare:true (direct "Nat" 7) "Bundle !=< Nat";
      rejects ~bare:true (direct "Bundle" 8) "!=<")
