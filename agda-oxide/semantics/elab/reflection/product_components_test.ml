let describe = Test.describe
let accepts, rejects = Source_cases.(accepts, rejects)

let () =
  describe "product components" @@ fun it ->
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
  it "should inspect a product before unification determines its family"
    (fun () ->
      let source prefix head =
        Printf.sprintf
          {|{-# OPTIONS --safe #-}
module PendingApplication where
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Unit using (⊤; tt)
open import Agda.Builtin.List using (_∷_; [])
open import Agda.Builtin.Reflection using
  (Term; TC; pi; abs; arg; arg-info; visible; modality; relevant; quantity-ω; def; inferType; quoteTC; unify; bindTC; returnTC; reduce;
   extendContext; strErr; typeError)

data Witness (P : Nat → Set) (x : Nat) (y : P x) : Set where
  ok : Witness P x y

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

test : (hyp : {P : Nat → Set} {x : Nat} → (y : P x) → Witness P x y) →
       (P : Nat → Set) → (y : P 0) → Witness P 0 y
test hyp P = solve hyp
|}
          head prefix
      in
      let same = "extendContext x a" in
      let changed =
        "extendContext x (arg (arg-info visible (modality relevant \
         quantity-ω)) (def (quote ⊤) []))"
      in
      accepts ~bare:true (source same "Witness");
      rejects ~bare:true (source same "Nat") "wrong result";
      rejects ~bare:true (source "" "Witness") "outside its binder";
      rejects ~bare:true (source changed "Witness") "outside its binder");
  it "should scope each binder of a family over a pending carrier" (fun () ->
      let source prefix head =
        Printf.sprintf
          {|{-# OPTIONS --safe #-}
module PendingFamily where
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Unit using (⊤; tt)
open import Agda.Builtin.Equality using (_≡_)
open import Agda.Builtin.List using (_∷_; [])
open import Agda.Builtin.Reflection using
  (Term; TC; pi; abs; arg; arg-info; visible; modality; relevant; quantity-ω; def; inferType; quoteTC; unify; bindTC; returnTC; reduce;
   extendContext; strErr; typeError)

check : Term → TC ⊤
check (def (quote %s) _) = returnTC tt
check _ = typeError (strErr "wrong result" ∷ [])

inner : Term → TC ⊤
inner (pi a (abs x body)) = %s (bindTC (reduce body) check)
inner _ = typeError (strErr "missing inner product" ∷ [])

inspect : Term → TC ⊤
inspect (pi a (abs x body)) = extendContext x a (bindTC (reduce body) inner)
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

test : (hyp : {A : Set} {x : A} → (P : A → Set) → (y : P x) → y ≡ y) →
       (P : Nat → Set) → (y : P 0) → y ≡ y
test hyp = solve hyp
|}
          head prefix
      in
      let same = "extendContext x a" in
      let changed =
        "extendContext x (arg (arg-info visible (modality relevant \
         quantity-ω)) (def (quote ⊤) []))"
      in
      accepts ~bare:true (source same "_≡_");
      rejects ~bare:true (source same "Nat") "wrong result";
      rejects ~bare:true (source "" "_≡_") "outside its binder";
      rejects ~bare:true (source changed "_≡_") "outside its binder");
  it "should scope the reduced result of a product quoted after inference"
    (fun () ->
      let source prefix head =
        Printf.sprintf
          {|{-# OPTIONS --safe #-}
module ForwardedProduct where
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Unit using (⊤; tt)
open import Agda.Builtin.Equality using (_≡_)
open import Agda.Builtin.List using (_∷_; [])
open import Agda.Builtin.Reflection using
  (Term; TC; pi; abs; arg; arg-info; visible; modality; relevant; quantity-ω; def; inferType; quoteTC; unify; bindTC; returnTC; reduce;
   extendContext; strErr; typeError)

check : Term → TC ⊤
check (def (quote %s) _) = returnTC tt
check _ = typeError (strErr "wrong result" ∷ [])

inspect : Term → TC ⊤
inspect (pi a (abs x body)) = %s (bindTC (reduce body) check)
inspect _ = typeError (strErr "missing product" ∷ [])

helper : {A : Set} → A → Term → TC ⊤
helper {A} f h = bindTC (inferType h) λ _ →
                  bindTC (quoteTC A) λ t →
                  bindTC (reduce t) λ v →
                  bindTC (inspect v) λ _ →
                  bindTC (quoteTC f) λ u → unify h u

macro
  solve : {A : Set} → A → Term → TC ⊤
  solve f h = helper f h

test : ((n : Nat) → n ≡ n) → (n : Nat) → n ≡ n
test f = solve f
|}
          head prefix
      in
      let same = "extendContext x a" in
      let changed =
        "extendContext x (arg (arg-info visible (modality relevant \
         quantity-ω)) (def (quote ⊤) []))"
      in
      accepts ~bare:true (source same "_≡_");
      rejects ~bare:true (source same "Nat") "wrong result";
      rejects ~bare:true (source "" "_≡_") "outside its binder";
      rejects ~bare:true (source changed "_≡_") "outside its binder");
  it "should replay an open product body only under its checked binder"
    (fun () ->
      let source prefix head =
        Printf.sprintf
          {|{-# OPTIONS --safe #-}
module OpenProduct where
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Unit using (⊤; tt)
open import Agda.Builtin.Equality using (_≡_)
open import Agda.Builtin.List using (_∷_; [])
open import Agda.Builtin.Reflection using
  (Term; TC; pi; abs; arg; arg-info; visible; modality; relevant; quantity-ω; def; quoteTC; unify; bindTC; returnTC; reduce;
   extendContext; strErr; typeError)

check : Term → TC ⊤
check (def (quote %s) _) = returnTC tt
check _ = typeError (strErr "wrong result" ∷ [])

inspect : Term → TC ⊤
inspect (pi a (abs x body)) = %s (bindTC (reduce body) check)
inspect _ = typeError (strErr "missing product" ∷ [])

macro
  solve : {A : Set} → A → Term → TC ⊤
  solve {A} f h = bindTC (quoteTC A) λ t →
                  bindTC (reduce t) λ v →
                  bindTC (inspect v) λ _ →
                  bindTC (quoteTC f) λ u → unify h u

test : (P : Nat → Set) (hyp : {x : Nat} → ⊤ → (y : P x) → y ≡ y) →
       (y : P 0) → y ≡ y
test P hyp = solve (hyp tt)
|}
          head prefix
      in
      let same = "extendContext x a" in
      let changed =
        "extendContext x (arg (arg-info visible (modality relevant \
         quantity-ω)) (def (quote Nat) []))"
      in
      accepts ~bare:true (source same "_≡_");
      rejects ~bare:true (source same "Nat") "wrong result";
      rejects ~bare:true (source "" "_≡_") "outside its binder";
      rejects ~bare:true (source changed "_≡_") "outside its binder")
