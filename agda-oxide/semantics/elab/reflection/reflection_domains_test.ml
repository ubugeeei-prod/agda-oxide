let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it "should keep the arguments of a projected relation on a module parameter"
    (fun () ->
      let source inspect lhs =
        Printf.sprintf
          {|{-# OPTIONS --safe #-}
module AppliedField where
open import Agda.Builtin.Reflection using
  (Term; TC; lit; nat; def; arg; bindTC; inferType; reduce; unify; typeError; strErr; quoteTC)
open import Agda.Builtin.Nat using (Nat; _+_)
open import Agda.Builtin.List using (_∷_; [])
open import Agda.Builtin.Unit using (⊤)

record Rel : Set₁ where
  field R : Nat → Nat → Set

module _ (r : Rel) (proof : Rel.R r (1 + 2) 3) where
  inspect : Term → Term → TC ⊤
  inspect (def (quote Rel.R)
    (_ ∷ arg _ (def (quote _+_) _) ∷ arg _ (lit (nat 3)) ∷ [])) h =
    bindTC (quoteTC proof) (unify h)
  inspect _ _ = typeError (strErr "wrong arguments" ∷ [])

  macro
    solve : Term → TC ⊤
    solve h = bindTC (inferType h) λ t → %s

  test : Rel.R r %s 3
  test = solve
|}
          inspect lhs
      in
      List.iter
        (fun inspect ->
          accepts ~bare:true (source inspect "(1 + 2)");
          rejects ~bare:true (source inspect "3") "wrong arguments")
        [ "inspect t h"; "bindTC (reduce t) λ v → inspect v h" ]);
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
      rejects ~bare:true (source changed "_≡_") "outside its binder");
  it
    "should retain constructor endpoints through inference and weak head \
     reduction" (fun () ->
      let source ?(finish = "g") reduce tag =
        Printf.sprintf
          {|{-# OPTIONS --safe #-}
module OpenCarrier where
open import Agda.Builtin.Unit using (⊤; tt)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using ([]; _∷_)
open import Agda.Builtin.Reflection using
  (Term; TC; def; con; arg; checkType; unknown; unify; inferType; reduce;
   bindTC; typeError; strErr)

data Choice (A : Set) : Set where
  left : A → Choice A
  right : ⊤ → Choice A

inspect : Term → Term → TC ⊤
inspect (def (quote _≡_) (_ ∷ _ ∷ arg _ (con (quote right) _) ∷ arg _ (con (quote %s) _) ∷ [])) g =
  unify g (con (quote refl) [])
inspect _ _ = typeError (strErr "wrong sides" ∷ [])

endpoints : Term → Term
endpoints (def (quote _≡_) (_ ∷ _ ∷ x ∷ y ∷ [])) = def (quote _≡_) (x ∷ y ∷ [])
endpoints _ = unknown

macro
  solve : Term → TC ⊤
  solve h = bindTC (inferType h) λ t →
            bindTC (checkType unknown (endpoints t)) λ g →
            bindTC (inferType g) λ %s
            bindTC (inspect d g) λ _ →
            unify h %s

test : right {⊤} tt ≡ right tt
test = solve
|}
          tag reduce finish
      in
      List.iter
        (fun reduce ->
          accepts ~bare:true (source reduce "right");
          rejects ~bare:true (source reduce "left") "wrong sides";
          rejects ~bare:true
            (source ~finish:"(con (quote refl) [])" reduce "right")
            "unsolved metavariable")
        [ "d →"; "t → bindTC (reduce t) λ d →" ]);
  it "should retain the endpoints of a fresh equality with an inferred universe"
    (fun () ->
      let source left =
        Printf.sprintf
          {|{-# OPTIONS --safe #-}
module test where
open import Agda.Builtin.Nat using (Nat; _+_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Unit using (⊤)
open import Agda.Builtin.List using ([]; _∷_)
open import Agda.Builtin.Reflection using
  (Term; TC; def; con; arg; var; checkType; unknown; unify; inferType; reduce;
   bindTC; typeError; strErr)

inspect : Term → Term → TC ⊤
inspect (def (quote _≡_)
        (_ ∷ _ ∷ arg _ (def (quote _+_) (_ ∷ arg _ (var 0 []) ∷ []))
           ∷ arg _ (var 0 []) ∷ [])) h =
  unify h (con (quote refl) [])
inspect _ _ = typeError (strErr "wrong endpoints" ∷ [])

endpoints : Term → Term
endpoints (def (quote _≡_) (_ ∷ _ ∷ left ∷ right ∷ [])) =
  def (quote _≡_) (left ∷ right ∷ [])
endpoints _ = unknown

macro
  solve : Term → TC ⊤
  solve h = bindTC (inferType h) λ t →
            bindTC (checkType unknown (endpoints t)) λ g →
            bindTC (inferType g) λ d →
            bindTC (reduce d) λ v →
            bindTC (inspect v g) λ _ →
            unify h g

module _ (x : Nat) where
  test : %s ≡ x
  test = solve

|}
          left
      in
      accepts ~bare:true (source "0 + x");
      rejects ~bare:true (source "x") "wrong endpoints";
      rejects ~bare:true (source "1 + x") "!=<");
  it "should preserve the written equality over a module parameter" (fun () ->
      let source goal =
        Printf.sprintf
          {|{-# OPTIONS --safe #-}
module test where
open import Agda.Builtin.Nat using (Nat; _+_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Unit using (⊤)
open import Agda.Builtin.List using ([]; _∷_)
open import Agda.Builtin.Reflection using
  (Term; TC; def; con; arg; var; unify; inferType; reduce; bindTC; typeError; strErr)

inspect : Term → Term → TC ⊤
inspect (def (quote _≡_)
        (_ ∷ _ ∷ arg _ (def (quote _+_) (_ ∷ arg _ (var 0 []) ∷ []))
           ∷ arg _ (var 0 []) ∷ [])) h =
  unify h (con (quote refl) [])
inspect _ _ = typeError (strErr "wrong endpoints" ∷ [])

macro
  solve : Term → TC ⊤
  solve h = bindTC (inferType h) λ t → bindTC (reduce t) λ v → inspect v h

module _ (x : Nat) where
  %s
|}
          goal
      in
      let parameter left =
        source (Printf.sprintf "test : %s ≡ x\n  test = solve" left)
      in
      let argument left =
        source
          (Printf.sprintf "test : ∀ (y : Nat) → %s ≡ y\n  test y = solve" left)
      in
      accepts ~bare:true (parameter "0 + x");
      rejects ~bare:true (parameter "x") "wrong endpoints";
      rejects ~bare:true (parameter "1 + x") "!=<";
      accepts ~bare:true (argument "0 + y");
      rejects ~bare:true (argument "y") "wrong endpoints";
      rejects ~bare:true (argument "1 + y") "!=<");
  it "should reflect a direct function domain for inferType and getContext"
    (fun () ->
      let source argument outer =
        Printf.sprintf
          {|
open import Agda.Builtin.Nat using (Nat; _+_)
open import Agda.Builtin.Bool using (Bool)
open import Agda.Builtin.List using ([]; _∷_)
open import Agda.Builtin.Unit using (⊤)
open import Agda.Builtin.Sigma using (_,_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Reflection

macro
  inspect : Term → Term → TC ⊤
  inspect t h = bindTC (inferType t) λ where
    (pi (arg _ (def (quote %s) [])) (abs _ (def (quote Nat) []))) →
      bindTC getContext λ where
        ((_ , arg _ (def (quote %s) [])) ∷
         (_ , arg _ (pi (arg _ (def (quote Bool) [])) (abs _ (def (quote Nat) [])))) ∷ []) →
           unify h (lit (nat 1))
        _ → typeError (strErr "wrong context" ∷ [])
    _ → typeError (strErr "wrong variable" ∷ [])

sample : (Bool → Nat) → Bool → Nat
sample f b = inspect f
|}
          argument outer
      in
      accepts ~bare:true (source "Bool" "Bool");
      rejects ~bare:true (source "Nat" "Bool") "wrong variable";
      rejects ~bare:true (source "Bool" "Nat") "wrong context");
  it "should infer the sorts and results of closed reflected expressions"
    (fun () ->
      accepts ~bare:true
        {|
open import Agda.Builtin.Nat using (Nat; _+_)
open import Agda.Builtin.Bool using (Bool; true)
open import Agda.Builtin.List using ([]; _∷_)
open import Agda.Builtin.Unit using (⊤)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Reflection

macro
  inspect : Term → TC ⊤
  inspect h = bindTC (inferType (quoteTerm (Bool → Nat))) λ where
    (agda-sort (lit 0)) → bindTC (inferType (def (quote Bool) [])) λ where
      (agda-sort (lit 0)) → bindTC (inferType (con (quote true) [])) λ where
        (def (quote Bool) []) → bindTC (inferType (quoteTerm (1 + 1))) λ where
          (def (quote Nat) []) → unify h (lit (nat 1))
          _ → typeError (strErr "wrong application" ∷ [])
        _ → typeError (strErr "wrong constructor" ∷ [])
      _ → typeError (strErr "wrong data sort" ∷ [])
    _ → typeError (strErr "wrong function sort" ∷ [])

sample : Nat
sample = inspect
witness : sample ≡ 1
witness = refl
|});
  it "should shift the arguments of a dependent product under its binder"
    (fun () ->
      let source index =
        Printf.sprintf
          {|
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.List using ([]; _∷_)
open import Agda.Builtin.Unit using (⊤)
open import Agda.Builtin.Reflection
  using (Term; TC; bindTC; inferType; pi; arg; abs; def; var; unify; typeError; strErr)
open import Agda.Builtin.Equality using (_≡_; refl)

data Key (i : Nat) : Set where
  key : Key i

identity : (A : Set) → A → A
identity A a = a

macro
  inspect : Term → Term → TC ⊤
  inspect t h = bindTC (inferType h) λ where
    (pi (arg _ (def (quote Key) (arg _ (var 0 []) ∷ []))) _) →
      bindTC (inferType t) λ where
        (pi (arg _ (def (quote Key) (arg _ (var 0 []) ∷ [])))
            (abs _ (def (quote Key) (arg _ (var %d []) ∷ [])))) → unify h t
        _ → typeError (strErr "wrong tail" ∷ [])
    _ → typeError (strErr "wrong goal" ∷ [])

module Example (k : Nat) where
  test : (i : Nat) → Key i → Key i
  test i = inspect (identity (Key i))
  law : test k key ≡ key
  law = refl
|}
          index
      in
      accepts ~bare:true (source 1);
      rejects ~bare:true (source 0) "wrong tail");
  it "should expose an unsplit projection clause with its module parameter"
    (fun () ->
      let source field =
        Printf.sprintf
          {|
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.List using ([]; _∷_)
open import Agda.Builtin.Unit using (⊤)
open import Agda.Builtin.Reflection
open import Agda.Builtin.Sigma using (_,_)
open import Agda.Builtin.Equality using (_≡_; refl)

record Record : Set where
  field value other : Nat
  read = value

macro
  inspectField : Term → TC ⊤
  inspectField h = bindTC (getDefinition (quote Record.read)) λ where
    (function (clause ((_ , arg _ (def (quote Record) [])) ∷ [])
                      (arg _ (var 0) ∷ [])
                      (def (quote Record.%s) (arg _ (var 0 []) ∷ [])) ∷ [])) →
       unify h (lit (nat 1))
    _ → typeError (strErr "wrong clause" ∷ [])

observed : Nat
observed = inspectField

clause-witness : observed ≡ 1
clause-witness = refl
|}
          field
      in
      accepts ~bare:true (source "value");
      rejects ~bare:true (source "other") "wrong clause")
