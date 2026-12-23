let describe = Test.describe
let accepts, rejects = Source_cases.(accepts, rejects)

let () =
  describe "clause types" @@ fun it ->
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
      rejects ~bare:true (argument "1 + y") "!=<")
