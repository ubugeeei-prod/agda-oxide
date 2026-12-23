let describe = Test.describe
let accepts, rejects = Source_cases.(accepts, rejects)

let () =
  describe "monadic operands" @@ fun it ->
  it "should keep fixed and caller operands in order across tactic aliases"
    (fun () ->
      let source count =
        let name i = if i = 0 then "relay" else "step" ^ string_of_int i in
        let aliases =
          List.init count (fun i ->
              Printf.sprintf "%s : Nat → Nat → Term → TC ⊤\n%s = %s\n"
                (name (i + 1))
                (name (i + 1))
                (name i))
          |> String.concat ""
        in
        Printf.sprintf
          {|{-# OPTIONS --safe #-}
module AliasChain where
open import Agda.Builtin.Nat using (Nat; _*_; _+_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Reflection using (Term; TC; def; lit; nat; bindTC; quoteTC; unify)
open import Agda.Builtin.Unit using (⊤)
id : Nat → Nat
id n = n
tag : Term → Nat
tag (def (quote id) _) = 1
tag (lit (nat _)) = 2
tag _ = 3
inspect : Nat → Nat → Nat → Term → TC ⊤
inspect x y z h = bindTC (quoteTC x) λ a →
                  bindTC (quoteTC y) λ b →
                  bindTC (quoteTC z) λ c →
                  unify h (lit (nat (tag a * 100 + tag b * 10 + tag c)))
fixed : Nat → Nat → Term → TC ⊤
fixed = inspect (id 4)
relay : Nat → Nat → Term → TC ⊤
relay = fixed
%smacro
  ask : Nat → Term → TC ⊤
  ask = %s 4
answer : Nat
answer = ask (id 4)
|}
          aliases (name count)
      in
      List.iter
        (fun count ->
          let program = source count in
          accepts ~bare:true (program ^ "ok : answer ≡ 121\nok = refl\n");
          rejects ~bare:true (program ^ "bad : answer ≡ 211\nbad = refl\n") "!=")
        [ 0; 5; 6 ]);
  it "should keep the caller's syntax when a tactic drops a fixed argument"
    (fun () ->
      let source =
        {|{-# OPTIONS --safe #-}
module Dropped where
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Reflection using (Term; TC; def; lit; nat; bindTC; quoteTC; unify)
open import Agda.Builtin.Unit using (⊤)
id : Nat → Nat
id n = n
tag : Term → Nat
tag (def (quote id) _) = 1
tag (lit (nat _)) = 2
tag _ = 3
inspect : Nat → Nat → Term → TC ⊤
inspect x y h = bindTC (quoteTC y) λ a → unify h (lit (nat (tag a)))
wrapper : Nat → Nat → Nat → Term → TC ⊤
wrapper x y = inspect y
macro
  ask : Nat → Term → TC ⊤
  ask = wrapper 4 (id 4)
|}
      in
      let program arg expected =
        source
        ^ Printf.sprintf
            "answer : Nat\nanswer = ask %s\nok : answer ≡ %d\nok = refl\n" arg
            expected
      in
      accepts ~bare:true (program "(id 4)" 1);
      accepts ~bare:true (program "4" 2);
      rejects ~bare:true (program "(id 4)" 2) "!=");
  it "should quote the type forwarded to a helper through an implicit argument"
    (fun () ->
      let source name =
        {|{-# OPTIONS --safe #-}
module ForwardedType where
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Unit using (⊤; tt)
open import Agda.Builtin.List using ([]; _∷_)
open import Agda.Builtin.Reflection using
  (Term; TC; def; con; unify; quoteTC; bindTC; typeError; strErr)

Alias : Set
Alias = Nat
inspect : Term → Term → TC ⊤
inspect (def (quote Alias) []) h = unify h (con (quote tt) [])
inspect _ _ = typeError (strErr "wrong name" ∷ [])

helper : {T : Set} → T → Term → TC ⊤
helper {T} x h = bindTC (quoteTC T) λ t → inspect t h

macro
  solve : (T : Set) → T → Term → TC ⊤
  solve T x h = helper x h

test : ⊤
test = solve |}
        ^ name ^ " 4\n"
      in
      accepts ~bare:true (source "Alias");
      rejects ~bare:true (source "Nat") "wrong name");
  it "should retain the domain and result syntax of a constant lambda's type"
    (fun () ->
      let source name =
        Printf.sprintf
          {|{-# OPTIONS --safe #-}
module ConstantType where
open import Agda.Builtin.Nat using (Nat; _+_)
open import Agda.Builtin.Unit using (⊤; tt)
open import Agda.Builtin.List using ([]; _∷_)
open import Agda.Builtin.Equality using (_≡_)
open import Agda.Builtin.Reflection using
  (Term; TC; def; con; arg; abs; pi; unify; quoteTC; reduce; bindTC; typeError; strErr)

inspect : Term → Term → TC ⊤
inspect (pi (arg _ (def (quote ⊤) [])) (abs _ (def (quote _≡_) (_ ∷ _ ∷ arg _ (def (quote _+_) _) ∷ _ ∷ [])))) h =
  unify h (con (quote tt) [])
inspect _ _ = typeError (strErr "wrong product" ∷ [])

macro
  solve : {A : Set} → A → Term → TC ⊤
  solve {A} _ h = bindTC (quoteTC A) λ t → bindTC (reduce t) λ v → inspect v h

Alias : Set
Alias = ⊤

module _ (assumption : 0 + 48 ≡ 42) where
  test : ⊤
  test = solve (λ (_ : %s) → assumption)
|}
          name
      in
      accepts ~bare:true (source "⊤");
      rejects ~bare:true (source "Alias") "wrong product";
      rejects ~bare:true (source "Nat") "wrong product");
  it "should retain the written product of a direct clause argument" (fun () ->
      let source name =
        Printf.sprintf
          {|{-# OPTIONS --safe #-}
module ClauseType where
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Unit using (⊤; tt)
open import Agda.Builtin.List using ([]; _∷_)
open import Agda.Builtin.Equality using (_≡_)
open import Agda.Builtin.Reflection using
  (Term; TC; def; con; arg; abs; pi; unify; quoteTC; reduce; bindTC; typeError; strErr)

inspect : Term → Term → TC ⊤
inspect (pi (arg _ (def (quote ⊤) [])) (abs _ (def (quote _≡_) _))) h =
  unify h (con (quote tt) [])
inspect _ _ = typeError (strErr "wrong product" ∷ [])

macro
  solve : {A : Set} → A → Term → TC ⊤
  solve {A} _ h = bindTC (quoteTC A) λ t → bindTC (reduce t) λ v → inspect v h

Alias : Set
Alias = ⊤
test : (%s → 48 ≡ 42) → ⊤
test hyp = solve hyp
|}
          name
      in
      accepts ~bare:true (source "⊤");
      rejects ~bare:true (source "Alias") "wrong product");
  it "should retain both operands of a partially applied macro alias" (fun () ->
      let source =
        {|
module Alias where
open import Agda.Builtin.Nat
open import Agda.Builtin.List
open import Agda.Builtin.Equality
open import Agda.Builtin.Reflection
open import Agda.Builtin.Unit
id : Nat → Nat
id n = n
tag : Term → Nat
tag (def (quote id) _) = 1
tag (lit (nat _)) = 2
tag _ = 3
inspect : Nat → Nat → Term → TC ⊤
inspect x y h = bindTC (quoteTC x) λ a →
                bindTC (quoteTC y) λ b →
                unify h (lit (nat (tag a * 10 + tag b)))
macro
  ask : Nat → Term → TC ⊤
  ask = inspect (id 4)
  nested : Nat → Term → TC ⊤
  nested x h = inspect (id x) x h
answer : Nat
answer = ask 4
forwarded : Nat
forwarded = nested 4
checked : forwarded ≡ 12
checked = refl
|}
      in
      accepts ~bare:true (source ^ "ok : answer ≡ 12\nok = refl\n");
      rejects ~bare:true (source ^ "wrong : answer ≡ 22\nwrong = refl\n") "!=")
