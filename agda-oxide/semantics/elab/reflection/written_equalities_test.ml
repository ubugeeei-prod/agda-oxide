let describe = Test.describe
let accepts, rejects = Source_cases.(accepts, rejects)

let () =
  describe "written equalities" @@ fun it ->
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
  it "should expose a module argument only after reducing an equality"
    (fun () ->
      let source argument inspect =
        Printf.sprintf
          {|{-# OPTIONS --safe #-}
module AppliedMark where
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (_∷_; [])
open import Agda.Builtin.Unit using (⊤)
open import Agda.Builtin.Reflection using
  (Term; TC; lit; nat; def; con; arg; bindTC; inferType; reduce; unify; typeError; strErr)

module M (p : Nat) where
  mark : Nat → Nat
  mark x = x
  {-# NOINLINE mark #-}

  inspect : Term → Term → TC ⊤
  inspect (def (quote _≡_)
            (_ ∷ _ ∷ arg _ (def (quote mark)
              (arg _ (lit (nat 1)) ∷ arg _ (lit (nat 3)) ∷ [])) ∷ _ ∷ [])) h =
    unify h (con (quote refl) [])
  inspect _ _ = typeError (strErr "missing mark" ∷ [])

  macro
    solve : Term → TC ⊤
    solve h = bindTC (inferType h) λ t → %s

module P = M 0
module Q = M %s
test : Q.mark 3 ≡ 3
test = P.solve
|}
          inspect argument
      in
      let reduce = "bindTC (reduce t) λ d → inspect d h" in
      accepts ~bare:true (source "1" reduce);
      rejects ~bare:true (source "2" reduce) "missing mark";
      rejects ~bare:true (source "1" "inspect t h") "missing mark");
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
      rejects ~bare:true (source "1 + x") "!=<")
