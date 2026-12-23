let accepts, rejects = Source_cases.(accepts, rejects)
let reversal = Metaprograms_sources_test.reversal

let register it =
  it "should keep section variables fixed in a compatibility test" (fun () ->
      let source commit =
        Printf.sprintf
          {|
module test where
open import Agda.Builtin.Reflection
open import Agda.Builtin.Bool
open import Agda.Builtin.List
open import Agda.Builtin.Nat
open import Agda.Builtin.Unit
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
module Outer (A : Set) (B : Set) where
  data F : Nat → Set where
    here : ∀ {n} → F (suc n)
  vis : Term → Arg Term
  vis = arg (arg-info visible (modality relevant quantity-ω))
  index : Term → Term
  index t = def (quote F) (vis t ∷ [])
  left right : Term
  left = index unknown
  right = left
  answer : Bool
  answer = unquote λ h → bindTC (runSpeculative
      (catchTC (bindTC (unify left right) λ _ → returnTC (true , %s))
               (returnTC (false , false)))) λ where
      true → unify h (con (quote true) [])
      false → unify h (con (quote false) [])
  law : answer ≡ true
  law = refl
|}
          commit
      in
      accepts ~bare:true (source "false");
      rejects ~bare:true (source "true")
        "runSpeculative with pending obligations");
  it "should publish a direct declaration only in the successful alternative"
    (fun () ->
      let source first fallback declaration expected =
        Metaprograms_sources_test.generating
        ^ Printf.sprintf
            {|
setup : Name → TC ⊤
setup n = bindTC (catchTC (declareDef (vArg n) %s) (%s)) λ _ →
  defineFun n (clause [] [] (lit (nat 1)) ∷ [])
%s answer = setup answer
ok : answer ≡ %d
ok = refl
|}
            first fallback declaration expected
      in
      let fresh = "unquoteDecl" and known = "answer : ℕ\nunquoteDef" in
      accepts (source "natT" "typeError []" fresh 1);
      accepts (source "natT" "returnTC tt" known 1);
      accepts (source "(lit (nat 1))" "declareDef (vArg n) natT" fresh 1);
      rejects
        (source "(lit (nat 1))" "returnTC tt" fresh 1)
        "Missing declaration for answer";
      rejects (source "natT" "typeError []" fresh 2) "!=<");
  it "should check both endpoints through an overloaded application wrapper"
    (fun () ->
      let options = "{-# OPTIONS --erased-cubical --erasure #-}\n" in
      let source endpoint pattern =
        reversal
        ^ {|
open import Agda.Builtin.Sigma
Π : Bool → (A : Set) → (A → Set) → Set
Π true A B = (x : A) → B x
Π false A B = Bool
record App (F A : Set) (B : Σ F (λ _ → A) → Set) : Set where
  field run : (f : F) → Π true A (λ x → B (f , x))
open App ⦃ ... ⦄
instance
  apply : ∀ {A B : Set} → App (A → B) A (λ _ → B)
  apply .run f x = f x
  special : App (Bool → Bool) Bool (λ _ → Bool)
  special .run f x = f x
mark : Bool → Bool
mark x = x
{-# NOINLINE mark #-}
macro
  inspect : Term → TC ⊤
  inspect h = bindTC (inferType h) λ where
    (def _ (_ ∷ _ ∷ arg _ (|}
        ^ pattern
        ^ {|) ∷ _ ∷ [])) →
      unify h (lam visible (abs "i" (con (quote true) [])))
    (meta m _) → blockOnMeta m
    _ → typeError (strErr "lost endpoint" ∷ [])
goal : |}
        ^ endpoint ^ {| ≡ mark true
goal = run reverse inspect
|}
      in
      let written = "def (quote mark) _" in
      accepts ~bare:true ~options (source "true" written);
      rejects ~bare:true ~options (source "false" written) "true != false";
      rejects ~bare:true ~options
        (source "true" "con (quote true) _")
        "lost endpoint");
  it "should preserve a product when reducing a reflected clause goal"
    (fun () ->
      let options = "{-# OPTIONS --erased-cubical --erasure #-}\n" in
      let source result =
        {|
open import Agda.Builtin.Bool
open import Agda.Builtin.Reflection
open import Agda.Builtin.Unit
open import Agda.Builtin.List
mark : Bool → Bool
mark b = b
macro
  inspect : Term → TC ⊤
  inspect h = bindTC (inferType h) λ t → bindTC (reduce t) λ where
    (pi (arg _ (def (quote Bool) [])) (abs _ (def (quote Bool) []))) →
      unify h (def (quote mark) [])
    _ → typeError (strErr "wrong product" ∷ [])
test : Bool → |}
        ^ result ^ "\ntest = inspect\n"
      in
      accepts ~bare:true ~options (source "Bool");
      rejects ~bare:true ~options (source "⊤") "wrong product");
  it "should preserve an endpoint definition when reducing a path goal"
    (fun () ->
      let options = "{-# OPTIONS --erased-cubical --erasure #-}\n" in
      let source endpoint =
        {|
open import Agda.Builtin.Bool
open import Agda.Builtin.Reflection
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.List
open import Agda.Builtin.Unit
mark : Bool → Bool
mark b = b
{-# NOINLINE mark #-}
macro
  inspect : Term → TC ⊤
  inspect h = bindTC (inferType h) λ t → bindTC (reduce t) λ where
    (def (quote PathP) (_ ∷ _ ∷ arg _ (def (quote mark) _) ∷ _ ∷ [])) →
      unify h (lam visible (abs "i" (con (quote true) [])))
    _ → typeError []
goal : mark true ≡ |}
        ^ endpoint ^ {|
goal = inspect
|}
      in
      accepts ~bare:true ~options (source "true");
      rejects ~bare:true ~options (source "false") "true != false");
  it "should expose the path goal under an unchanged module telescope"
    (fun () ->
      let options = "{-# OPTIONS --erased-cubical --erasure #-}\n" in
      let source goal =
        {|
open import Agda.Builtin.Bool
open import Agda.Builtin.Reflection
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.List
open import Agda.Builtin.Unit
macro
  inspect : Term → TC ⊤
  inspect h = bindTC (inferType h) λ where
    (def _ (_ ∷ _ ∷ arg _ x ∷ _ ∷ [])) →
      unify h (lam visible (abs "i" (var 1 [])))
    _ → typeError []
module _ (x : Bool) where
|}
        ^ goal ^ "\n"
      in
      accepts ~bare:true ~options (source "  proof : x ≡ x\n  proof = inspect");
      accepts ~bare:true ~options
        (source "  proof : (y : Bool) → y ≡ y\n  proof y = inspect");
      rejects ~bare:true ~options
        (source "  proof : (y : Bool) → x ≡ y\n  proof y = inspect")
        "y != x")
