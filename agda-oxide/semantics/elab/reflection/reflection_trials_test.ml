let accepts, rejects = Source_cases.(accepts, rejects)

let reversal =
  {|
open import Agda.Builtin.Bool
open import Agda.Builtin.Reflection
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.List
open import Agda.Builtin.Unit
record Sym (R : Bool → Bool → Set) : Set where
  field reverse : ∀ {x y} → R x y → R y x
open Sym ⦃ ... ⦄
instance
  paths : Sym _≡_
  paths = record { reverse = rev } where
    postulate rev : ∀ {x y : Bool} → x ≡ y → y ≡ x
  other : Sym (λ _ _ → Bool)
  other = record { reverse = λ b → b }
|}

let register it =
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
  it "should use the result path to check a reflected reversal argument"
    (fun () ->
      let options = "{-# OPTIONS --erased-cubical --erasure #-}\n" in
      let source endpoint =
        reversal
        ^ {|
macro
  inspect : Term → TC ⊤
  inspect h = unify h (def (quote reverse)
    (arg (arg-info visible (modality relevant quantity-ω))
         (lam visible (abs "i" (con (quote true) []))) ∷ []))
goal : true ≡ |}
        ^ endpoint ^ {|
goal = inspect
|}
      in
      accepts ~bare:true ~options (source "true");
      rejects ~bare:true ~options (source "false") "true != false");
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
