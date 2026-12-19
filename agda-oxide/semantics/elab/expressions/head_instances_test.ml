let describe = Test.describe
let accepts, rejects = Source_cases.(accepts, rejects)

let () =
  describe "head instances" @@ fun it ->
  it "should use a function target before checking a lambda after an instance"
    (fun () ->
      let options = "{-# OPTIONS --erased-cubical --erasure #-}\n" in
      let source instance argument =
        Printf.sprintf
          {|
open import Agda.Builtin.Bool
open import Agda.Builtin.Cubical.Path
record T : Set where
  constructor witness
%s
postulate
  use : ∀ {A : Set} → ⦃ T ⦄ → ({x y : A} → x ≡ y → Bool) → A → Bool
test : ({b : Bool} → Bool) → Bool
test = use λ {x} {y} p → x {b = %s}
|}
          instance argument
      in
      let ready = "instance\n  ready : T\n  ready = witness" in
      accepts ~bare:true ~options (source ready "true");
      rejects ~bare:true ~options
        (source ready "λ z → z")
        "a lambda cannot have the type Bool";
      rejects ~bare:true ~options (source "" "true") "No instance of type T");
  it "should use the record target to check a path in a pattern lambda"
    (fun () ->
      let options = "{-# OPTIONS --erased-cubical #-}\n" in
      let source application point =
        {|
open import Agda.Builtin.Bool
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Sigma
open import Agda.Primitive.Cubical
record Box (A : Set) : Set where
  field value : A → Bool
record Class : Set where
  constructor witness
instance
  here : Class
  here = witness
postulate
  wrap : {A : Set} → ⦃ Class ⦄ → Bool → (I → A → Bool) → Box A
  _$_ : {A B : Set} → ⦃ Class ⦄ → (A → B) → A → B
  ident : {A : Set} → Box A → Box A
test : Box (Σ Bool (λ x → x ≡ x))
test = |}
        ^ application ^ "wrap true (λ i (x , q) → q " ^ point ^ ")\n"
      in
      List.iter
        (fun prefix ->
          accepts ~bare:true ~options (source prefix "i");
          rejects ~bare:true ~options (source prefix "true") "Bool !=< I")
        [ ""; "ident $ " ]);
  it "should infer the path relation before checking the left proof macro"
    (fun () ->
      let options = "{-# OPTIONS --erased-cubical --erasure #-}\n" in
      let source b =
        {|
open import Agda.Builtin.Bool
open import Agda.Builtin.List
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Reflection
open import Agda.Builtin.Unit
record Comp (P Q R : Bool → Bool → Set) : Set where
  field comp : ∀ {x y z} → P x y → Q y z → R x z
open Comp ⦃ ... ⦄
postulate
  join : Comp _≡_ _≡_ _≡_
instance
  paths : Comp _≡_ _≡_ _≡_
  paths = join
done : (x : Bool) → x ≡ x
done x i = x
macro
  inspect : Bool → Term → TC ⊤
  inspect b h = bindTC (inferType h) λ where
    (def _ (_ ∷ _ ∷ _ ∷ _ ∷ [])) → bindTC (quoteTC (done b)) (unify h)
    (meta m _) → blockOnMeta m
    _ → typeError []
goal : true ≡ true
goal = comp (inspect |}
        ^ b ^ ") (done true)\n"
      in
      accepts ~bare:true ~options (source "true");
      rejects ~bare:true ~options (source "false") "false false !=<")
