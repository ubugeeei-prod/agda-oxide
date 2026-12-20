let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it "should use the reversed subject to select an operator section" (fun () ->
      let options = "{-# OPTIONS --safe --erased-cubical #-}\n" in
      let prelude =
        {|open import Agda.Builtin.Bool using (Bool; true; false)
record Iso (A B : Set) : Set where
  constructor iso
  field to : A → B
        from : B → A
record Dual (R S : Set → Set → Set) : Set₁ where
  no-eta-equality
  field _⁻¹ : {A B : Set} → R A B → S B A
open Dual ⦃ ... ⦄ using (_⁻¹)
Action : Bool → Set → Set → Set
Action true A B = A → B
Action false A B = B
record Act (m : Bool) (F A B : Set) : Set₁ where
  no-eta-equality
  field _$_ : F → Action m A B
open Act ⦃ ... ⦄ using (_$_)
instance
  reverse : Dual Iso Iso
  reverse ._⁻¹ (iso f g) = iso g f
  constant : Act false Bool Bool Bool
  constant ._$_ b = b
|}
      in
      let source points domain =
        prelude ^ points ^ "test : {A B : Set} → Iso A B → " ^ domain
        ^ " → A\ntest e = (e ⁻¹) $_\n"
      in
      let point =
        {|  point : {A B : Set} → Act true (Iso A B) A B
  point ._$_ f = Iso.to f
|}
      in
      let composed input extra =
        prelude ^ point ^ extra
        ^ {|
infixr 3 _∘_
_∘_ : {A : Set} {B : A → Set} {C : (a : A) → B a → Set} →
        ({a : A} (b : B a) → C a b) → (f : (a : A) → B a) → (a : A) → C a (f a)
(f ∘ g) a = f (g a)
id : ∀ {A : Set} → A → A
id a = a
data Box (X : Set) : Set where
  box : X → Box X
test : {A B : Set} → Iso A (Box |}
        ^ input ^ {|) → B → A
test e = ((e ⁻¹) $_) ∘ box ∘ id
|}
      in
      accepts ~bare:true ~options (composed "B" "");
      rejects ~bare:true ~options (composed "A" "") "No instance of type";
      rejects ~bare:true ~options
        (composed "B" "  also : Dual Iso Iso\n  also ._⁻¹ (iso f g) = iso g f\n")
        "is not a function type";
      accepts ~bare:true ~options (source point "B");
      rejects ~bare:true ~options (source point "A") "A !=< B";
      rejects ~bare:true ~options (source "" "B") "Bool is not a function type";
      rejects ~bare:true ~options
        (source
           (point
          ^ {|  other : {A B : Set} → Act true (Iso A B) A B
  other ._$_ f = Iso.to f
|}
           )
           "B")
        "candidates point, other")
