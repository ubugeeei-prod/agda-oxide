let accepts, rejects = Source_cases.(accepts, rejects)
let polymorphism = Metas_inferred_levels_test.polymorphism

let register it =
  it "should check an inferred partial element on its declared face" (fun () ->
      let options = "{-# OPTIONS --safe --erased-cubical #-}\n" in
      let source face endpoint index =
        Printf.sprintf
          {|open import Agda.Primitive.Cubical using (I; i0; i1; Partial; itIsOne; primINeg)
open import Agda.Builtin.Cubical.Sub using (Sub)
test : (A : I → Set) (i : I) (p : Partial %s (A i))
     → (f : (q : Partial %s (A %s)) → Sub (A %s) %s q)
     → Sub (A %s) %s (λ { (i = %s) → p itIsOne })
test A i p f = f _
|}
          face face index index face index face endpoint
      in
      accepts ~bare:true ~options (source "i" "i1" "i1");
      accepts ~bare:true ~options (source "(primINeg i)" "i0" "i0");
      rejects ~bare:true ~options (source "i" "i1" "i0") "A i1 !=< A i0";
      rejects ~bare:true ~options
        (source "(primINeg i)" "i0" "i1")
        "A i0 !=< A i1");
  it "should ensure that universe levels follow from the types of solutions"
    (fun () ->
      accepts
        {|
open import Agda.Primitive using (Level; lsuc; _⊔_)
id : ∀ {a} {A : Set a} → A → A
id x = x
a : ℕ
a = id 1
b : Set₁
b = id Set
c : Set₂
c = id (id Set₁)
pair : ∀ {a b} (A : Set a) (B : Set b) → Set (a ⊔ b)
pair A B = A → B
d : Set₁
d = pair ℕ Set
|});
  it "should ensure that a function-valued solution determines universe levels"
    (fun () ->
      (* The family of [_$_] is solved by [λ x → B x]. Its level is read under
     the binder, since a function has no type to read off. *)
      accepts
        (polymorphism
       ^ {|
flip : ∀ {a b c} {A : Set a} {B : Set b} {C : A → B → Set c} →
       ((x : A) (y : B) → C x y) → ((y : B) (x : A) → C x y)
flip f = λ y x → f x y
infixr -1 _$_
_$_ : ∀ {a b} {A : Set a} {B : A → Set b} →
      ((x : A) → B x) → ((x : A) → B x)
f $ x = f x
_|>_ : ∀ {a b} {A : Set a} {B : A → Set b} → (x : A) → (∀ x → B x) → B x
_|>_ = flip _$_
three : (2 |> suc) ≡ 3
three = refl
|}
        ))
