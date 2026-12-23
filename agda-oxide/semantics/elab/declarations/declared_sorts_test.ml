let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it "should generalize fully typed functions under fatal warnings" (fun () ->
      let options =
        "{-# OPTIONS --erased-cubical -Werror -WnoUnsupportedIndexedMatch #-}\n"
      in
      let imports =
        "open import Agda.Primitive using (Level)\n\
         open import Agda.Primitive.Cubical using (I; i0)\n"
      in
      accepts ~bare:true ~options
        (imports
       ^ {|
private variable
  ℓ : I → Level
  F : (A : Set) → A → A
  u v : Level
  X : Set u
  P : X → Set v
  U : I → Set u
  S T : Set u → Set v
postulate
  at-zero : U i0 → U i0
  family : ∀ i → Set (ℓ i)
  section : (x : X) → P x
|}
        );
      let reject type_ =
        rejects ~bare:true ~options (imports ^ "variable F : " ^ type_ ^ "\n")
      in
      reject "I → i0" "is not a sort";
      reject "_ → Level" "CantGeneralizeOverSorts";
      reject "I → _" "CantGeneralizeOverSorts";
      let family = imports ^ "variable\n  u : Level\n  X : Set u\n  P : X → " in
      accepts ~bare:true ~options (family ^ "Set _\n");
      rejects ~bare:true ~options (family ^ "_\n") "CantGeneralizeOverSorts");
  let options =
    "{-# OPTIONS --safe --erased-cubical -Werror -WnoUnsupportedIndexedMatch #-}\n"
  in
  it "should locate the result sort beyond intervening function binders"
    (fun () ->
      let source signature =
        {|open import Agda.Primitive using (Level)
open import Agda.Builtin.Cubical.Path using (_≡_)
open import Agda.Builtin.Bool using (Bool)
private variable
  u v : Level
  A : Set u
  B : Set v
  f : |}
        ^ signature ^ "\n"
      in
      let check signature =
        accepts ~options ~bare:true
          (source signature ^ "hold : f ≡ f\nhold {f = f} i = f\n")
      in
      check "A → B";
      check "A → B → A";
      check "A → A → Bool";
      rejects ~options ~bare:true (source "_ → Bool") "CantGeneralizeOverSorts";
      rejects ~options ~bare:true (source "A → _") "CantGeneralizeOverSorts";
      rejects ~options ~bare:true (source "_ → B") "CantGeneralizeOverSorts");
  it "should distinguish a dependent family domain from an open sort" (fun () ->
      let source tail =
        {|open import Agda.Primitive using (Level)
private variable
  u v w : Level
  A : Set u
  B : A → Set v
  C : (a : A) → |}
        ^ tail ^ "\n"
      in
      accepts ~bare:true ~options
        (source
           {|B a → Set w
applyC : (a : A) (b : B a) → C a b → C a b
applyC _ _ x = x|});
      let reject tail =
        rejects ~bare:true ~options (source tail) "CantGeneralizeOverSorts"
      in
      reject "B a → _";
      reject "_ → Set w");
  it "should recognize the sorts of named points and their paths" (fun () ->
      let options =
        "{-# OPTIONS --safe --erased-cubical -Werror \
         -WnoUnsupportedIndexedMatch #-}\n"
      in
      let source =
        {|open import Agda.Primitive using (Level)
open import Agda.Builtin.Cubical.Path using () renaming (_≡_ to _＝_)
private variable
  ℓ : Level
  A : Set ℓ
  x y : A
|}
      in
      let path = source ^ "  p : x ＝ y\n" in
      accepts ~bare:true ~options (path ^ "hold : p ＝ p\nhold {p = p} i = p\n");
      rejects ~bare:true ~options (source ^ "  p : _\n")
        "CantGeneralizeOverSorts";
      rejects ~bare:true ~options
        (path ^ "bad : x ＝ y\nbad {x = x} i = x\n")
        "at the endpoint i1")
