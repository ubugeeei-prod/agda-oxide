let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it "should resolve the family and endpoint of transport display forms"
    (fun () ->
      let options =
        "{-# OPTIONS --erased-cubical -Werror -WnoUnsupportedIndexedMatch #-}\n"
      in
      let source form =
        {|
open import Agda.Primitive.Cubical using (I; i0; i1)
  renaming (primTransp to tr)
move : (A : I → Set) → A i0 → A i1
move A = tr A i0
module M where
  rev : (I → Set) → I → Set
  rev A i = A i
  seg : (I → Set) → I → I → Set
  seg A i j = A j
piece : (A : I → Set) → I → A i0 → A i1
piece A i = tr (M.rev (M.seg A i)) i0
|}
        ^ "{-# DISPLAY " ^ form ^ " #-}\n"
      in
      List.iter
        (fun form -> accepts ~bare:true ~options (source form))
        [
          "tr A i0 = move A";
          "tr A i0 = move A A";
          "tr (M.rev A) i0 = move A";
          "tr (M.seg A i) _ = piece A i";
          "tr (M.rev (M.seg A i)) _ = piece A i";
        ];
      List.iter
        (fun form -> rejects ~bare:true ~options (source form) "UselessPragma")
        [
          "tr (M.rev (M.miss A i)) _ = piece A i";
          "tr A i0 = absent A";
          "tr A i0 = move B";
          "tr (M.rev A) i0 = move B";
          "tr A i0 = tr A";
          "tr (M.rev A) i0 = tr A";
          "tr A i0 = move A i";
        ]);
  it "should follow helper targets re-exported by their enclosing module"
    (fun () ->
      let options = "{-# OPTIONS -Werror #-}\n" in
      let source selected forms =
        {|
f : Set → Set → Set
f A B = A
module f where
  sys : Set → Set
  sys A = A
module M where
  module Inner where
    sys : Set → Set
    sys A = A
    out : Set → Set
    out A = A
  open Inner public using (|}
        ^ selected ^ ")\n" ^ forms
      in
      let edge = "{-# DISPLAY f _ (M.sys x) = M.out x #-}\n" in
      let back = "{-# DISPLAY M.out (f.sys x) = f x #-}\n" in
      let both = source "sys; out" in
      accepts ~bare:true ~options (both edge);
      accepts ~bare:true ~options (both back);
      let reject body = rejects ~bare:true ~options body "UselessPragma" in
      reject (source "sys" edge);
      reject (source "out" edge);
      reject (both "{-# DISPLAY M.out (M.sys x) = M.out x #-}\n");
      reject (both (edge ^ back));
      reject (both (back ^ edge)))
