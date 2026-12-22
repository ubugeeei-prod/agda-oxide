let accepts, rejects = Source_cases.(accepts, rejects)

let source path =
  Printf.sprintf
    {|{-# OPTIONS --cubical --safe #-}
module Demo where
open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Equality renaming (_≡_ to Id; refl to reflId)

data ⊥ : Set where
data A : Set
data B : Set
Glued : B → B → Set
Glued x y = x ≡ y
data A where
  wrap : B → A
data B where
  point : B
  embed : A → B
%s
never : (x : A) → Id x (wrap (embed x)) → ⊥
never x ()
|}
    path

let register it =
  it "should not decide a cycle below a path constructor" (fun () ->
      (* With the path, wrap (embed (wrap point)) solves the equation. *)
      accepts ~bare:true (source "");
      rejects ~bare:true
        (source "  path : (a : A) → embed (wrap (embed a)) ≡ embed a\n")
        "x occurs in wrap (embed x)";
      rejects ~bare:true
        (source "  path : (a : A) → Glued (embed (wrap (embed a))) (embed a)\n")
        "x occurs in wrap (embed x)")
