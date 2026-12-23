let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it "should infer a constant codomain from a generalized argument" (fun () ->
      let source proof =
        Printf.sprintf
          {|
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Primitive using (Level)
private variable
  a : Level
  A B : Set a
  s f x : A
module D (a : Level) (F : Set a → Set a) where
  postulate
    η : A → F A
    rec : (F B → B) → (A → B) → F A → B
    rule : {A B : Set a} {s : F B → B} {f : A → B} {x : A} →
      s (η (f x)) ≡ f x → rec s f (η x) ≡ f x
  opaque
    law : s (η (f x)) ≡ f x → rec s f (η x) ≡ f x
    law {s = s} = %s
|}
          proof
      in
      accepts ~bare:true (source "rule {s = s}");
      rejects ~bare:true (source "λ _ → refl") "!=< rec");
  it "should restrict a local level shared by a binder and an outer endpoint"
    (fun () ->
      let options = "{-# OPTIONS --safe --without-K #-}\n" in
      let law ?(sort = "Set a") lhs endpoint clause =
        {|
open import Agda.Primitive using (Level)
variable
  a b : Level
  A : |}
        ^ sort
        ^ {|
  x y : A
  xy : x ≡ y
id : A → A
id t = t
sym : x ≡ y → y ≡ x
sym refl = refl
subst : (P : A → Set b) → x ≡ y → P x → P y
subst P refl z = z
opaque
  law : |}
        ^ lhs ^ " ≡ subst (λ z → x ≡ z → z ≡ " ^ endpoint ^ ") xy id xy\n  law "
        ^ clause ^ " = refl\n"
      in
      let pattern = "{xy = refl}" in
      accepts ~options (law "sym xy" "x" pattern);
      rejects ~options (law "sym xy" "x" "") "!=<";
      rejects ~options (law "xy" "x" pattern) "without K";
      accepts (law "xy" "x" pattern);
      accepts ~options (law ~sort:"Set" "sym xy" "x" pattern);
      rejects ~options
        (law ~sort:"Set" "sym xy" "y" pattern)
        "distinct generalized variables cannot be identified";
      Test.require
        (Result.is_error
           (Source_cases.check ~options (law "sym xy" "y" pattern)))
        "distinct written endpoints were identified")
