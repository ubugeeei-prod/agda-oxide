let accepts, rejects = Source_cases.(accepts, rejects)
let options = "{-# OPTIONS --cubical #-}\n"

let shared =
  {|module test where
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.Cubical.Path using (_≡_)
cong : {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f p i = f (p i)
|}

let register it =
  it "should check a section that is the function of a congruence" (fun () ->
      accepts ~bare:true ~options
        (shared
       ^ {|left : (x y z : Nat) → x ≡ y → z + x ≡ z + y
left x y z p = cong (z +_) p
right : (x y z : Nat) → x ≡ y → x + z ≡ y + z
right x y z p = cong (_+ z) p
|}
        ));
  it "should compare the images of a section with the goal" (fun () ->
      rejects ~bare:true ~options
        (shared
       ^ {|wrong : (x y z : Nat) → x ≡ y → z + x ≡ z + y
wrong x y z p = cong (_+ z) p
|}
        )
        "!=<");
  it "should check a generalizable function after its type is known" (fun () ->
      let source signature =
        {|module test where
open import Agda.Builtin.Nat using (Nat; zero; suc)
variable
  A : Set
  f x : A
postulate
  Both : A → (Nat → A) → Set
  Flip : (Nat → A) → A → Set
  Is : A → Set
  Two : A → A → Set
  t : |}
        ^ signature ^ "\n"
      in
      let use = "u : (k : Nat → Nat) → Both (k zero) k\nu k = t\n" in
      accepts ~bare:true (source "Both (f zero) f" ^ use);
      accepts ~bare:true (source "Flip f (f zero)");
      accepts ~bare:true (source "Both (f x) f");
      rejects ~bare:true (source "Both (f (suc zero)) f" ^ use) "!=<";
      (* Agda does not invent a function type for [f] either. *)
      List.iter
        (fun signature ->
          rejects ~bare:true (source signature) "generalizable variable")
        [
          "Is (f zero)"; "Two (f zero) (f (suc zero))"; "Both (f zero x) (f x)";
        ])
