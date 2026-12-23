let accepts, rejects = Source_cases.(accepts, rejects)
let equality, strict_type = Pragmas_builtin_sources_test.(equality, strict_type)

let register it =
  it "should check the telescope and reduction rule of strict primitives"
    (fun () ->
      let safe = "{-# OPTIONS --safe #-}\n" in
      accepts ~options:safe
        {|
open import Agda.Builtin.Strict

closed : primForce 2 suc ≡ 3
closed = refl

lemma : ∀ (x : ℕ) → primForce x suc ≡ suc x
lemma x = primForceLemma x suc
|};
      rejects ~options:safe
        {|
open import Agda.Builtin.Strict

neutral : ∀ (x : ℕ) → primForce x suc ≡ suc x
neutral x = refl
|}
        "!=";
      rejects ~options:safe "primitive\n  bogus : ℕ\n"
        "unsupported: primitive bogus";
      rejects ~options:safe "primitive\n  primForce : ℕ\n"
        "primForce does not have the type of the primitive";
      rejects "postulate\n  primForce : ℕ\nprimitive\n  primForceLemma : ℕ\n"
        "primForceLemma needs primForce in scope";
      rejects ~options:safe
        ("open import Agda.Primitive using (Level)\n"
       ^ "primitive\n  primForce : "
       ^ "∀ {a b : Level} {A : Set a} (B : A → Set b) (x : A) → ((y : A) → B \
          y) → B x\n")
        "primForce does not have the type of the primitive";
      rejects ~options:safe
        ("open import Agda.Primitive using (Level)\n"
       ^ "primitive\n  primForce : " ^ strict_type ^ "\n  primForceLemma : "
       ^ strict_type ^ "\n")
        "primForceLemma does not have the type of the primitive";
      rejects ~options:safe
        "module Inside (X : Set) where\n  primitive\n    primForce : X\n"
        "primitive declarations in a parameterized context";
      rejects ~options:safe "primitive\n  primForce = 1\n"
        "only explicit relevant type signatures can declare primitives");
  it "should require an identity constructor for the strict lemma" (fun () ->
      let force =
        "open import Agda.Primitive using (Level)\nprimitive\n  primForce : "
        ^ strict_type ^ "\n"
      in
      let equality =
        "data Eq {a : Level} {A : Set a} (x : A) : A → Set a where\n"
      in
      let lemma =
        {|
{-# BUILTIN EQUALITY Eq #-}
primitive
  primForceLemma : ∀ {a b : Level} {A : Set a} {B : A → Set b}
    (x : A) (f : (y : A) → B y) → Eq (primForce x f) (f x)
|}
      in
      accepts ~bare:true (force ^ equality ^ "  same : Eq x x\n" ^ lemma);
      rejects ~bare:true
        (force ^ equality ^ "  fake : (y : A) → Eq x y\n" ^ lemma)
        "wrong type of constructor of EQUALITY")
