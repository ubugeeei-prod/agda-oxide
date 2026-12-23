let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it "should unfold an abstract definition only inside its module" (fun () ->
      let source check =
        {|
open import Agda.Builtin.Equality using (_≡_; refl)

module M where
  abstract
    two : ℕ
    two = 2

    inside : two ≡ 2
    inside = refl
|}
        ^ check
      in
      accepts (source "");
      rejects (source "\noutside : M.two ≡ 2\noutside = refl\n") "!=";
      (* The definition is withheld again after a later abstract block of the
         module has seen it. *)
      let later = "\n  abstract\n    again : two ≡ 2\n    again = refl\n" in
      accepts (source later);
      rejects (source (later ^ "\noutside : M.two ≡ 2\noutside = refl\n")) "!=");
  it "should unfold an opaque definition only where a block names it" (fun () ->
      let source block =
        {|
open import Agda.Builtin.Equality using (_≡_; refl)

opaque
  two : ℕ
  two = 2

|}
        ^ block ^ "\n  check : two ≡ 2\n  check = refl\n"
      in
      accepts (source "opaque\n  unfolding two\n");
      rejects (source "opaque\n") "!=";
      rejects (source "module N where\n") "!=");
  it "should keep types that share their parts small" (fun () ->
      (* Each type uses the two before it, so its tree grows like the
         Fibonacci numbers. *)
      let level i =
        Printf.sprintf
          "\nT%d : Set\nT%d = P T%d T%d\nx%d : T%d\nx%d = x%d , x%d\n" i i
          (i - 1) (i - 2) i i i (i - 1) (i - 2)
      in
      let source seal check =
        {|
data P (A B : Set) : Set where
  _,_ : A → B → P A B

data E {A : Set} (a : A) : A → Set where
  refl : E a a

abstract
  U : Set
  U = ℕ
  u : U
  u = 0

T0 T1 : Set
T0 = |}
        ^ seal ^ "\nT1 = P ℕ ℕ\nx0 : T0\nx0 = "
        ^ (if seal = "U" then "u" else "0")
        ^ "\nx1 : T1\nx1 = 0 , 0\n"
        ^ String.concat "" (List.init 48 (fun i -> level (i + 2)))
        ^ check
      in
      accepts (source "ℕ" "\np : E x49 x49\np = refl\n");
      rejects (source "ℕ" "\np : E x12 (x11 , x9)\np = refl\n") "!=";
      (* The seal of U holds in the types that were built from it. *)
      accepts (source "U" "\np : E x49 x49\np = refl\n");
      rejects
        (source "U"
           "\np : T12 → P T11 (P T9 (P T7 (P T5 (P T3 (P T1 ℕ)))))\np x = x\n")
        "!=")
