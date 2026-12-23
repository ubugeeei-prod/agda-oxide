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
      rejects (source "module N where\n") "!=")
