let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  let source record rest =
    Printf.sprintf
      {|
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Equality using (_≡_; refl)
data ⊥ : Set where
%s
postulate
  f g : R → R
  h : R → R → R
  P : R → Set
  Q : (R → R) → Set
%s|}
      record rest
  in
  let empty = "record R : Set where\n" in
  let natural = "record R : Set where\n  field value : Nat\n" in
  let opaque = "record R : Set where\n  no-eta-equality\n" in
  let accepts = accepts ~bare:true and rejects = rejects ~bare:true in
  it "should compare a stuck call with a variable under a postulated family"
    (fun () ->
      let test = "test : (x : R) → P (f x) → P x\ntest x p = p\n" in
      accepts (source empty test);
      accepts (source "record R : Set where\n  field .absurdity : ⊥\n" test);
      rejects (source natural test) "!=<";
      rejects (source opaque test) "!=<");
  it "should compare stuck calls of any heads at a singleton record" (fun () ->
      let heads = "test : (x : R) → P (f x) → P (g x)\ntest x p = p\n" in
      let swapped =
        "test : (x y : R) → P (h x y) → P (h y x)\ntest x y p = p\n"
      in
      let functions = "test : Q f → Q g\ntest p = p\n" in
      let equal = "test : (x : R) → f x ≡ g x\ntest x = refl\n" in
      List.iter
        (fun test ->
          accepts (source empty test);
          rejects (source natural test) "!=<")
        [ heads; swapped; functions; equal ]);
  it "should compare such calls in the result of a function type" (fun () ->
      let test =
        "test : (x : R) → (Nat → P (f x)) → Nat → P x\ntest x p = p\n"
      in
      accepts (source empty test);
      rejects (source natural test) "!=<")
