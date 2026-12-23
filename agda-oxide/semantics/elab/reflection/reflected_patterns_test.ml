let describe = Test.describe

let () =
  describe "reflected patterns" @@ fun it ->
  it "should discard a failed reflected absurd argument before retrying"
    (fun () ->
      let check empty =
        let source =
          Printf.sprintf
            {|{-# OPTIONS --safe --erasure --no-projection-like #-}
module Demo where
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Reflection
open import Agda.Builtin.List using ([]; _∷_)
open import Agda.Builtin.Unit using (⊤)
data Empty : Set where
variable
  A B : Set
run : (A → B) → A → B
run f x = f x
v : {A : Set} → A → Arg A
v = arg (arg-info visible (modality relevant quantity-ω))

refute : Nat → Term
refute i = def (quote run)
  (v (pat-lam (absurd-clause [] (v (absurd 0) ∷ []) ∷ []) []) ∷ v (var i []) ∷ [])
attempt : Term → TC ⊤
attempt h = catchTC (unify h (refute 1)) (unify h (refute 0))
abort : {@0 @(tactic attempt) p : Empty} → Nat → A
abort {p = ()} n
data M (A : Set) : Set where
  none : M A
  just : A → M A
Live : {A : Set} → M A → Set
Live none = %s
Live (just _) = ⊤
test : (q : M A) → @0 {Live q} → A
test none = abort 1
test (just x) = x
|}
            empty
        in
        Check.run (Source.of_string source)
      in
      (* Only the second trial has an empty domain. The first must not
         leave another auxiliary pattern lambda in the checked module. *)
      let result = Result.get_ok (check "Empty") in
      Test.assert_eq ~expected:12 (Check.declarations result);
      Test.assert_eq ~expected:Check.Typing
        (Result.get_error (check "Nat")).kind)
