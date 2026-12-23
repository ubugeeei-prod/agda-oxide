let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it "should retain recursive edges after an earlier inferred argument"
    (fun () ->
      let source body =
        {|
{-# OPTIONS --safe --without-K #-}
module Grove where
open import Agda.Builtin.Nat using (Nat; suc; zero)
record Step : Set where
  field next : Nat → Nat
open Step ⦃ ... ⦄ using (next)
instance
  step : Step
  step .Step.next n = n
data Tree : Set where
  leaf : Nat → Tree
  node : Tree → Tree → Tree
grow : Nat → Nat → Tree
grow zero x = leaf x
grow (suc n) x = node (grow n x) (grow n (suc x))
data Box : Tree → Set where
  box : (t : Tree) → Box t
unbox : {t : Tree} → Box t → Tree
unbox {t} _ = t
f : Nat → Tree
f zero = leaf (next zero)
f (suc n) = |}
        ^ body ^ "\n"
      in
      accepts ~bare:true (source "node (unbox (box (grow 11 n))) (f n)");
      let reject body =
        rejects ~bare:true (source body) "termination checking failed for f"
      in
      reject "node (unbox (box (grow 11 n))) (f (suc n))";
      reject "unbox (box (node (grow 4 n) (f (suc n))))");
  it "should bound ordinary lossy solutions while retaining a later call"
    (fun () ->
      let source clause =
        Printf.sprintf
          {|{-# OPTIONS --safe --lossy-unification #-}
module Grove where
open import Agda.Builtin.Nat using (Nat; suc; zero)
data Tree : Set where
  leaf : Nat → Tree
  node : Tree → Tree → Tree
grow : Nat → Nat → Tree
grow zero x = leaf x
grow (suc n) x = node (grow n x) (grow n (suc x))
data Box : Tree → Set where
  box : (t : Tree) → Box t
unbox : {t : Tree} → Box t → Tree
unbox {t} _ = t
f : Nat → Tree
%s
|}
          clause
      in
      let check eval_mode =
        let check max_steps body =
          Check.run ~eval_mode ~max_steps ~path:"Grove.agda"
            (Source.of_string (source body))
        in
        let accept max_steps body =
          match check max_steps body with
          | Ok checked ->
              Test.assert_eq ~expected:8 (Check.declarations checked)
          | Error diagnostic -> Test.failf "%s" diagnostic.message
        in
        let reject max_steps body =
          let error = Result.get_error (check max_steps body) in
          Test.assert_eq ~expected:Check.Typing error.kind;
          Test.require
            (Test.contains error.message "termination checking failed for f")
            error.message
        in
        accept 8000 "f x = unbox (box (grow 8 x))";
        reject 8000 "f x = unbox (box (node (grow 3 x) (f x)))";
        let recursive argument =
          "f zero = leaf zero\nf (suc n) = node (unbox (box (grow 8 n))) (f "
          ^ argument ^ ")"
        in
        accept 16_000 (recursive "n");
        reject 16_000 (recursive "(suc n)")
      in
      List.iter check
        [ Term.Reference; Term.Cached; Term.Projection; Term.Native ])
