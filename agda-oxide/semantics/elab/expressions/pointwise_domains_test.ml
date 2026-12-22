let accepts = Source_cases.accepts

let source body value =
  {|
open import Agda.Builtin.Nat using (Nat; zero)
open import Agda.Builtin.Bool
open import Agda.Builtin.Sigma
Apply : Bool → Set
Apply true = Bool → Bool
Apply false = Bool
record Act (m : Bool) : Set where
  field _$_ : Bool → Apply m
open Act ⦃ ... ⦄
instance
  point : Act true
  point ._$_ x y = x
postulate
  consume : {X : Set} → Σ (X → Bool) (λ _ → X) → Bool
  choose : {X : Set} → (X → Σ Bool (λ _ → Bool)) → X → Bool
  wrap : Bool → Σ Bool (λ _ → Bool)
  pair : {A : Set} → A → Bool → Σ Bool (λ _ → Bool)
  code : {A : Set} → A → Bool
test : (Bool → Bool) → Bool
test flip = consume
  (choose (λ x → |}
  ^ body ^ {|)
  , |} ^ value ^ ")\n"

let options = "{-# OPTIONS --cubical #-}\n"

(* The line of the conflict tells which operand fixed the domain. *)
let conflict body =
  let text = Source.of_string (options ^ source body "zero") in
  match Check.run text with
  | Ok _ -> Test.failf "accepted: %s" body
  | Error (diagnostic : Check.diagnostic) ->
      let first = Source_cases.check ~options ~bare:true (source body "true") in
      Test.require (Result.is_ok first) ("rejected: " ^ body);
      let lines = String.split_on_char '\n' (options ^ source body "zero") in
      if List.nth lines (diagnostic.line - 1) = "  , zero)" then `Value
      else `Lambda

let register it =
  it "should take a pointwise domain from the function applied to it" (fun () ->
      List.iter
        (fun body -> Test.assert_eq ~expected:`Value (conflict body))
        [ "wrap x"; "wrap (flip x)"; "wrap (flip (flip x))"; "pair zero x" ]);
  it "should let a later operand fix the domain an instance reads" (fun () ->
      List.iter
        (fun body -> Test.assert_eq ~expected:`Lambda (conflict body))
        [ "wrap (true $ x)"; "wrap (flip (true $ x))"; "pair x (true $ x)" ]);
  it "should not take a domain from a polymorphic parameter" (fun () ->
      List.iter
        (fun value -> accepts ~options ~bare:true (source "pair x true" value))
        [ "true"; "zero" ];
      accepts ~options ~bare:true (source "wrap (code x)" "zero"))
