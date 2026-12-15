let describe = Test.describe
let accepts, rejects = Source_cases.(accepts, rejects)

let run () =
  describe "termination components" @@ fun it ->
  it "should count only fields in the recursive positivity component" (fun () ->
      let options = "{-# OPTIONS --safe --cubical --guardedness #-}\n" in
      let program head value =
        {|
open import Agda.Primitive
open import Agda.Builtin.Bool
record R (b : Bool) : Set
record D (b : Bool) : Set
F : Bool → Set
F true = R true
F false = Bool
record R b where
  coinductive
  field
    head : Bool
    out : D b
record D b where
  coinductive
  field get : F b
open D
open R
f : R true
g : D true
head f = |}
        ^ head ^ "\nout f = g\nget g = " ^ value ^ "\n"
      in
      accepts ~bare:true ~options (program "true" "f");
      rejects ~bare:true ~options (program "head f" "f")
        "termination checking failed for f-head";
      rejects ~bare:true ~options
        (program "true" "get (out f)")
        "termination checking failed");
  it "should ensure that mutual recursion is checked as a group" (fun () ->
      accepts
        {|
even : ℕ → Bool
odd : ℕ → Bool
even zero = true
even (suc n) = odd n
odd zero = false
odd (suc n) = even n
|};
      rejects {|
ping : ℕ → ℕ
pong : ℕ → ℕ
ping n = pong n
pong n = ping n
|}
        "termination checking failed");
  it "should count a decrease up to the termination depth" (fun () ->
      (* [f → g] decreases by two and [g → f] increases by one. Agda accepts
         this at depth 2 and rejects it at the default depth 1. *)
      let body =
        {|f : ℕ → ℕ
g : ℕ → ℕ
f zero = zero
f (suc zero) = suc zero
f (suc (suc x)) = g x
g y = f (suc y)
|}
      in
      accepts ~options:"{-# OPTIONS --termination-depth=2 #-}\n" body;
      rejects body "termination checking failed")
