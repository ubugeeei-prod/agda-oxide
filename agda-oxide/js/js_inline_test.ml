module Emit = Js_emit
module RuntimeTest = Js_runtime_test

let emitted source =
  let checked =
    match RuntimeTest.check "sample.agda" source with
    | Ok checked -> checked
    | Error message -> Test.fail message
  in
  match Erase.lower checked ~module_name:"sample" with
  | Ok program -> Emit.emit ~module_name:"sample" (Erase.lift program)
  | Error message -> Test.fail message

let register it =
  it "should write a lambda back in place and keep a shared function" (fun () ->
      let { Emit.javascript; _ } =
        emitted
          {|module sample where
open import Agda.Builtin.Nat using (Nat; _+_)

apply : (Nat → Nat) → Nat → Nat
apply f n = f n

shift : Nat → Nat → Nat
shift k n = apply (λ m → m + k) n
|}
      in
      let has = Test.contains javascript in
      Test.require (has "function sample$shift(") "a definition";
      Test.require (has "=> $natAdd(") "an arrow function in place";
      Test.require (not (has "// sample.shift-λ1")) "no lifted definition")
