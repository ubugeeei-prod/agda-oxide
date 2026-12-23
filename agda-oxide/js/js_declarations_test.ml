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
  it "should declare generic functions and the datatypes they name" (fun () ->
      let { Emit.declarations; _ } =
        emitted
          {|module sample where
open import Agda.Builtin.Nat using (Nat)

data Maybe (A : Set) : Set where
  none : Maybe A
  some : A → Maybe A

wrap : {A : Set} → A → Maybe A
wrap x = some x

nothing : Maybe Nat
nothing = none
|}
      in
      List.iter
        (fun line ->
          Test.require (Test.contains declarations line) declarations)
        [
          "export type Maybe<A> =\n\
          \  | { readonly tag: 0 } /* none */\n\
          \  | { readonly tag: 1; readonly f0: A } /* some */;\n";
          "export declare function wrap<A>(a0: A): Maybe<A>;\n";
          "export declare const nothing: Maybe<Nat>;\n";
        ])
