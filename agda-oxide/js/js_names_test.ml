module Emit = Js_emit
module RuntimeTest = Js_runtime_test

let equal_string = Test.equal_string

let register it =
  it "should escape reserved and non-identifier names deterministically"
    (fun () ->
      List.iter
        (fun (name, expected) -> equal_string ~expected (Emit.mangle name))
        [
          ("", "$");
          ("class", "class$");
          ("natCompare", "natCompare$");
          ("4k", "$4k");
          ("Lists.map-one", "Lists$map_one");
          ("猫.λ", "猫$λ");
          ("x😀", "x$1f600$");
        ]);
  it "should suffix the second export when two names mangle alike" (fun () ->
      let source =
        {|module collision where
open import Agda.Builtin.Nat using (Nat)
a-b : Nat
a-b = 1
a_b : Nat
a_b = 2
|}
      in
      let checked =
        match RuntimeTest.check "collision.agda" source with
        | Ok checked -> checked
        | Error message -> Test.fail message
      in
      let program =
        match Erase.lower checked ~module_name:"collision" with
        | Ok program -> program
        | Error message -> Test.fail message
      in
      Test.assert_eq
        ~expected:[ ("a_b", "a-b"); ("a_b$1", "a_b") ]
        (Emit.export_names program))
