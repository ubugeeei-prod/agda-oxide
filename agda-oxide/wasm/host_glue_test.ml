let check emit =
  Test.describe "Wasm host module" @@ fun it ->
  it "should drop erased arguments and wrap callbacks for the host" (fun () ->
      let source =
        {|postulate listen : Set → Nat → (Nat → Nat) → Nat
{-# COMPILE WASM listen = call erased nat callback -> nat | (n, f) => n #-}

use : Nat
use = listen Nat 5 suc
|}
      in
      match emit ~names:false ~mark_cli_artifact:false source with
      | Error message -> Test.fail message
      | Ok (output : Wasm_emit.output) ->
          Test.require
            (Test.contains output.glue
               {|"0": ((f) => (a0, a1) => f(a0, $callback(a1)))((n, f) => n),|})
            output.glue)
