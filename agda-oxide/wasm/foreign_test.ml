let check emit =
  Test.describe "Wasm foreign bindings" @@ fun it ->
  it "should refuse a callback in result position" (fun () ->
      let source =
        {|postulate external : Nat → Nat
{-# COMPILE WASM external = call nat -> callback | x => x #-}

use : Nat
use = external 5
|}
      in
      match emit ~names:false ~mark_cli_artifact:false source with
      | Ok _ -> Test.fail "accepted a callback result"
      | Error message ->
          Test.equal_string ~expected:"the COMPILE WASM kind callback" message)
