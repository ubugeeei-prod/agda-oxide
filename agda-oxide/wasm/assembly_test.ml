module Emit = Wasm_emit

let check emit =
  Test.describe "Wasm module assembly" @@ fun it ->
  it "should add the CLI marker independently of the name section" (fun () ->
      let bytes ~names ~mark_cli_artifact =
        match emit ~names ~mark_cli_artifact "answer : Nat\nanswer = 42\n" with
        | Error message -> Test.fail message
        | Ok (output : Emit.output) -> output.bytes
      in
      List.iter
        (fun mark_cli_artifact ->
          let plain = bytes ~names:false ~mark_cli_artifact in
          let named = bytes ~names:true ~mark_cli_artifact in
          Test.require
            (String.length named > String.length plain)
            "expected a name section";
          List.iter
            (fun output ->
              Test.assert_eq ~expected:mark_cli_artifact
                (Emit.has_cli_artifact_header output))
            [ plain; named ])
        [ false; true ])
