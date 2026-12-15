module Emit = Wasm_emit

let check () =
  Test.describe "Wasm CLI marker" @@ fun it ->
  it "should require both the complete marker and the following type section"
    (fun () ->
      let marker = "\x00asm\x01\x00\x00\x00\x00\x09\x08ag2o.cli" in
      Test.assert_eq ~expected:true
        (Emit.has_cli_artifact_header (marker ^ "\x01"));
      Test.assert_eq ~expected:false
        (Emit.has_cli_artifact_header (marker ^ "\x02"));
      for length = 0 to String.length marker do
        Test.assert_eq ~expected:false
          (Emit.has_cli_artifact_header (String.sub marker 0 length))
      done)
