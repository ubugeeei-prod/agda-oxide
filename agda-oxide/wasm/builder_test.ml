let check () =
  Test.describe "Wasm CLI marker" @@ fun it ->
  it "should require both the complete marker and the following type section"
    (fun () ->
      let marker = "\x00asm\x01\x00\x00\x00\x00\x09\x08ag2o.cli" in
      let accepted = Wasm_emit.has_cli_artifact_header in
      Test.assert_eq ~expected:true (accepted (marker ^ "\x01"));
      Test.assert_eq ~expected:false (accepted (marker ^ "\x02"));
      for length = 0 to String.length marker do
        Test.assert_eq ~expected:false (accepted (String.sub marker 0 length))
      done)
