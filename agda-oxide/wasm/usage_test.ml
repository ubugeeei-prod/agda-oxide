let check emit =
  Test.describe "Wasm program usage" @@ fun it ->
  let output source : Wasm_emit.output =
    match emit ~names:false ~mark_cli_artifact:false source with
    | Ok output -> output
    | Error message -> Test.fail message
  in
  it "should ask for the string runtime only when a program handles strings"
    (fun () ->
      let uses_strings source = (output source).uses_strings in
      Test.assert_eq ~expected:false (uses_strings "one : Nat\none = 1\n");
      Test.assert_eq ~expected:true
        (uses_strings
           "open import Agda.Builtin.String using (String)\n\
            text : String\n\
            text = \"text\"\n");
      Test.assert_eq ~expected:true
        (uses_strings
           "open import Agda.Builtin.String using (String; primShowNat)\n\
            show : Nat → String\n\
            show = primShowNat\n"))
