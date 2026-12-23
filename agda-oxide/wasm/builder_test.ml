let count text pattern =
  let length = String.length pattern in
  let rec go from found =
    if from + length > String.length text then found
    else if String.sub text from length = pattern then
      go (from + length) (found + 1)
    else go (from + 1) found
  in
  go 0 0

let check emit =
  Test.describe "Wasm module builder" @@ fun it ->
  it "should emit a runtime function once however often it is used" (fun () ->
      let source = "square : Nat → Nat\nsquare n = (n * n) * (n * n)\n" in
      match emit ~names:true ~mark_cli_artifact:false source with
      | Error message -> Test.fail message
      | Ok (output : Wasm_emit.output) ->
          (* Its entry in the name section carries its length first. *)
          Test.assert_eq ~expected:1 (count output.bytes "\x07nat mul"))
