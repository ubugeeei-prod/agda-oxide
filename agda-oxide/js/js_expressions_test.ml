module Emit = Js_emit

let register it =
  it "should write constructors as object literals and quote odd names"
    (fun () ->
      let tagged tag fields =
        Erase.Construct
          (Tagged { datatype = 0; tag; fields = List.length fields }, fields)
      in
      let one = Erase.Literal (Natural "1") in
      let record =
        Erase.Construct
          (Record { datatype = 1; names = [| "fst"; "λ-x" |] }, [ one; Erased ])
      in
      List.iter
        (fun (value, expected) ->
          Test.equal_string ~expected (Emit.expression value))
        [
          (tagged 2 [], "{ tag: 2 }");
          (tagged 1 [ one; tagged 0 [] ], "{ tag: 1, f0: 1, f1: { tag: 0 } }");
          (record, "{ fst: 1, \"\\u{3bb}-x\": $E }");
          (Construct (Natural_suc, [ one ]), "$suc(1)");
        ])
