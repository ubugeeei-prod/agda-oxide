let describe, assert_eq = Test.(describe, assert_eq)

let run () =
  describe "erased representation" @@ fun it ->
  it "should merge foreign code in the order of its modules" (fun () ->
      let binding agda_name : Erase.binding = { agda_name; code = "x" } in
      let part name : Erase.foreign =
        { bindings = [ binding name ]; blocks = [ name ] }
      in
      let expected : Erase.foreign =
        { bindings = [ binding "a"; binding "b" ]; blocks = [ "a"; "b" ] }
      in
      assert_eq ~expected
        (Erase.merge_foreign [ part "a"; Erase.no_foreign; part "b" ]))
