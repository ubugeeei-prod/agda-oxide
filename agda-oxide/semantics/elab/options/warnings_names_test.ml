let assert_eq = Test.assert_eq

let register it =
  it "should spell every name as Agda's flag and read it back" (fun () ->
      assert_eq ~expected:157 (Warnings.fold (fun _ count -> count + 1) 0);
      Warnings.fold
        (fun warning () ->
          assert_eq ~expected:(Some warning)
            (Warnings.of_name (Warnings.name warning)))
        ();
      assert_eq ~expected:"UselessPragma" (Warnings.name UselessPragma);
      assert_eq ~expected:None (Warnings.of_name "UselessPragma_"))
