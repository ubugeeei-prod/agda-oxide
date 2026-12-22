let () =
  Test.describe "rewriting" @@ fun it ->
  Rewriting_heads_test.register it;
  Rewriting_patterns_test.register it;
  Rewriting_reduction_test.register it;
  Rewriting_legality_test.register it

let () = Rewriting_differential_test.run ()
