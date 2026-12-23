let () =
  Test.describe "heads" @@ fun it ->
  Head_candidates_test.register it;
  Head_constructors_test.register it;
  Heads_hidden_arguments_test.register it;
  Heads_later_operands_test.register it;
  Heads_dependent_results_test.register it;
  Heads_pattern_arguments_test.register it;
  Heads_field_and_quote_scope_test.register it

let () = Heads_erasure_differential_test.run ()
let () = Heads_irrelevance_differential_test.run ()
