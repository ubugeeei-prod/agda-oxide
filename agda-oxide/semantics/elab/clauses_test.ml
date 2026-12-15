let () =
  Test.describe "clauses" @@ fun it ->
  Clauses_constructor_refinement_test.register it;
  Clauses_empty_domains_test.register it;
  Clauses_reachable_rows_test.register it;
  Clauses_proof_elimination_test.register it

let () = Clauses_coverage_differential_test.run ()
