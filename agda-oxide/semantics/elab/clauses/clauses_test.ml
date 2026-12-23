let () =
  Test.describe "clauses" @@ fun it ->
  Clauses_refinement_test.register it;
  Clauses_refined_test.register it;
  Clauses_branches_test.register it;
  Clauses_normalization_test.register it;
  Clauses_coverage_test.register it;
  Clauses_split_test.register it;
  Point_endpoints_test.register it;
  Clauses_boundaries_test.register it;
  Clauses_checked_bodies_test.register it;
  Clauses_reachable_rows_test.register it;
  Clauses_index_refinements_test.register it;
  Clauses_proof_elimination_test.register it

let () = Clauses_coverage_differential_test.run ()
