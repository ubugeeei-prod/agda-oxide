let () =
  Test.describe "instances" @@ fun it ->
  Instances_indexed_search_test.register it;
  Instances_candidates_test.register it;
  Instances_trials_test.register it;
  Instances_registered_fields_test.register it;
  Instances_generalized_search_test.register it
