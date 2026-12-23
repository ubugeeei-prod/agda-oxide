let () =
  Test.describe "expression" @@ fun it ->
  Expression_context_test.register it;
  Lambda_waits_test.register it;
  Expression_subject_test.register it;
  Expression_waiting_test.register it;
  Clause_waits_test.register it;
  Expression_boundaries_test.register it;
  Expression_systems_test.register it;
  Expression_equivalences_test.register it;
  Expression_relations_test.register it;
  Expression_erasure_and_conversion_test.register it;
  Expression_binders_and_do_test.register it;
  Expression_codomain_test.register it;
  Expression_conversion_test.register it;
  Inferred_types_test.register it;
  Expression_arguments_test.register it;
  Expression_heads_test.register it;
  Expression_binders_test.register it;
  Expression_lambdas_test.register it;
  Expression_records_test.register it;
  Expression_replay_test.register it;
  Expression_trees_test.register it;
  Pointwise_domains_test.register it
