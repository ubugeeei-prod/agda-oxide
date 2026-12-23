let describe = Test.describe

let () =
  describe "unify" @@ fun it ->
  Unify_capture_bounds_test.register it;
  Unify_line_bounds_test.register it;
  Unify_trials_test.register it;
  Unify_projection_pruning_test.register it;
  Unify_spines_test.register it;
  Unify_bodies_test.register it;
  Unify_weakening_test.register it;
  Unify_snapshots_test.register it;
  Unify_transport_test.register it;
  Unify_narrowing_test.register it;
  Unify_metavariables_test.register it;
  Unify_rigid_support_test.register it;
  Unify_solutions_test.register it;
  Unify_retry_test.register it;
  Unify_inference_test.register it;
  Unify_intersection_test.register it;
  Unify_injectivity_test.register it;
  Unify_clause_heads_test.register it;
  Unify_clause_results_test.register it;
  Unify_relations_test.register it;
  Unify_lambda_reads_test.register it;
  Unify_evidence_test.register it;
  Unify_arguments_test.register it;
  Unify_polarity_test.register it;
  Unify_variance_test.register it;
  Unify_flexible_test.register it;
  Unify_conversion_test.register it;
  Unify_singleton_types_test.register it;
  Unify_singletons_test.register it;
  Unify_level_order_test.register it;
  Unify_rigid_patterns_test.register it;
  Unify_rigid_pairs_test.register it;
  Unify_sorts_test.register it;
  Unify_path_lines_test.register it;
  Unify_paths_test.register it;
  Unify_interval_test.register it;
  Unify_faces_test.register it;
  Unify_projected_calls_test.register it;
  Unify_projected_systems_test.register it;
  Unify_glue_test.register it;
  Unify_split_test.register it;
  Unify_cubical_sorts_test.register it;
  Unify_calls_test.register it
