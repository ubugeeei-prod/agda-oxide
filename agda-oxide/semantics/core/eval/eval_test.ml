let describe = Test.describe

let () =
  describe "eval" @@ fun it ->
  Eval_projection_test.register it;
  Eval_observation_test.register it;
  Eval_operands_test.register it;
  Eval_fields_test.register it;
  Eval_transported_fields_test.register it;
  Eval_compositions_test.register it;
  Eval_sealed_test.register it;
  Eval_deferred_test.register it;
  Eval_application_test.register it;
  Eval_canonical_test.register it;
  Eval_readback_test.register it;
  Eval_clauses_test.register it;
  Eval_natural_demand_test.register it;
  Eval_naturals_test.register it;
  Eval_primitives_test.register it;
  Eval_fields_test.register_eta it;
  Eval_levels_test.register it;
  Eval_literals_test.register it;
  Eval_limits_test.register_depth it;
  Eval_abstractions_test.register it;
  Eval_repeats_test.register it;
  Eval_rewriting_test.register it;
  Eval_quotation_test.register it;
  Eval_interval_test.register it;
  Eval_identity_test.register it;
  Eval_identity_index_test.register it;
  Eval_index_tags_test.register it;
  Eval_tags_test.register it;
  Eval_faces_test.register it;
  Eval_specialization_test.register it;
  Eval_product_compositions_test.register it;
  Eval_split_compositions_test.register it;
  Eval_quotation_test.register_growth it;
  Eval_limits_test.register it;
  Eval_retained_test.register it;
  Eval_glue_test.register it;
  Eval_fibres_test.register it;
  Eval_unglue_test.register it;
  Eval_lines_test.register it;
  Eval_function_test.register it;
  Eval_paths_test.register it;
  Eval_filler_test.register it;
  Eval_point_transport_test.register it;
  Eval_transport_test.register it
