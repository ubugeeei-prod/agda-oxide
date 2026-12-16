let () =
  Test.describe "metas" @@ fun it ->
  Metas_solutions_test.register it;
  Metas_inferred_levels_test.register it;
  Metas_inversion_test.register it;
  Metas_datatype_inference_test.register it;
  Metas_checks_test.register it;
  Metas_projection_solutions_test.register it;
  Metas_function_sorts_test.register it;
  Metas_endpoint_types_test.register it

let () = Metas_level_differential_test.run ()
