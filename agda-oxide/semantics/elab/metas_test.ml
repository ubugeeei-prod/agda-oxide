let () =
  Test.describe "metas" @@ fun it ->
  Metas_path_solutions_test.register it;
  Metas_inferred_levels_test.register it;
  Metas_inversion_test.register it;
  Metas_datatype_inference_test.register it;
  Metas_scoped_solutions_test.register it;
  Metas_projection_solutions_test.register it

let () = Metas_level_differential_test.run ()
