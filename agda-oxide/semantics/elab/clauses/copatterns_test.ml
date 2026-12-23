let () =
  Test.describe "copatterns" @@ fun it ->
  Copatterns_dependent_fields_test.register it;
  Copatterns_sibling_arguments_test.register it;
  Copatterns_branch_fields_test.register it;
  Copatterns_mixed_heads_test.register it;
  Copatterns_path_fields_test.register it;
  Copatterns_face_fields_test.register it;
  Copatterns_projected_clauses_test.register it;
  Copatterns_plan_test.register it;
  Copatterns_field_arguments_test.register it;
  Copatterns_guarded_fields_test.register it

let () = Copatterns_with_differential_test.run ()
