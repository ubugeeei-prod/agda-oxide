let () =
  Test.describe "expression" @@ fun it ->
  Expression_dependent_argument_test.register it;
  Expression_path_and_relation_test.register it;
  Expression_erasure_and_conversion_test.register it;
  Expression_binders_and_do_test.register it;
  Expression_record_and_instance_test.register it;
  Expression_projection_and_notation_test.register it
