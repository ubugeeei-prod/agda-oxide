let () =
  Test.describe "pragmas" @@ fun it ->
  Pragmas_inference_modes_test.register it;
  Pragmas_checking_options_test.register it;
  Builtin_bindings_test.register it;
  Intrinsic_bindings_test.register it;
  Builtin_datatypes_test.register it;
  Builtin_signatures_test.register it;
  Display_forms_test.register it;
  Pragmas_guardedness_and_warnings_test.register it;
  Reflection_builtins_test.register it;
  Pragmas_float_conversion_test.register it

let () = Pragmas_primitive_differential_test.run ()
