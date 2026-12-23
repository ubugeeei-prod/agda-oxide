let () =
  Test.describe "pragmas" @@ fun it ->
  Pragmas_inference_modes_test.register it;
  Pragmas_checking_options_test.register it;
  Builtin_bindings_test.register it;
  Literal_builtins_test.register it;
  Arithmetic_builtins_test.register it;
  Builtin_datatypes_test.register it;
  Cubical_signatures_test.register it;
  Injectivity_primitives_test.register it;
  Equality_primitives_test.register it;
  Display_reader_test.register it;
  Display_targets_test.register it;
  Display_helpers_test.register it;
  Display_forms_test.register it;
  Pragma_text_test.register it;
  File_options_test.register it;
  Usage_warnings_test.register it;
  Inline_pragmas_test.register it;
  Pragmas_guardedness_and_warnings_test.register it;
  Reflection_builtins_test.register it;
  Pragmas_float_conversion_test.register it

let () = Pragmas_primitive_differential_test.run ()
