let () =
  Test.describe "metaprograms" @@ fun it ->
  Reflection_queries_test.register it;
  Reflection_values_test.register it;
  Reflection_trials_test.register it;
  Tc_interpreter_test.register it;
  Reflected_terms_test.register it;
  Metaprograms_tactics_test.register it;
  Reflected_clauses_test.register it;
  Reflection_declarations_test.register it;
  Reflection_datatypes_test.register it

let () = Metaprograms_reflection_differential_test.run ()
