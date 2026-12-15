let register ~check it =
  it "should resolve the embedded reflection and its companion modules"
    (fun () ->
      check "Agda.Builtin.Reflection" Library.reflection;
      check "Agda.Builtin.Reflection.Properties" Library.reflection_properties;
      check "Agda.Builtin.Reflection.External" Library.reflection_external)
