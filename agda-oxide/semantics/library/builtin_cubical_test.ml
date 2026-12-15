let register ~check it =
  it "should resolve the embedded cubical primitives and constructions"
    (fun () ->
      check "Agda.Primitive.Cubical" Library.primitive_cubical;
      check "Agda.Builtin.Cubical.Path" Library.cubical_path;
      check "Agda.Builtin.Cubical.Sub" Library.cubical_sub;
      check "Agda.Builtin.Cubical.HCompU" Library.cubical_hcomp_u;
      check "Agda.Builtin.Cubical.Equiv" Library.cubical_equiv;
      check "Agda.Builtin.Cubical.Glue" Library.cubical_glue)
