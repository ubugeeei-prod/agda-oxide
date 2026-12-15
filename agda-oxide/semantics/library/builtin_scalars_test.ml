let register ~check it =
  it "should resolve the embedded scalar primitives and their properties"
    (fun () ->
      check "Agda.Builtin.Char" Library.char;
      check "Agda.Builtin.Char.Properties" Library.char_properties;
      check "Agda.Builtin.String" Library.string;
      check "Agda.Builtin.String.Properties" Library.string_properties;
      check "Agda.Builtin.Int" Library.int;
      check "Agda.Builtin.Word" Library.word;
      check "Agda.Builtin.Word.Properties" Library.word_properties;
      check "Agda.Builtin.Float" Library.float;
      check "Agda.Builtin.Float.Properties" Library.float_properties);
  it "should bind each overloaded literal to its conversion function" (fun () ->
      let check name binding =
        match Library.find ("Agda.Builtin." ^ name) with
        | None -> Test.failf "missing literal class %s" name
        | Some text ->
            Test.require
              (List.mem
                 ("{-# BUILTIN " ^ binding ^ " #-}")
                 (String.split_on_char '\n' text))
              ("missing builtin binding in " ^ name)
      in
      check "FromNat" "FROMNAT fromNat";
      check "FromNeg" "FROMNEG fromNeg";
      check "FromString" "FROMSTRING fromString")
