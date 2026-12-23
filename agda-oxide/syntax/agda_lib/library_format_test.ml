module AgdaLib = Agda_lib

let describe, assert_eq, equal_string = Test.(describe, assert_eq, equal_string)

let () =
  describe "library format" @@ fun it ->
  let parse text =
    match AgdaLib.parse text with
    | Ok library -> library
    | Error error ->
        Test.fail (AgdaLib.error_message ~file:"test.agda-lib" error)
  in
  it "should read every field of a library file" (fun () ->
      let library =
        parse
          "-- This library\n\
           name: agda2hs-base\n\
           depend: a, b\n\
          \  c\n\
           include: . src\\ dir\n\
           flags: -W noUnsupportedIndexedMatch --erasure -- comment\n\
          \  --no-projection-like\n"
      in
      assert_eq ~expected:(Some "agda2hs-base") library.name;
      assert_eq ~expected:[ "a"; "b"; "c" ] library.depends;
      assert_eq ~expected:[ "."; "src dir" ] library.includes;
      assert_eq
        ~expected:
          [
            "-W";
            "noUnsupportedIndexedMatch";
            "--erasure";
            "--no-projection-like";
          ]
        library.flags;
      assert_eq ~expected:[] library.unknown_fields);
  it "should keep options that start with two dashes" (fun () ->
      let library = parse "flags:\n  --warning=noUnsupportedIndexedMatch\n" in
      assert_eq
        ~expected:[ "--warning=noUnsupportedIndexedMatch" ]
        library.flags);
  it "should allow empty fields and report unknown ones" (fun () ->
      let library = parse "name: x\ndepend:\nhomepage: y\r\n" in
      assert_eq ~expected:[] library.depends;
      assert_eq ~expected:[ "homepage" ] library.unknown_fields);
  it "should reject malformed files with Agda's messages" (fun () ->
      let error text =
        match AgdaLib.parse text with
        | Ok _ -> Test.fail "accepted a malformed library file"
        | Error error -> AgdaLib.error_message ~file:"l.agda-lib" error
      in
      equal_string ~expected:"l.agda-lib:1: Missing field" (error "  x\n");
      equal_string ~expected:"l.agda-lib:2: Missing ':' for field  \"name x\""
        (error "\nname x\n");
      equal_string ~expected:"l.agda-lib:1: Missing field name" (error ": x\n");
      equal_string ~expected:"l.agda-lib:1: Bad field name \"a b\""
        (error "a b: x\n");
      equal_string ~expected:"l.agda-lib: Duplicate field: 'name'"
        (error "name: x\nname: y\n");
      equal_string ~expected:"l.agda-lib: Bad library name: 'x y'"
        (error "name: x y\n"))
