let describe, require, equal_string = Test.(describe, require, equal_string)
let failf = Test.failf

let () =
  describe "library" @@ fun it ->
  it "should ensure that every embedded module lexes and parses" (fun () ->
      List.iter
        (fun name ->
          match Library.find name with
          | None -> failf "%s is listed but has no source" name
          | Some text ->
              let tokens = Lex.scan (Source.of_string text) in
              require
                (not (Lex.has_errors tokens))
                (name ^ " has lexical errors");
              let file = Parse.parse tokens in
              (match Parse.header file with
              | Some (header, _) ->
                  equal_string ~expected:name (Parse.name_text tokens header)
              | None -> failf "%s has no module header" name);
              require (Parse.declarations file <> []) (name ^ " is empty"))
        Library.names);
  it "should ensure that unknown modules are not invented" (fun () ->
      List.iter
        (fun name ->
          require (Library.find name = None) (name ^ " unexpectedly resolved"))
        [
          ""; "Agda.Builtin.Missing"; "Agda.Builtin.Nas"; "Agda.Builtin.Nat\000";
        ]);
  it "should ensure that the builtin set is explicit" (fun () ->
      List.iter
        (fun name ->
          require (List.mem name Library.names) (name ^ " is not embedded"))
        [
          "Agda.Builtin.Bool";
          "Agda.Primitive.Cubical";
          "Agda.Builtin.Cubical.Path";
          "Agda.Builtin.Cubical.HCompU";
          "Agda.Builtin.Cubical.Equiv";
          "Agda.Builtin.Cubical.Glue";
          "Agda.Builtin.Nat";
          "Agda.Builtin.List";
          "Agda.Builtin.Maybe";
          "Agda.Builtin.Equality";
          "Agda.Builtin.Equality.Erase";
          "Agda.Builtin.TrustMe";
          "Agda.Builtin.Equality.Rewrite";
          "Agda.Builtin.Unit";
          "Agda.Builtin.Sigma";
          "Agda.Builtin.Strict";
          "Agda.Builtin.Char.Properties";
          "Agda.Builtin.String.Properties";
          "Agda.Builtin.Word";
          "Agda.Builtin.Word.Properties";
          "Agda.Builtin.Size";
        ]);
  let check name source =
    Test.assert_eq ~expected:(Some source) (Library.find name)
  in
  Builtin_types_test.register ~check it;
  Builtin_scalars_test.register ~check it;
  Builtin_reflection_test.register ~check it;
  Builtin_cubical_test.register ~check it
