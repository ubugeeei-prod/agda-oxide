let describe, assert_eq = Test.(describe, assert_eq)

let () =
  describe "test modules" @@ fun it ->
  let read ?(includes = []) ?(files = []) text =
    Test_modules.read ~files
      ~read:(fun path ->
        if path = "lib/x/dune" then text else List.assoc path includes)
      "lib/x/dune"
  in
  (* Check the stanza [text] in lib/x/ over sources given as text. *)
  let check text sources =
    Exec.with_directory (fun directory ->
        Exec.in_directory directory (fun () ->
            Exec.make_directories "lib/x";
            let files =
              List.map
                (fun (name, source) ->
                  let path = "lib/x/" ^ name in
                  Exec.write_file path source;
                  path)
                sources
            in
            Result.bind (read ~files text)
              (Test_modules.check ~references:Source_audit.references)))
  in
  let never_runs message =
    Error
      ("test modules that no root of their stanza reaches:\nlib/x/dune: test "
     ^ message)
  in
  it "should accept a module that its root registers" (fun () ->
      assert_eq ~expected:(Ok 2)
        (check "(test (name a_test) (modules a_test b_test))"
           [
             ("a_test.ml", "let () = Test.describe \"a\" B_test.register\n");
             ("b_test.ml", "let register it = it\n");
           ]));
  it "should reject a module that nothing refers to" (fun () ->
      assert_eq
        ~expected:(never_runs "a_test never runs b_test, c_test")
        (check "(test (name a_test) (modules a_test b_test c_test))"
           [
             ("a_test.ml", "(* B_test.register *) let name = \"C_test\"\n");
             ("b_test.ml", "let register = C_test.register\n");
             ("c_test.ml", "let register = B_test.register\n");
           ]));
  it "should reach a module through another test module" (fun () ->
      assert_eq ~expected:(Ok 3)
        (check "(test (name a_test) (modules a_test b_test c_test))"
           [
             ("a_test.ml", "module B = B_test\n");
             ("b_test.ml", "let cases = C_test.(first, second)\n");
             ("c_test.ml", "let first = 1 let second = 2\n");
           ]));
  it "should start from every root of a tests stanza" (fun () ->
      let sources =
        [
          ("a_test.ml", "");
          ("b_test.ml", "let () = C_test.run ()\n");
          ("c_test.ml", "let run () = ()\n");
        ]
      in
      assert_eq ~expected:(Ok 3)
        (check "(tests (names a_test b_test) (modules a_test b_test c_test))"
           sources);
      assert_eq
        ~expected:(never_runs "a_test never runs b_test, c_test")
        (check "(test (name a_test) (modules a_test b_test c_test))" sources));
  it "should not take a local module of the same name for a reference"
    (fun () ->
      assert_eq
        ~expected:(never_runs "a_test never runs b_test")
        (check "(test (name a_test) (modules a_test b_test))"
           [
             ( "a_test.ml",
               "module B_test = struct let run = 1 end\nlet x = B_test.run\n" );
             ("b_test.ml", "let run = 2\n");
           ]));
  it "should reach a generated module, but nothing through it" (fun () ->
      let rule = "(rule (target b_test.ml) (action (run gen)))" in
      let sources =
        [ ("a_test.ml", "module B = B_test\n"); ("c_test.ml", "") ]
      in
      assert_eq ~expected:(Ok 2)
        (check (rule ^ "(test (name a_test) (modules a_test b_test))") sources);
      assert_eq
        ~expected:(never_runs "a_test never runs c_test")
        (check
           (rule ^ "(test (name a_test) (modules a_test b_test c_test))")
           sources));
  it "should read stanzas from included files and nested directories" (fun () ->
      let stanza root path =
        {
          Test_modules.dune = "lib/x/dune";
          roots = [ root ];
          modules = [ (root, File path) ];
        }
      in
      let files = [ "lib/x/a_test.ml"; "lib/x/in/b_test.ml" ] in
      assert_eq
        ~expected:
          (Ok
             [
               stanza "a_test" "lib/x/a_test.ml";
               stanza "b_test" "lib/x/in/b_test.ml";
             ])
        (read ~files
           ~includes:
             [
               ( "lib/x/tests.dune",
                 "(test (name a_test) (modules a_test))\n\
                  (test (name b_test) (modules b_test))" );
             ]
           "(include_subdirs unqualified) (include tests.dune)");
      assert_eq
        ~expected:(Ok [ stanza "b_test" "lib/x/in/b_test.ml" ])
        (read ~files "(subdir in (test (name b_test) (modules B_test)))"));
  it "should refuse a stanza whose modules it cannot tell" (fun () ->
      let files = [ "lib/x/a_test.ml"; "lib/x/in/b_test.ml" ] in
      let unlisted =
        Error "lib/x/dune: a test stanza must list its modules by name"
      in
      List.iter
        (fun (expected, text) -> assert_eq ~expected (read ~files text))
        [
          (unlisted, "(test (name a_test))");
          (unlisted, "(test (name a_test) (modules :standard))");
          (unlisted, "(test (name a_test) (modules (:standard \\ b)))");
          ( Error "lib/x/dune: no source for the test module b_test",
            "(test (name a_test) (modules a_test b_test))" );
        ])
