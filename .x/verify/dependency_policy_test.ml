let describe, assert_eq = Test.(describe, assert_eq)

let libraries files =
  Dependency_policy.check_libraries
    ~read:(fun path -> List.assoc path files)
    (List.map fst files)

let report files =
  match libraries files with
  | Ok policy -> Dependency_policy.check_report policy
  | Error message -> Test.fail message

let () =
  describe "dependency policy" @@ fun it ->
  it "should audit the library dependencies of a static include" (fun () ->
      let check fragment =
        Dependency_policy.check_libraries
          ~read:(function
            | "lib/dune" -> "(include parts/build.dune)"
            | "lib/parts/build.dune" -> fragment
            | path -> Test.fail path)
          [ "lib/dune" ]
      in
      assert_eq
        ~expected:(Error "forbidden library direction: a -> missing (lib/dune)")
        (check "(library (name a) (libraries missing))");
      assert_eq ~expected:(Error "nested Dune include: lib/parts/build.dune")
        (check "(include build.dune)"));
  it "should resolve a later public declaration by its public name" (fun () ->
      let check =
        report
          [
            ("agda-oxide/dune", "(library (name app) (libraries shared))");
            ("lib/text/dune", "(library (name local) (public_name shared))");
          ]
      in
      let dependency name =
        check
          (Printf.sprintf
             "((source_dir agda-oxide) (external_deps ((%s required))))" name)
      in
      assert_eq ~expected:(Ok ()) (dependency "shared");
      assert_eq ~expected:(Error "forbidden external OCaml dependency: local")
        (dependency "local"));
  it "should preserve the first reported failure across nested declarations"
    (fun () ->
      let earlier = "(library (name first) (libraries missing))" in
      let nested =
        "(subdir nested (library (name second) (libraries absent)) (library \
         (name third) (libraries unknown)))"
      in
      assert_eq
        ~expected:
          (Error "forbidden library direction: third -> unknown (lib/b/dune)")
        (libraries [ ("lib/a/dune", earlier); ("lib/b/dune", nested) ]));
  it "should scope private names to their directory even for tests" (fun () ->
      let check = report [ ("lib/text/dune", "(library (name helper))") ] in
      let dependency directory =
        check
          (Printf.sprintf
             "(tests ((source_dir %s) (external_deps ((helper required)))))"
             directory)
      in
      assert_eq ~expected:(Ok ()) (dependency "lib/text");
      assert_eq ~expected:(Error "forbidden external OCaml dependency: helper")
        (dependency "lib/text/other"));
  it "should keep test and directory permissions local to each report group"
    (fun () ->
      let check = report [] in
      let tests = "(tests ((external_deps ((qcheck-core required)))))" in
      let dev =
        "((source_dir .x/verify) (external_deps ((compiler-libs.common \
         required))))"
      in
      List.iter
        (fun name ->
          let text =
            Printf.sprintf "(%s %s (external_deps ((%s required))))" tests dev
              name
          in
          assert_eq
            ~expected:(Error ("forbidden external OCaml dependency: " ^ name))
            (check text))
        [ "qcheck-core"; "compiler-libs.common" ]);
  it "should require an owned library for internal dependencies" (fun () ->
      let check = report [] in
      assert_eq ~expected:(Ok ()) (check "(external_deps ((unix required)))");
      assert_eq
        ~expected:(Error "forbidden internal OCaml dependency: unix (lib/text)")
        (check
           "((source_dir lib/text) (external_deps ()) (internal_deps ((unix \
            required))))"));
  it "should reject malformed entries and reports without external declarations"
    (fun () ->
      let check = report [] in
      List.iter
        (fun (text, message) ->
          assert_eq ~expected:(Error message) (check text))
        [
          ( "(internal_deps ())",
            "dependency report contained no dependency declarations" );
          ("(external_deps wrong)", "invalid external dependency report");
          ("(external_deps (wrong))", "invalid external dependency entry");
          ("(internal_deps wrong)", "invalid internal dependency report");
          ("(internal_deps (wrong))", "invalid internal dependency entry");
          ( "(external_deps ((unix optional)))",
            "forbidden external OCaml dependency: unix" );
        ]);
  it "should check the library direction in both declarations and reports"
    (fun () ->
      let app = ("agda-oxide/dune", "(library (name app) (public_name app))") in
      let generic =
        ("lib/text/dune", "(library (name text) (libraries app))")
      in
      assert_eq
        ~expected:
          (Error "forbidden library direction: text -> app (lib/text/dune)")
        (libraries [ generic; app ]);
      let check = report [ app ] in
      assert_eq
        ~expected:(Error "forbidden internal OCaml dependency: app (lib/text)")
        (check
           "((source_dir lib/text) (external_deps ()) (internal_deps ((app \
            required))))"))
