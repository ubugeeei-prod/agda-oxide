let describe, assert_eq, require = Test.(describe, assert_eq, require)

let () =
  describe "fixture rules" @@ fun it ->
  let case path module_name imports =
    let header =
      "-- feature: data_types/indexed datatypes\n-- expect: accept\n"
    in
    let body =
      String.concat ""
        (List.map
           (fun name -> "open import ch08_datatypes." ^ name ^ "\n")
           imports)
    in
    match
      Feature_case.parse ~path
        (header ^ "module " ^ module_name ^ " where\n" ^ body)
    with
    | Ok case -> case
    | Error message -> Test.fail message
  in
  let base =
    case "ch08_datatypes/ex01_base.agda" "ch08_datatypes.ex01_base" []
  in
  let top =
    case "ch08_datatypes/ex02_top.agda" "ch08_datatypes.ex02_top"
      [ "ex01_base" ]
  in
  let rules = function Ok text -> text | Error message -> Test.fail message in
  let count text fragment =
    let length = String.length fragment in
    let rec go position found =
      if position + length > String.length text then found
      else if String.sub text position length = fragment then
        go (position + 1) (found + 1)
      else go (position + 1) found
    in
    go 0 0
  in
  it "should give each feature case its imports and each chapter one check"
    (fun () ->
      let text = rules (Fixture_rules.feature [ base; top ]) in
      assert_eq ~expected:2 (count text "(targets ");
      assert_eq ~expected:2 (count text "(with-stdout-to\n   %{null}");
      require
        (Test.contains text
           "(targets ch08_datatypes.ex02_top.outcome)\n\
           \ (deps\n\
           \  (sandbox always)\n\
           \  ../owned/features/ch08_datatypes/ex01_base.agda\n\
           \  ../owned/features/ch08_datatypes/ex02_top.agda)")
        "the dependent case lists its import first";
      assert_eq ~expected:1 (count text "(rule\n (alias ch08_datatypes)");
      require
        (Test.contains text
           "   %{dep:ch08_datatypes.ex01_base.outcome}\n\
           \   %{dep:ch08_datatypes.ex02_top.outcome})))")
        "the chapter check reads both outcomes");
  it "should check all three dump snapshots in one sandbox per fixture"
    (fun () ->
      let text =
        rules
          (Fixture_rules.dump ~features:[ base ]
             ~owned:[ "nat.agda"; "sibling_builtins/Agda/Primitive.agda" ])
      in
      assert_eq ~expected:3 (count text "(rule\n");
      assert_eq ~expected:3 (count text "(sandbox always)");
      assert_eq ~expected:3 (count text "%{exe:../dump_test.exe}");
      List.iter
        (fun dump -> assert_eq ~expected:3 (count text ("    " ^ dump ^ " ")))
        [ "lossless"; "hir"; "clif" ];
      List.iter
        (fun snapshot ->
          require
            (Test.contains text ("(glob_files ../.snap/" ^ snapshot ^ ")"))
            snapshot)
        [
          "lossless/ch08_datatypes/ex01_base.snap";
          "semantic/owned/nat.snap";
          "aot/sibling_builtins_Agda/Primitive.snap";
        ];
      require
        (Test.contains text "(glob_files ../owned/*.agda)")
        "a top-level fixture may import its siblings";
      require
        (Test.contains text
           "(glob_files_rec ../owned/sibling_builtins/Agda/*.agda)")
        "a nested fixture may import below its directory";
      require
        (Test.contains text "    sibling_builtins/Agda:.\n")
        "a nested fixture includes its directory and the root");
  it "should run each JavaScript conformance case against its own snapshot"
    (fun () ->
      let text =
        Fixture_rules.javascript
          [
            "web/playground/examples/03_algorithms/sorting.agda";
            ".x/fixtures/owned/nat.agda";
          ]
      in
      assert_eq ~expected:2 (count text "(rule\n");
      require
        (Test.contains text
           "(glob_files \
            ../.snap/javascript/playground_03_algorithms/sorting.snap)")
        "an example's snapshot is grouped by its chapter";
      require
        (Test.contains text
           "%{dep:../../../web/playground/examples/03_algorithms/sorting.agda}\n\
           \   playground_03_algorithms/sorting)")
        "the run names its source and its case";
      require
        (Test.contains text "   owned/nat)")
        "an owned fixture is in the owned group");
  it "should emit nothing for no fixtures" (fun () ->
      assert_eq ~expected:(Ok "") (Fixture_rules.dump ~features:[] ~owned:[]);
      assert_eq ~expected:(Ok "") (Fixture_rules.feature []);
      assert_eq ~expected:"" (Fixture_rules.javascript []))
