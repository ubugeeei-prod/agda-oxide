let assert_eq, require = Test.(assert_eq, require)
let path = "ch08_datatypes/ex03_indexed_vector.agda"

let source ?(options = "") ?(module_name = "ch08_datatypes.ex03_indexed_vector")
    header body =
  options
  ^ String.concat "" (List.map (fun line -> line ^ "\n") header)
  ^ "module " ^ module_name ^ " where\n" ^ body

let accept = [ "-- feature: data_types/indexed datatypes"; "-- expect: accept" ]

let error text =
  match text with
  | Error message -> message
  | Ok _ -> Test.fail "expected an error"

let parsed text =
  match Feature_case.parse ~path text with
  | Ok case -> case
  | Error message -> Test.fail message

let register it =
  it "should number every chapter of the manual in reading order" (fun () ->
      let chapters = Feature_case.chapters in
      assert_eq ~expected:50 (List.length chapters);
      assert_eq ~expected:"ch01_lexical_structure"
        (Feature_case.directory (List.hd chapters));
      assert_eq ~expected:"ch50_foreign_function_interface"
        (Feature_case.directory (List.nth chapters 49)));
  it "should select a chapter by number, directory, or page name" (fun () ->
      let data_types = List.nth Feature_case.chapters 7 in
      List.iter
        (fun filter -> require (Feature_case.selects filter data_types) filter)
        [
          "ch08"; "ch08_datatypes"; "ch08_data_types"; "datatypes"; "data_types";
        ];
      List.iter
        (fun filter ->
          require (not (Feature_case.selects filter data_types)) filter)
        [ "ch8"; "08"; "data"; "ch09"; "" ]);
  it "should parse an accepted case after its pragma" (fun () ->
      let case =
        parsed
          (source ~options:"{-# OPTIONS --without-K #-}\n\n"
             (accept @ [ "-- note: one"; "-- note: two" ])
             "open import Agda.Builtin.Nat\n")
      in
      assert_eq ~expected:"ch08_datatypes.ex03_indexed_vector" case.module_name;
      assert_eq ~expected:"ex03_indexed_vector" case.name;
      assert_eq ~expected:"indexed datatypes" case.topic;
      assert_eq ~expected:Feature_case.Accept case.expectation;
      assert_eq ~expected:[ "one"; "two" ] case.notes;
      assert_eq ~expected:[] case.imports);
  it "should parse a rejected case with its Agda error" (fun () ->
      let case =
        parsed
          (source
             [
               "-- feature: data_types/strict positivity";
               "-- expect: reject";
               "-- agda-error: not strictly positive";
             ]
             "")
      in
      assert_eq ~expected:(Feature_case.Reject "not strictly positive")
        case.expectation);
  it "should allow free comments inside the header block" (fun () ->
      let case =
        parsed
          (source
             [
               "-- feature: data_types/indexed datatypes";
               "-- Matching on one argument: a clause for each constructor.";
               "-- expect: accept";
               "-- `head` needs no case for [] when the case is";
               "-- valid: wrapped prose that starts with a word and a colon.";
             ]
             "")
      in
      assert_eq ~expected:Feature_case.Accept case.expectation;
      let bom = "\xef\xbb\xbf" ^ source accept "" in
      ignore (parsed bom));
  it "should allow free comments between the header and the module" (fun () ->
      ignore (parsed (source (accept @ [ ""; "-- Free commentary."; "" ]) "")));
  it "should accept parameters after the module name" (fun () ->
      let text =
        String.concat "\n" accept
        ^ "\nmodule ch08_datatypes.ex03_indexed_vector (A : Set) where\n"
      in
      ignore (parsed text));
  it "should reject malformed or incomplete headers" (fun () ->
      let rejects fragment text =
        let message = error (Feature_case.parse ~path text) in
        require
          (Test.contains message fragment)
          (Printf.sprintf "expected %S in %S" fragment message)
      in
      rejects "missing the -- feature:" (source [ "-- expect: accept" ] "");
      rejects "missing the -- expect:"
        (source [ "-- feature: data_types/x" ] "");
      rejects "unknown header key" (source (accept @ [ "-- agda_error: x" ]) "");
      rejects "malformed header line" (source (accept @ [ "-- note:" ]) "");
      rejects "malformed header line" (source (accept @ [ "--note: x" ]) "");
      rejects "more than one -- feature:"
        (source (accept @ [ "-- feature: data_types/y" ]) "");
      rejects "accept or reject"
        (source [ "-- feature: data_types/x"; "-- expect: maybe" ] "");
      rejects "needs -- agda-error:"
        (source [ "-- feature: data_types/x"; "-- expect: reject" ] "");
      rejects "has no -- agda-error:"
        (source (accept @ [ "-- agda-error: x" ]) "");
      ignore
        (parsed (source [ "-- feature: data-types/x"; "-- expect: accept" ] ""));
      ignore
        (parsed (source [ "-- feature: datatypes/x"; "-- expect: accept" ] ""));
      rejects "must start with data_types/"
        (source [ "-- feature: record_types/x"; "-- expect: accept" ] "");
      rejects "needs a topic"
        (source [ "-- feature: data_types/"; "-- expect: accept" ] "");
      rejects "expected module ch08_datatypes.ex03_indexed_vector"
        (source ~module_name:"data_types.indexed_vector" accept "");
      rejects "expected module"
        (source ~module_name:"ch08_datatypes.ex03_indexed_vectors" accept "");
      rejects "missing the -- feature:"
        "module ch08_datatypes.ex03_indexed_vector where\n");
  it "should reject paths outside the numbered layout" (fun () ->
      let rejects path =
        ignore (error (Feature_case.parse ~path (source accept "")))
      in
      List.iter rejects
        [
          "data_types/indexed_vector.agda";
          "ch08_datatypes/indexed_vector.agda";
          "ch8_data_types/ex03_indexed_vector.agda";
          "ch09_data_types/ex03_indexed_vector.agda";
          "ch51_extra/ex01_case.agda";
          "ch08_datatypes/ex00_zero.agda";
          "ch08_datatypes/ex03_Indexed.agda";
          "ch08_datatypes/ex03_indexed__vector.agda";
          "ch08_datatypes/ex03_indexed_vector.lagda";
          "ch08_datatypes/nested/ex03_indexed_vector.agda";
        ]);
  it "should resolve sibling imports transitively" (fun () ->
      let case path module_name imports =
        let body =
          String.concat ""
            (List.map
               (fun name -> "open import ch08_datatypes." ^ name ^ "\n")
               imports)
          ^ "open import Agda.Builtin.Nat\n"
        in
        match
          Feature_case.parse ~path
            (String.concat "\n" accept ^ "\nmodule " ^ module_name ^ " where\n"
           ^ body)
        with
        | Ok case -> case
        | Error message -> Test.fail message
      in
      let base =
        case "ch08_datatypes/ex01_base.agda" "ch08_datatypes.ex01_base" []
      in
      let middle =
        case "ch08_datatypes/ex02_middle.agda" "ch08_datatypes.ex02_middle"
          [ "ex01_base" ]
      in
      let top =
        case path "ch08_datatypes.ex03_indexed_vector"
          [ "ex02_middle"; "ex02_middle" ]
      in
      assert_eq ~expected:[ "ch08_datatypes/ex02_middle.agda" ] top.imports;
      assert_eq
        ~expected:
          (Ok
             [
               "ch08_datatypes/ex01_base.agda";
               "ch08_datatypes/ex02_middle.agda";
               path;
             ])
        (Feature_case.dependencies [ base; middle; top ] top);
      assert_eq ~expected:(Ok [ path ]) (Feature_case.dependencies [ top ] top);
      let absent =
        case path "ch08_datatypes.ex03_indexed_vector" [ "ex00_absent" ]
      in
      assert_eq ~expected:[] absent.imports);
  it "should reject imports of another chapter's cases" (fun () ->
      let text = source accept "open import ch09_recordtypes.ex01_pair\n" in
      require
        (Test.contains
           (error (Feature_case.parse ~path text))
           "another chapter")
        "cross-chapter import")
