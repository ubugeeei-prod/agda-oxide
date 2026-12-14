let describe, assert_eq, require = Test.(describe, assert_eq, require)

let library ?(depends = []) base =
  let text =
    Printf.sprintf "name: ag2o-%s\ninclude: .\nflags: --safe --without-K\n%s"
      base
      (if depends = [] then ""
       else "depend: " ^ String.concat " " depends ^ "\n")
  in
  match Agda_library.parse ~directory:("lib/agda/" ^ base) text with
  | Ok library -> library
  | Error message -> Test.fail message

let rejected text expected =
  match Agda_library.parse ~directory:"lib/agda/markdown" text with
  | Ok _ -> Test.fail "accepted an invalid library file"
  | Error message -> require (Test.contains message expected) message

let names (resolved : (Agda_library.t * Agda_library.t list) list) =
  List.map
    (fun ((library : Agda_library.t), dependencies) ->
      ( library.name,
        List.map (fun (other : Agda_library.t) -> other.name) dependencies ))
    resolved

let failure libraries =
  match Agda_library.closure libraries with
  | Ok _ -> Test.fail "accepted an invalid inventory"
  | Error message -> message

let () =
  describe "agda library" @@ fun it ->
  it "should read the name, file and dependencies of a library" (fun () ->
      let markdown = library ~depends:[ "ag2o-prelude" ] "markdown" in
      assert_eq ~expected:"ag2o-markdown" markdown.name;
      assert_eq ~expected:"lib/agda/markdown/markdown.agda-lib" markdown.file;
      assert_eq ~expected:[ "ag2o-prelude" ] markdown.depends);
  it "should reject names, includes and flags outside the layout" (fun () ->
      rejected "name: markdown\ninclude: .\nflags: --safe\n"
        "name markdown; expected ag2o-markdown";
      rejected "include: .\nflags: --safe\n" "missing name";
      rejected "name: ag2o-markdown\ninclude: src\nflags: --safe\n"
        "the only include must be .";
      rejected "name: ag2o-markdown\ninclude: .\nflags: --without-K\n"
        "flags must contain --safe";
      rejected "name: ag2o-markdown\ninclude: .\nflags: --safe\ncolour: red\n"
        "unknown fields: colour");
  it "should order dependencies first and visit a shared one once" (fun () ->
      let prelude = library "prelude" in
      let markdown = library ~depends:[ "ag2o-prelude" ] "markdown" in
      let site = library ~depends:[ "ag2o-markdown"; "ag2o-prelude" ] "site" in
      match Agda_library.closure [ site; prelude; markdown ] with
      | Error message -> Test.fail message
      | Ok resolved ->
          assert_eq
            ~expected:
              [
                ("ag2o-site", [ "ag2o-prelude"; "ag2o-markdown" ]);
                ("ag2o-prelude", []);
                ("ag2o-markdown", [ "ag2o-prelude" ]);
              ]
            (names resolved));
  it "should reject cycles, unknown dependencies and duplicate names" (fun () ->
      let a = library ~depends:[ "ag2o-b" ] "a" in
      let b = library ~depends:[ "ag2o-a" ] "b" in
      let message = failure [ a; b ] in
      require
        (Test.contains message "dependency cycle: ag2o-a -> ag2o-b -> ag2o-a")
        message;
      let message = failure [ library ~depends:[ "ag2o-missing" ] "a" ] in
      require
        (Test.contains message "unknown library ag2o-missing in ag2o-a")
        message;
      let message = failure [ library "a"; library "a" ] in
      require (Test.contains message "duplicate library name: ag2o-a") message);
  it "should list every library file in a libraries file" (fun () ->
      assert_eq
        ~expected:
          "lib/agda/prelude/prelude.agda-lib\n\
           lib/agda/markdown/markdown.agda-lib\n"
        (Agda_library.libraries_file
           [ library "prelude"; library ~depends:[ "ag2o-prelude" ] "markdown" ]))
