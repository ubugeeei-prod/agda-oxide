module AgdaLib = Agda_lib

let describe, assert_eq, equal_string, require =
  Test.(describe, assert_eq, equal_string, require)

let () =
  describe "agda_lib" @@ fun it ->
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
        (error "name: x y\n"));
  let listing directories path =
    match List.assoc_opt path directories with
    | Some (parent, library_files) ->
        Ok (Some { AgdaLib.path; parent; library_files })
    | None -> Ok None
  in
  it "should resolve dependencies by name as Agda's findLib' does" (fun () ->
      let library text = parse text in
      let known =
        [
          ("/l/a/a.agda-lib", library "name: a-1\ndepend: c\n");
          ("/l/a2/a.agda-lib", library "name: a-02\n");
          ("/l/a3/a.agda-lib", library "name: a-2\n");
          ("/l/c/c.agda-lib", library "name: c\ndepend: a-1\n");
          ("/l/d/d.agda-lib", library "name: d\n");
          ("/l/d2/d.agda-lib", library "name: d\n");
        ]
      in
      let files text =
        match AgdaLib.dependencies ~known (library text) with
        | Ok (found, missing) ->
            String.concat " "
              (List.map fst found
              @ if missing = [] then [] else "missing" :: missing)
        | Error error -> AgdaLib.resolve_error_message error
      in
      (* An exact version, leading zeros aside. [a-1] needs [c], which
         needs [a-1] again: each library is resolved once. *)
      equal_string ~expected:"/l/a/a.agda-lib /l/c/c.agda-lib"
        (files "depend: a-01\n");
      (* [a] alone picks the highest version, where [a-02] and [a-2] tie. *)
      require
        (Test.contains (files "depend: a\n") "Ambiguous library 'a'")
        (files "depend: a\n");
      require
        (Test.contains (files "depend: d\n") "/l/d2/d.agda-lib")
        (files "depend: d\n");
      equal_string ~expected:"/l/c/c.agda-lib /l/a/a.agda-lib"
        (files "depend: c\n");
      (* An unknown name is skipped and reported, and the rest resolve. *)
      equal_string ~expected:"/l/c/c.agda-lib /l/a/a.agda-lib missing e f"
        (files "depend: e, c, f\n");
      equal_string ~expected:"" (files "name: z\n"));
  it "should find the nearest library file above a directory" (fun () ->
      let list =
        listing
          [
            ("/r/lib/A/B", (Some "/r/lib/A", []));
            ("/r/lib/A", (Some "/r/lib", []));
            ("/r/lib", (Some "/r", [ "x.agda-lib" ]));
            ("/r", (None, [ "y.agda-lib" ]));
          ]
      in
      assert_eq
        ~expected:(Ok (Some { AgdaLib.file = "/r/lib/x.agda-lib"; above = 2 }))
        (AgdaLib.locate ~list "/r/lib/A/B"));
  it "should stop without a library at the root or an unreadable directory"
    (fun () ->
      let list = listing [ ("/a", (None, [])) ] in
      assert_eq ~expected:(Ok None) (AgdaLib.locate ~list "/a");
      assert_eq ~expected:(Ok None) (AgdaLib.locate ~list "/b"));
  it "should reject a directory with several library files" (fun () ->
      let list = listing [ ("/a", (None, [ "z.agda-lib"; "b.agda-lib" ])) ] in
      match AgdaLib.locate ~list "/a" with
      | Error error ->
          equal_string
            ~expected:
              "The project root /a\n\
               may contain only one .agda-lib file, but I found several:\n\
               - b.agda-lib\n\
               - z.agda-lib"
            (AgdaLib.locate_error_message error)
      | Ok _ -> Test.fail "accepted two library files");
  it "should require the library file above the module's root" (fun () ->
      let owner = { AgdaLib.file = "/r/A/x.agda-lib"; above = 1 } in
      assert_eq ~expected:None (AgdaLib.too_far_down owner ~module_name:"A.B");
      assert_eq
        ~expected:
          (Some
             "[LibTooFarDown] An .agda-lib file for A.B.C\n\
              must not be located in the directory /r/A")
        (AgdaLib.too_far_down owner ~module_name:"A.B.C"))
