module AgdaLib = Agda_lib

let describe, assert_eq, equal_string = Test.(describe, assert_eq, equal_string)

let () =
  describe "library owner" @@ fun it ->
  let listing directories path =
    match List.assoc_opt path directories with
    | Some (parent, library_files) ->
        Ok (Some { AgdaLib.path; parent; library_files })
    | None -> Ok None
  in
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
