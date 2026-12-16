let describe, require = Test.(describe, require)
let assert_eq, equal_int = Test.(assert_eq, equal_int)

module AgdaLib = Agda_lib
module OwningLibrary = Owning_library

let () =
  describe "owning library" @@ fun it ->
  (* An in-memory tree: library files by path, and directories with their
     parents and library file names. *)
  let tree ?(reads = ref 0) files directories =
    OwningLibrary.create
      {
        list_directory =
          (fun path ->
            incr reads;
            Ok
              (Option.map
                 (fun (parent, library_files) ->
                   { AgdaLib.path; parent; library_files })
                 (List.assoc_opt path directories)));
        read_library =
          (fun path ~limit ->
            equal_int ~expected:OwningLibrary.library_byte_limit limit;
            match List.assoc_opt path files with
            | Some text -> Ok (Source.of_string text)
            | None -> Error "no such file");
        list_subdirectories =
          (fun path ->
            Ok
              (List.filter_map
                 (fun (directory, _) ->
                   if String.equal (Filename.dirname directory) path then
                     Some (Filename.basename directory)
                   else None)
                 directories));
      }
  in
  let failure = function
    | Check.Library_error message, [] -> message
    | _ -> Test.fail "expected a library error"
  in
  it "should give a module the flags and includes of the nearest library"
    (fun () ->
      let reads = ref 0 in
      let libraries =
        tree ~reads
          [ ("/p/p.agda-lib", "name: p\ninclude: src other\nflags: --safe\n") ]
          [
            ("/p", (None, [ "p.agda-lib" ]));
            ("/p/src", (Some "/p", []));
            ("/p/src/A", (Some "/p/src", []));
          ]
      in
      let resolved = OwningLibrary.resolve libraries ~module_name:"Root" in
      assert_eq
        ~expected:
          ( Check.Library { file = "/p/p.agda-lib"; flags = [ "--safe" ] },
            [ "/p/src"; "/p/other" ] )
        (resolved "/p/src/Root.agda");
      (* A sibling module reuses the walk; another directory shares /p. *)
      ignore (resolved "/p/src/Other.agda");
      equal_int ~expected:2 !reads;
      ignore
        (OwningLibrary.resolve libraries ~module_name:"A.B" "/p/src/A/B.agda");
      equal_int ~expected:3 !reads);
  it "should give a module outside every library no library" (fun () ->
      let libraries = tree [] [ ("/t", (None, [])) ] in
      assert_eq ~expected:(Check.No_library, [])
        (OwningLibrary.resolve libraries ~module_name:"T" "/t/T.agda"));
  it "should add the includes of the libraries it depends on, in order"
    (fun () ->
      let libraries =
        tree
          [
            ("/ws/app/app.agda-lib", "name: app\ninclude: .\ndepend: base\n");
            ("/ws/base/base.agda-lib", "name: base-1.0\ninclude: src\n");
          ]
          [
            ("/ws", (None, []));
            ("/ws/app", (Some "/ws", [ "app.agda-lib" ]));
            ("/ws/base", (Some "/ws", [ "base.agda-lib" ]));
          ]
      in
      assert_eq
        ~expected:[ "/ws/app/."; "/ws/base/src" ]
        (snd
           (OwningLibrary.resolve libraries ~module_name:"App"
              "/ws/app/App.agda")));
  it "should report Agda's library errors" (fun () ->
      let libraries =
        tree
          [
            ("/q/A/q.agda-lib", "name: q\n");
            ("/r/a.agda-lib", "");
            ("/r/b.agda-lib", "");
            ("/s/s.agda-lib", "  x\n");
          ]
          [
            ("/q/A", (Some "/q", [ "q.agda-lib" ]));
            ("/r", (None, [ "a.agda-lib"; "b.agda-lib" ]));
            ("/s", (None, [ "s.agda-lib" ]));
            ("/u", (None, [ "u.agda-lib" ]));
          ]
      in
      let message ~module_name path =
        failure (OwningLibrary.resolve libraries ~module_name path)
      in
      let contains text fragment = require (Test.contains text fragment) text in
      contains (message ~module_name:"A.B" "/q/A/B.agda") "[LibTooFarDown]";
      contains (message ~module_name:"R" "/r/R.agda") "only one .agda-lib file";
      contains (message ~module_name:"S" "/s/S.agda") "/s/s.agda-lib:1:";
      contains
        (message ~module_name:"U" "/u/U.agda")
        "Failed to read library file /u/u.agda-lib.\nReason: no such file")
