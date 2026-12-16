let describe, assert_eq, require = Test.(describe, assert_eq, require)

let () =
  describe "inventory" @@ fun it ->
  let workspace action =
    Exec.with_directory (fun root -> Exec.in_directory root action)
  in
  let write path =
    Exec.make_directories (Filename.dirname path);
    Exec.write_file path ""
  in
  it "should list files in path order and skip build and Git directories"
    (fun () ->
      workspace (fun () ->
          List.iter write
            [
              "lib/b/b.ml";
              "lib/a/a.ml";
              "lib/a/_build/x.ml";
              "lib/.git/config";
              "lib/a/__pycache__/x.pyc";
            ];
          assert_eq
            ~expected:[ "lib/a/a.ml"; "lib/b/b.ml" ]
            (Inventory.files "lib");
          assert_eq ~expected:[ "lib/a/a.ml" ] (Inventory.files "lib/a/a.ml")));
  it "should distinguish generated infoview data from authored modules"
    (fun () ->
      let bridge = "agda-oxide/editors/infoview/bridge/" in
      assert_eq ~expected:false
        (Inventory.implementation (bridge ^ "infoview_assets.ml"));
      assert_eq ~expected:true (Inventory.implementation (bridge ^ "bridge.ml"));
      assert_eq ~expected:true
        (Inventory.implementation "lib/infoview_assets.ml"));
  it "should leave the pinned fixture trees to their own checks" (fun () ->
      workspace (fun () ->
          write ".x/fixtures/git/a.agda";
          write ".x/tool.ml";
          assert_eq ~expected:[ ".x/tool.ml" ] (Inventory.files ".x")));
  it "should name implementations and their tests" (fun () ->
      workspace (fun () ->
          List.iter write
            [ "lib/a.ml"; "lib/a_test.ml"; "lib/b.ml"; "lib/c.ml" ];
          write "lib/c_test.sh";
          require (Inventory.implementation "lib/a.ml") "a.ml";
          require (not (Inventory.implementation "lib/a_test.ml")) "a_test.ml";
          require (not (Inventory.implementation "lib/a.mli")) "a.mli";
          require (Inventory.tested "lib/a.ml") "a.ml has a test";
          require (not (Inventory.tested "lib/b.ml")) "b.ml has no test";
          require (Inventory.tested "lib/c.ml") "c.ml has a test script";
          assert_eq ~expected:"lib/a.agda"
            (Inventory.with_extension ".agda" "lib/a.ml")))
