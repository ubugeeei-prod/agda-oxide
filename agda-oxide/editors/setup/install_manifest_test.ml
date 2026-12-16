module Manifest = Editor_setup.Install_manifest

let describe, assert_eq, require = Test.(describe, assert_eq, require)

let manifest : Manifest.t =
  {
    editor = Editor_setup.Host_paths.Helix;
    assets = "0123abcd";
    server = "/Applications/Tools Folder/ag2o";
    entries =
      [
        File "/h/.config/helix/runtime/queries/agda/highlights.scm";
        Block { path = "/h/.config/helix/languages.toml"; comment = "#" };
        Member { path = "/h/settings.json"; keys = [ "lsp"; "ag2o"; "binary" ] };
        Extension { command = "code"; id = "agda-oxide.agda-oxide" };
      ];
  }

let () =
  describe "install manifests" @@ fun it ->
  it "should read back every entry it renders, including spaces in paths"
    (fun () ->
      assert_eq ~expected:(Ok manifest)
        (Manifest.parse (Manifest.render manifest)));
  it "should reject other files and unknown entries" (fun () ->
      require (Result.is_error (Manifest.parse "")) "accepted an empty file";
      require
        (Result.is_error (Manifest.parse "[language-server.ag2o]\n"))
        "accepted a foreign file";
      let unknown = Manifest.render manifest ^ "symlink\t/a\t/b\n" in
      require
        (Result.is_error (Manifest.parse unknown))
        "accepted an unknown entry";
      let editor =
        "ag2o editor manifest 1\neditor\tvi\nassets\tx\nserver\t/s\n"
      in
      require
        (Result.is_error (Manifest.parse editor))
        "accepted an unknown editor";
      let empty =
        "ag2o editor manifest 1\neditor\tzed\nassets\tx\nserver\t/s\n"
      in
      require
        (Result.is_ok (Manifest.parse empty))
        "rejected a manifest without entries")
