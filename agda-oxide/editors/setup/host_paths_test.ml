module Paths = Editor_setup.Host_paths

let describe, equal_string, require, assert_eq =
  Test.(describe, equal_string, require, assert_eq)

let resolve ?prefix platform variables =
  match
    Paths.resolve ~platform ~prefix (fun name -> List.assoc_opt name variables)
  with
  | Ok paths -> paths
  | Error Missing_home -> Test.fail "expected a home"

let () =
  describe "editor host paths" @@ fun it ->
  it "should name every editor and accept its aliases" (fun () ->
      List.iter
        (fun editor ->
          assert_eq ~expected:(Some editor)
            (Paths.editor_of_name (Paths.editor_name editor)))
        Paths.editors;
      assert_eq ~expected:(Some Paths.Vscode) (Paths.editor_of_name "code");
      assert_eq ~expected:(Some Paths.Neovim) (Paths.editor_of_name "nvim");
      assert_eq ~expected:(Some Paths.Helix) (Paths.editor_of_name "hx");
      assert_eq ~expected:None (Paths.editor_of_name "vim"));
  it "should map OCaml's system names to platforms" (fun () ->
      assert_eq ~expected:Paths.Macos (Paths.platform_of_system "macosx");
      assert_eq ~expected:Paths.Linux (Paths.platform_of_system "linux");
      assert_eq ~expected:Paths.Linux (Paths.platform_of_system "freebsd");
      assert_eq ~expected:Paths.Windows (Paths.platform_of_system "mingw64"));
  it "should use the XDG defaults on Linux and respect absolute overrides"
    (fun () ->
      let paths = resolve Paths.Linux [ ("HOME", "/home/a") ] in
      equal_string ~expected:"/home/a/.config/nvim" (Paths.neovim_config paths);
      equal_string
        ~expected:"/home/a/.local/share/nvim/site/pack/ag2o/start/ag2o"
        (Paths.neovim_package paths);
      equal_string ~expected:"/home/a/.local/share/ag2o/editors/helix.manifest"
        (Paths.manifest paths Paths.Helix);
      let paths =
        resolve Paths.Linux
          [
            ("HOME", "/home/a");
            ("XDG_CONFIG_HOME", "/xdg/config");
            ("XDG_DATA_HOME", "relative/data");
          ]
      in
      equal_string ~expected:"/xdg/config/helix" (Paths.helix_config paths);
      equal_string ~expected:"/xdg/config/zed" (Paths.zed_config paths);
      equal_string ~expected:"/home/a/.local/share/ag2o" (Paths.ag2o_data paths);
      equal_string ~expected:"/xdg/config/Code/User/settings.json"
        (List.hd (Paths.vscode_variants paths)).settings);
  it "should keep VS Code and ag2o data in Application Support on macOS"
    (fun () ->
      let paths = resolve Paths.Macos [ ("HOME", "/Users/a") ] in
      let code = List.hd (Paths.vscode_variants paths) in
      equal_string
        ~expected:"/Users/a/Library/Application Support/Code/User/settings.json"
        code.settings;
      equal_string ~expected:"/Users/a/.vscode/extensions" code.extensions;
      equal_string ~expected:"/Users/a/Library/Application Support/ag2o"
        (Paths.ag2o_data paths);
      equal_string ~expected:"/Users/a/.config/nvim" (Paths.neovim_config paths);
      assert_eq
        ~expected:[ "code"; "code-insiders"; "codium"; "cursor" ]
        (List.map
           (fun (variant : Paths.vscode_variant) -> variant.command)
           (Paths.vscode_variants paths)));
  it "should use the roaming and local application data on Windows" (fun () ->
      let paths =
        resolve Paths.Windows
          [
            ("USERPROFILE", "C:\\Users\\a");
            ("APPDATA", "D:\\Roaming");
            ("HOME", "/ignored");
          ]
      in
      equal_string ~expected:"D:\\Roaming\\helix" (Paths.helix_config paths);
      equal_string ~expected:"C:\\Users\\a\\AppData\\Local\\nvim"
        (Paths.neovim_config paths);
      equal_string
        ~expected:
          "C:\\Users\\a\\AppData\\Local\\nvim-data\\site\\pack\\ag2o\\start\\ag2o"
        (Paths.neovim_package paths);
      equal_string ~expected:"D:\\Roaming\\Code\\User\\settings.json"
        (List.hd (Paths.vscode_variants paths)).settings);
  it "should prefer Emacs's own init files in its search order" (fun () ->
      let paths = resolve Paths.Linux [ ("HOME", "/h") ] in
      assert_eq
        ~expected:
          [
            "/h/.emacs.el";
            "/h/.emacs";
            "/h/.emacs.d/init.el";
            "/h/.config/emacs/init.el";
          ]
        (Paths.emacs_init_files paths));
  it "should ignore every variable under a prefix and require a home" (fun () ->
      let paths =
        resolve ~prefix:"/stage" Paths.Linux
          [ ("HOME", "/home/a"); ("XDG_CONFIG_HOME", "/xdg") ]
      in
      equal_string ~expected:"/stage" paths.home;
      equal_string ~expected:"/stage/.config/helix" (Paths.helix_config paths);
      require
        (Paths.resolve ~platform:Paths.Linux ~prefix:None (fun _ -> None)
        = Error Paths.Missing_home)
        "a missing HOME resolved";
      require
        (Paths.resolve ~platform:Paths.Linux ~prefix:None (fun _ ->
             Some "relative")
        = Error Paths.Missing_home)
        "a relative HOME resolved")
