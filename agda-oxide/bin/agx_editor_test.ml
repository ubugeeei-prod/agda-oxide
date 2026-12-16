let equal_string, require = Test.(equal_string, require)

let executable, run_with_exit, containing =
  Agx_process_test.(executable, run_with_exit, containing)

(* Every run sees only a temporary home and an empty search path, so the test
   never reaches the real configuration or a real editor. *)
let isolated home =
  Exec.environment_with
    [
      ("HOME", Some home);
      ("USERPROFILE", Some home);
      ("XDG_CONFIG_HOME", None);
      ("XDG_DATA_HOME", None);
      ("APPDATA", None);
      ("LOCALAPPDATA", None);
      ("PATH", Some (Filename.concat home "bin"));
      ("NO_COLOR", Some "1");
    ]

let file home path = Filename.concat home path

let register it =
  it "should set up detected editors idempotently and uninstall them exactly"
    (fun () ->
      Exec.with_directory (fun home ->
          let environment = isolated home in
          let editor code arguments =
            run_with_exit ~environment code ("editor" :: arguments)
          in
          Exec.make_directories (file home "bin");
          Exec.make_directories (file home ".config/helix");
          let languages = file home ".config/helix/languages.toml" in
          let user_helix =
            "[[language]]\nname = \"rust\"\nauto-format = true\n"
          in
          let user_emacs = "(setq inhibit-startup-screen t)\n" in
          Exec.write_file languages user_helix;
          Exec.write_file (file home ".emacs") user_emacs;
          let dry = editor 0 [ "setup"; "--dry-run" ] in
          containing dry.stdout "dry run: nothing is written";
          equal_string ~expected:user_helix (Exec.read_file languages);
          let setup = editor 0 [ "setup" ] in
          containing setup.stdout "Emacs";
          containing setup.stdout "Helix";
          require
            (not (Test.contains setup.stdout "Neovim"))
            "set up an editor that was not found";
          containing setup.stdout "2 changed";
          let configured = Exec.read_file languages in
          containing configured user_helix;
          containing configured
            ("command = \"" ^ String.escaped (Unix.realpath executable) ^ "\"");
          equal_string ~expected:user_helix
            (Exec.read_file (languages ^ ".ag2o-backup"));
          containing
            (Exec.read_file (file home ".emacs"))
            "(require 'ag2o nil t)";
          containing (editor 0 [ "setup" ]).stdout "2 up to date";
          equal_string ~expected:configured (Exec.read_file languages);
          let status = editor 0 [ "status" ] in
          containing status.stdout "Helix     current";
          containing status.stdout "Neovim    not found";
          containing
            (editor 0 [ "status"; "--server"; "/elsewhere/ag2o" ]).stdout
            "outdated: editors run";
          let doctor = editor 0 [ "doctor" ] in
          containing doctor.stdout "lsp answers initialize";
          containing doctor.stdout "setup is current";
          let uninstall = editor 0 [ "uninstall"; "all" ] in
          containing uninstall.stdout "VS Code";
          equal_string ~expected:user_helix (Exec.read_file languages);
          equal_string ~expected:user_emacs
            (Exec.read_file (file home ".emacs"));
          containing (editor 0 [ "status" ]).stdout
            "Helix     found, not set up"));
  it "should stage a setup under a prefix without reading HOME" (fun () ->
      Exec.with_directory (fun stage ->
          let environment =
            Exec.environment_with
              [ ("HOME", Some "/nonexistent/home"); ("NO_COLOR", Some "1") ]
          in
          let result =
            run_with_exit ~environment 0
              [ "editor"; "setup"; "neovim"; "--prefix"; stage ]
          in
          containing result.stdout "1 changed";
          let script =
            file stage
              ".local/share/nvim/site/pack/ag2o/start/ag2o/plugin/ag2o_setup.lua"
          in
          containing (Exec.read_file script) "ag2o.defaults.cmd = cmd";
          require
            (Sys.file_exists
               (file stage
                  ".local/share/nvim/site/pack/ag2o/start/ag2o/lua/ag2o/init.lua"))
            "did not install the bundled plugin";
          ignore
            (run_with_exit ~environment 0
               [ "editor"; "uninstall"; "neovim"; "--prefix"; stage ]);
          require (not (Sys.file_exists script)) "kept the installed script";
          require
            (not (Sys.file_exists (file stage ".local/share/nvim")))
            "kept the emptied package directories"));
  it "should copy the examples once and keep an edited copy" (fun () ->
      Exec.with_directory (fun home ->
          let environment = isolated home in
          let examples code arguments =
            run_with_exit ~environment code ("editor" :: "examples" :: arguments)
          in
          let workspace = file home "examples" in
          containing (examples 0 [ workspace ]).stdout "holes_and_give.agda";
          let first = file workspace "holes_and_give.agda" in
          containing (Exec.read_file first) "module holes_and_give where";
          containing (examples 0 [ workspace ]).stdout "up to date";
          Exec.write_file first "-- my answers\n";
          containing (examples 1 [ workspace ]).stdout "--force";
          equal_string ~expected:"-- my answers\n" (Exec.read_file first);
          ignore (examples 0 [ workspace; "--force" ]);
          equal_string ~expected:"-- my answers\n"
            (Exec.read_file (first ^ ".ag2o-backup"));
          containing (Exec.read_file first) "module holes_and_give where"))
