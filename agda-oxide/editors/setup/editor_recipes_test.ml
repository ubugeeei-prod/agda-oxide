module Recipes = Editor_setup.Editor_recipes
module Paths = Editor_setup.Host_paths

let describe, equal_string, require, assert_eq =
  Test.(describe, equal_string, require, assert_eq)

let paths =
  match
    Paths.resolve ~platform:Paths.Linux ~prefix:(Some "/h") (fun _ -> None)
  with
  | Ok paths -> paths
  | Error _ -> Test.fail "no home"

let recipe ?(assets = []) ?(exists = fun _ -> false) ?(read = fun _ -> None)
    editor =
  match
    Recipes.recipe paths ~server:"/opt/ag2o \"x\"/ag2o" ~assets ~commands:[]
      ~exists ~read editor
  with
  | Ok recipe -> recipe
  | Error (Not_bundled reason) -> Test.fail reason

let target_paths (recipe : Recipes.recipe) =
  List.map
    (function
      | Recipes.Owned { path; _ }
      | Generated { path; _ }
      | Block { path; _ }
      | Member { path; _ } ->
          path
      | Extension { package; _ } -> package)
    recipe.targets

let has text fragment =
  require (Test.contains text fragment) ("missing " ^ fragment ^ " in\n" ^ text)

let () =
  describe "editor recipes" @@ fun it ->
  it "should quote paths for each configuration language" (fun () ->
      equal_string ~expected:{|"C:\\a \"b\""|} (Recipes.lua_string {|C:\a "b"|});
      equal_string ~expected:{|"C:\\a"|} (Recipes.elisp_string {|C:\a|});
      equal_string ~expected:{|"a\u0001\nb"|} (Recipes.toml_string "a\001\nb"));
  it "should start the server from a Neovim start package without init.lua"
    (fun () ->
      let recipe =
        recipe ~assets:[ ("lua/agda/init.lua", "return {}") ] Paths.Neovim
      in
      let package = "/h/.local/share/nvim/site/pack/ag2o/start/ag2o" in
      assert_eq
        ~expected:
          [ package ^ "/lua/agda/init.lua"; package ^ "/plugin/ag2o_setup.lua" ]
        (target_paths recipe);
      match List.rev recipe.targets with
      | Generated { contents; _ } :: _ ->
          has contents {|local cmd = { "/opt/ag2o \"x\"/ag2o", "lsp" }|};
          has contents "vim.lsp.start";
          has contents "if vim.g.ag2o_manual then return end"
      | _ -> Test.fail "expected the generated script last");
  it "should only change the bundled plugin's default server command" (fun () ->
      let recipe =
        recipe ~assets:[ ("lua/ag2o/init.lua", "return {}") ] Paths.Neovim
      in
      match List.rev recipe.targets with
      | Generated { contents; _ } :: _ ->
          has contents
            "if vim.deep_equal(ag2o.config.cmd, ag2o.defaults.cmd) then";
          has contents "ag2o.defaults.cmd = cmd";
          require
            (not (Test.contains contents "vim.lsp.start"))
            "started a second client"
      | _ -> Test.fail "expected the generated script last");
  it "should configure Eglot in the init file Emacs reads" (fun () ->
      let block (recipe : Recipes.recipe) =
        match List.rev recipe.targets with
        | Block { path; comment; body } :: _ ->
            equal_string ~expected:";;" comment;
            (path, body)
        | _ -> Test.fail "expected a managed block"
      in
      let path, body = block (recipe Paths.Emacs) in
      equal_string ~expected:"/h/.emacs.d/init.el" path;
      has body {|'((agda2-mode agda-mode) . ("/opt/ag2o \"x\"/ag2o" "lsp"))|};
      require
        (not (Test.contains body "load-path"))
        "a load path without assets";
      let path, _ =
        block (recipe ~exists:(String.equal "/h/.config/emacs") Paths.Emacs)
      in
      equal_string ~expected:"/h/.config/emacs/init.el" path;
      let path, _ =
        block (recipe ~exists:(String.equal "/h/.emacs") Paths.Emacs)
      in
      equal_string ~expected:"/h/.emacs" path;
      let _, body =
        block (recipe ~assets:[ ("agda-oxide.el", "") ] Paths.Emacs)
      in
      has body {|(add-to-list 'load-path "/h/.local/share/ag2o/emacs")|};
      has body {|(setq ag2o-program '("/opt/ag2o \"x\"/ag2o" "lsp"))|};
      has body "(require 'ag2o nil t)";
      require
        (not (Test.contains body "eglot-server-programs"))
        "registered the server twice");
  it "should add a language server for Agda to Helix's languages.toml"
    (fun () ->
      let helix = recipe Paths.Helix in
      (match helix.targets with
      | [ Block { path; comment = "#"; body } ] ->
          equal_string ~expected:"/h/.config/helix/languages.toml" path;
          has body {|command = "/opt/ag2o \"x\"/ag2o"|};
          has body {|language-servers = ["ag2o"]|}
      | _ -> Test.fail "expected one managed block");
      assert_eq ~expected:[] helix.warnings;
      let read _ = Some "[[language]]\nname = \"agda\"\nauto-format = true\n" in
      require
        ((recipe ~read Paths.Helix).warnings <> [])
        "missed a competing entry");
  it "should install the VS Code extension for each installed variant"
    (fun () ->
      let package =
        {|{"publisher": "ag2o", "name": "agda-oxide", "version": "0.1.0"}|}
      in
      let assets = [ ("package.json", package); ("out/extension.cjs", "x") ] in
      let vscode ?(commands = []) ?(exists = fun _ -> false) () =
        match
          Recipes.recipe paths ~server:"/s" ~assets ~commands ~exists
            ~read:(fun _ -> None)
            Paths.Vscode
        with
        | Ok recipe -> recipe
        | Error (Not_bundled reason) -> Test.fail reason
      in
      let codium = vscode ~commands:[ "codium" ] () in
      assert_eq
        ~expected:
          [
            "/h/.vscode-oss/extensions/ag2o.agda-oxide-0.1.0/package.json";
            "/h/.vscode-oss/extensions/ag2o.agda-oxide-0.1.0/out/extension.cjs";
            "/h/.config/VSCodium/User/settings.json";
          ]
        (target_paths codium);
      (match List.rev codium.targets with
      | Member { keys; value; _ } :: _ ->
          assert_eq ~expected:[ "ag2o.server.path" ] keys;
          equal_string ~expected:{|"/s"|} value
      | _ -> Test.fail "expected the server setting last");
      let both =
        vscode
          ~exists:(fun path ->
            path = "/h/.vscode/extensions" || path = "/h/.config/Cursor/User")
          ()
      in
      assert_eq ~expected:6 (List.length both.targets);
      require
        (List.mem "/h/.config/Cursor/User/settings.json" (target_paths both))
        "missed Cursor";
      let default = vscode () in
      require
        (List.mem "/h/.config/Code/User/settings.json" (target_paths default))
        "no variant found should mean VS Code";
      let unnamed =
        Recipes.recipe paths ~server:"/s"
          ~assets:[ ("package.json", {|{"name": "x"}|}) ]
          ~commands:[]
          ~exists:(fun _ -> false)
          ~read:(fun _ -> None)
          Paths.Vscode
      in
      require (Result.is_error unnamed) "accepted an extension without identity");
  it "should merge the bundled Helix files with this server" (fun () ->
      let assets =
        [
          ( "ag2o_languages.toml",
            "[language-server.ag2o]\ncommand = \"ag2o\"\nargs = [\"lsp\"]\n" );
          ("ag2o_keys.toml", "[keys.normal.space.A]\nk = \"hover\"\n");
          ("runtime/queries/agda/highlights.scm", "(comment) @comment");
        ]
      in
      let helix = recipe ~assets Paths.Helix in
      assert_eq
        ~expected:
          [
            "/h/.config/helix/runtime/queries/agda/highlights.scm";
            "/h/.config/helix/languages.toml";
            "/h/.config/helix/config.toml";
          ]
        (target_paths helix);
      (match helix.targets with
      | [ _; Block { body; _ }; Block { body = keys; _ } ] ->
          has body {|command = "/opt/ag2o \"x\"/ag2o"|};
          require (not (Test.contains body {|command = "ag2o"|})) body;
          has keys "k = \"hover\""
      | _ -> Test.fail "expected two managed blocks");
      let read path =
        if String.ends_with ~suffix:"config.toml" path then
          Some "[keys.normal.space.A]\nx = \"no_op\"\n"
        else None
      in
      let taken = recipe ~assets ~read Paths.Helix in
      assert_eq ~expected:2 (List.length taken.targets);
      require (taken.warnings <> []) "did not explain the skipped keys");
  it "should keep the Zed extension in a stable directory and set its server"
    (fun () ->
      let zed =
        recipe ~assets:[ ("extension.toml", "id = \"ag2o\"") ] Paths.Zed
      in
      assert_eq
        ~expected:
          [
            "/h/.local/share/ag2o/zed/ag2o/extension.toml";
            "/h/.config/zed/settings.json";
          ]
        (target_paths zed);
      match List.rev zed.targets with
      | Member { keys; value; _ } :: _ ->
          assert_eq ~expected:[ "lsp"; "ag2o"; "binary" ] keys;
          equal_string
            ~expected:{|{"path":"/opt/ag2o \"x\"/ag2o","arguments":["lsp"]}|}
            value
      | _ -> Test.fail "expected the server setting last");
  it "should require bundled assets only for editors without an LSP client"
    (fun () ->
      List.iter
        (fun editor ->
          let needs = Recipes.needs_assets editor in
          let result =
            Recipes.recipe paths ~server:"/s" ~assets:[] ~commands:[]
              ~exists:(fun _ -> false)
              ~read:(fun _ -> None)
              editor
          in
          require (needs = Result.is_error result) (Paths.editor_name editor))
        Paths.editors)
