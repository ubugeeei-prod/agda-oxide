module Plan = Editor_setup.Setup_plan
module Paths = Editor_setup.Host_paths

let describe, equal_string, require, assert_eq =
  Test.(describe, equal_string, require, assert_eq)

let paths =
  match
    Paths.resolve ~platform:Paths.Linux ~prefix:(Some "/h") (fun _ -> None)
  with
  | Ok paths -> paths
  | Error _ -> Test.fail "no home"

(* An in-memory file system with the directories implied by its files. *)
let disk entries = Hashtbl.of_seq (List.to_seq entries)

let files disk : Plan.files =
  {
    read = (fun path -> Ok (Hashtbl.find_opt disk path));
    exists =
      (fun path ->
        Hashtbl.mem disk path
        || Hashtbl.fold
             (fun file _ found ->
               found || String.starts_with ~prefix:(path ^ "/") file)
             disk false);
  }

let apply disk (plan : Plan.plan) =
  require (plan.problems = []) (String.concat "; " plan.problems);
  List.iter
    (function
      | Plan.Write { path; before; after; backup } ->
          if backup then
            Hashtbl.replace disk (Plan.backup_path path) (Option.get before);
          Hashtbl.replace disk path after
      | Delete { path; _ } -> Hashtbl.remove disk path
      | Prune _ | Run _ -> ())
    plan.changes

let assets ?(digest = "d1") files : Plan.assets = { digest; files }

let setup ?(server = "/bin/ag2o") ?(force = false) ?(assets = assets []) disk
    editor =
  Plan.setup paths ~server ~assets ~commands:[] ~force (files disk) editor

let languages = "/h/.config/helix/languages.toml"

let script =
  "/h/.local/share/nvim/site/pack/ag2o/start/ag2o/plugin/ag2o_setup.lua"

let described (plan : Plan.plan) = List.map Plan.describe plan.changes

let () =
  describe "setup plans" @@ fun it ->
  it "should merge into an existing file with a backup and then be idempotent"
    (fun () ->
      let disk = disk [ (languages, "[editor]\nmouse = false\n") ] in
      let plan = setup disk Paths.Helix in
      assert_eq
        ~expected:
          [
            "update " ^ languages ^ " (backup: " ^ languages ^ ".ag2o-backup)";
            "create /h/.local/share/ag2o/editors/helix.manifest";
          ]
        (described plan);
      apply disk plan;
      equal_string ~expected:"[editor]\nmouse = false\n"
        (Hashtbl.find disk (languages ^ ".ag2o-backup"));
      require
        (Test.contains (Hashtbl.find disk languages) "command = \"/bin/ag2o\"")
        "the server was not configured";
      assert_eq ~expected:[] (setup disk Paths.Helix).changes);
  it "should rewrite only what changes when the server moves" (fun () ->
      let disk = disk [] in
      apply disk (setup disk Paths.Neovim);
      let plan = setup ~server:"/opt/ag2o" disk Paths.Neovim in
      assert_eq
        ~expected:
          [
            "update " ^ script;
            "update /h/.local/share/ag2o/editors/neovim.manifest";
          ]
        (described plan);
      List.iter
        (function
          | Plan.Write { path; after; before = Some _; backup }
            when path = script ->
              require (not backup) "an owned file was backed up";
              require
                (Test.contains after "\"/opt/ag2o\"")
                "kept the old server"
          | _ -> ())
        plan.changes);
  it "should refuse to replace a foreign file unless forced, then keep it"
    (fun () ->
      let disk = disk [ (script, "-- mine\n") ] in
      let refused = setup disk Paths.Neovim in
      require (refused.problems <> []) "replaced a foreign file";
      assert_eq ~expected:[] refused.changes;
      let forced = setup ~force:true disk Paths.Neovim in
      require
        (List.mem
           ("update " ^ script ^ " (backup: " ^ script ^ ".ag2o-backup)")
           (described forced))
        "the forced replacement has no backup";
      apply disk forced;
      equal_string ~expected:"-- mine\n"
        (Hashtbl.find disk (script ^ ".ag2o-backup")));
  it "should remove installed files that newer assets no longer bundle"
    (fun () ->
      let disk = disk [] in
      let old_assets = assets [ ("neovim/lua/agda/old.lua", "return 1") ] in
      apply disk (setup ~assets:old_assets disk Paths.Neovim);
      let old =
        "/h/.local/share/nvim/site/pack/ag2o/start/ag2o/lua/agda/old.lua"
      in
      require (Hashtbl.mem disk old) "the asset was not installed";
      let plan = setup ~assets:(assets ~digest:"d2" []) disk Paths.Neovim in
      require (List.mem ("remove " ^ old) (described plan)) "kept a stale asset";
      require
        (List.exists
           (function
             | Plan.Prune directory ->
                 String.ends_with ~suffix:"/lua/agda" directory
             | _ -> false)
           plan.changes)
        "did not prune the emptied directory";
      require
        (not
           (List.exists
              (function
                | Plan.Prune directory ->
                    String.starts_with ~prefix:directory "/h/.config"
                | _ -> false)
              plan.changes))
        "pruned a configuration root");
  it "should uninstall exactly what the manifest records" (fun () ->
      let original = "(setq inhibit-startup-screen t)\n" in
      let disk = disk [ ("/h/.emacs", original); (languages, "") ] in
      apply disk (setup disk Paths.Emacs);
      apply disk (setup disk Paths.Helix);
      apply disk (Plan.uninstall paths (files disk) Paths.Emacs);
      equal_string ~expected:original (Hashtbl.find disk "/h/.emacs");
      require
        (not (Hashtbl.mem disk "/h/.local/share/ag2o/editors/emacs.manifest"))
        "kept the manifest";
      require
        (Hashtbl.mem disk "/h/.local/share/ag2o/editors/helix.manifest")
        "removed another editor's manifest";
      apply disk (Plan.uninstall paths (files disk) Paths.Helix);
      require
        (not (Hashtbl.mem disk languages))
        "kept a file that only held the block";
      assert_eq ~expected:[]
        (Plan.uninstall paths (files disk) Paths.Helix).changes);
  it "should merge the VS Code server setting and remove it exactly" (fun () ->
      let settings = "/h/.config/Code/User/settings.json" in
      let original = "// mine\n{\n  \"editor.fontSize\": 14, // keep\n}\n" in
      let disk = disk [ (settings, original) ] in
      let assets =
        assets
          [
            ( "vscode/package.json",
              {|{"publisher": "ag2o", "name": "agda-oxide", "version": "0.1.0"}|}
            );
          ]
      in
      apply disk (setup ~assets disk Paths.Vscode);
      let merged = Hashtbl.find disk settings in
      require
        (Test.contains merged "\"ag2o.server.path\": \"/bin/ag2o\",")
        merged;
      require (Test.contains merged "// keep") merged;
      require
        (Hashtbl.mem disk
           "/h/.vscode/extensions/ag2o.agda-oxide-0.1.0/package.json")
        "the extension was not installed";
      assert_eq ~expected:[] (setup ~assets disk Paths.Vscode).changes;
      apply disk (Plan.uninstall paths (files disk) Paths.Vscode);
      equal_string ~expected:original (Hashtbl.find disk settings));
  it "should refuse an editor whose extension this build does not bundle"
    (fun () ->
      let plan = setup (disk []) Paths.Vscode in
      require
        (plan.problems <> [] && plan.changes = [])
        "planned without assets";
      require (not (Plan.bundled (assets []) Paths.Zed)) "Zed is bundled";
      require
        (Plan.bundled (assets [ ("zed/extension.toml", "") ]) Paths.Zed)
        "Zed is not bundled";
      assert_eq
        ~expected:[ ("extension.toml", "") ]
        (Plan.editor_assets
           (assets [ ("zed/extension.toml", ""); ("zedx/a", "") ])
           Paths.Zed));
  it "should refuse an unreadable manifest or configuration" (fun () ->
      let disk =
        disk [ ("/h/.local/share/ag2o/editors/helix.manifest", "garbage") ]
      in
      require
        ((setup disk Paths.Helix).problems <> [])
        "accepted a broken manifest";
      let failing : Plan.files =
        {
          read = (fun _ -> Error "permission denied");
          exists = (fun _ -> true);
        }
      in
      let plan =
        Plan.setup paths ~server:"/s" ~assets:(assets []) ~commands:[]
          ~force:false failing Paths.Helix
      in
      require
        (plan.problems <> [] && plan.changes = [])
        "planned over a read failure");
  it "should show changed lines between their shared context" (fun () ->
      assert_eq ~expected:[ "- b"; "+ c"; "+ d" ]
        (Plan.diff ~before:"a\nb\ne\n" ~after:"a\nc\nd\ne\n");
      assert_eq ~expected:[] (Plan.diff ~before:"same" ~after:"same");
      equal_string ~expected:"run code --install-extension x.vsix"
        (Plan.describe
           (Run
              {
                command = "code";
                arguments = [ "--install-extension"; "x.vsix" ];
              }));
      equal_string ~expected:"create ~/a"
        (Plan.describe
           ~shown:(fun path -> "~" ^ String.sub path 2 (String.length path - 2))
           (Write { path = "/h/a"; before = None; after = ""; backup = false })))
