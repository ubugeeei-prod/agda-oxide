let describe, require = Test.(describe, require)
let executable = Exec.absolute Sys.argv.(1)

let embed arguments =
  let result = Exec.run (executable :: arguments) in
  match result.status with
  | Exec.Exited 0 -> result.stdout
  | _ -> Test.fail ("embed failed: " ^ result.stderr)

let write root path contents =
  let path = Filename.concat root path in
  Exec.make_directories (Filename.dirname path);
  Exec.write_file path contents

let has output fragment =
  require (Test.contains output fragment) ("missing " ^ fragment ^ "\n" ^ output)

let digest output =
  let marker = "let digest = \"" in
  let rec find i =
    if String.sub output i (String.length marker) = marker then
      String.sub output (i + String.length marker) 32
    else find (i + 1)
  in
  find 0

let () =
  describe "editor asset embedding" @@ fun it ->
  it "should embed every asset below the named directories in path order"
    (fun () ->
      Exec.with_directory (fun root ->
          write root "neovim/plugin/agda.lua" "print(\"\\u{2192}\")\n";
          write root "neovim/lua/agda/init.lua" "return {}\n";
          write root "emacs/agda-oxide.el" "(provide 'agda-oxide)\n";
          write root "other/ignored.txt" "ignored";
          let output =
            embed
              [ "--system"; "linux"; "--root"; root; "neovim"; "emacs"; "zed" ]
          in
          has output "let system = \"linux\"";
          has output
            ("(\"neovim/plugin/agda.lua\",\n     \""
            ^ String.escaped "print(\"\\u{2192}\")\n"
            ^ "\")");
          let position fragment =
            let rec find i =
              if String.sub output i (String.length fragment) = fragment then i
              else find (i + 1)
            in
            find 0
          in
          require
            (position "\"emacs/agda-oxide.el\""
             < position "\"neovim/lua/agda/init.lua\""
            && position "\"neovim/lua/agda/init.lua\""
               < position "\"neovim/plugin/agda.lua\"")
            "assets are not in path order";
          require
            (not (Test.contains output "ignored"))
            "embedded an unnamed directory"));
  it "should embed example Agda modules without their test suite" (fun () ->
      Exec.with_directory (fun root ->
          write root "examples/holes.agda" "module holes where\n";
          write root "examples/examples_test.ml" "let () = ()\n";
          write root "examples/.snap/holes.snap" "goal: Nat\n";
          let output =
            embed [ "--system"; "linux"; "--root"; root; "examples" ]
          in
          has output "\"examples/holes.agda\"";
          require
            ((not (Test.contains output "examples_test"))
            && not (Test.contains output "goal: Nat"))
            ("embedded a test file\n" ^ output)));
  it "should skip development files that an editor never loads" (fun () ->
      Exec.with_directory (fun root ->
          write root "helix/languages.toml" "[language]\n";
          List.iter
            (fun path -> write root path "development")
            [
              "helix/README.md";
              "helix/dune";
              "helix/.hidden";
              "helix/_build/x";
              "helix/node_modules/x/index.js";
              "helix/tests/case.toml";
              "helix/queries_test.ml";
              "helix/languages.toml.expected";
              "helix/target/release/x.toml";
              "helix/extension.wasm";
              "helix/build.ml";
            ];
          let output =
            embed [ "--system"; "macosx"; "--root"; root; "helix" ]
          in
          has output "\"helix/languages.toml\"";
          require
            (not (Test.contains output "development"))
            ("embedded a development file\n" ^ output)));
  it "should change the digest exactly when an asset changes" (fun () ->
      Exec.with_directory (fun root ->
          let run () =
            digest (embed [ "--system"; "linux"; "--root"; root; "zed" ])
          in
          let empty = run () in
          write root "zed/extension.toml" "id = \"agda\"\n";
          let first = run () in
          require (first <> empty) "an added asset kept the digest";
          require (run () = first) "the digest is not deterministic";
          write root "zed/extension.toml" "id = \"agda-oxide\"\n";
          require (run () <> first) "a changed asset kept the digest"));
  it "should embed a build directory under its editor's name" (fun () ->
      Exec.with_directory (fun root ->
          write root "vscode/package.json" "{\"source\": true}";
          write root "vscode/dist/extension/package.json" "{}";
          write root "vscode/dist/extension/out/extension.cjs"
            "module.exports = 1;";
          let output =
            embed
              [
                "--system";
                "linux";
                "--root";
                root;
                "vscode=vscode/dist/extension";
              ]
          in
          has output "(\"vscode/package.json\",\n     \"{}\")";
          has output "\"vscode/out/extension.cjs\"";
          require
            (not (Test.contains output "source"))
            "embedded the source package"));
  it "should reject a malformed invocation with the usage" (fun () ->
      let result = Exec.run [ executable; "--root" ] in
      require (result.status = Exec.Exited 2) "expected status 2";
      require (Test.contains result.stderr "Usage: embed") result.stderr)
