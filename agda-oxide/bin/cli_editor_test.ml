module Cli = Agx_cli.Cli
module Io = Agx_cli.Cli_io

let describe, equal_int, require = Test.(describe, equal_int, require)

(* A machine with no files, no editors and ag2o at /bin/ag2o. *)
let blank : Io.reader =
  {
    read =
      (fun (type a) (input : a Io.input) ~limit:_ : (a, Io.read_error) result ->
        match input with
        | Io.Environment _ -> Ok None
        | Io.Executable -> Ok "/bin/ag2o"
        | Io.Entry _ -> Ok Io.Missing
        | Io.Import _ -> Ok None
        | Io.Canonical_directory _ -> Ok None
        | _ -> Error (Io.Io_error "unexpected read"));
  }

type session = {
  stdout : Buffer.t;
  stderr : Buffer.t;
  written : (string * string) list ref;
  directories : string list ref;
}

let session () =
  {
    stdout = Buffer.create 256;
    stderr = Buffer.create 64;
    written = ref [];
    directories = ref [];
  }

let console ?(exchange = fun _ _ -> Error "no server") ?(writable = true)
    session : Io.console =
  let fail what = Test.fail ("unexpected " ^ what) in
  {
    write =
      (fun stream text ->
        Buffer.add_string
          (match stream with
          | Io.Stdout -> session.stdout
          | Io.Stderr -> session.stderr)
          text);
    flush = (fun _ -> ());
    stderr_is_terminal = (fun () -> false);
    use_binary_streams = (fun () -> ());
    serve_lsp = (fun _ -> fail "LSP session");
    link = (fun ~output:_ _ -> fail "link");
    write_files =
      (fun files ->
        if not writable then fail "file write";
        session.written := !(session.written) @ files;
        Ok ());
    clean = (fun ~dry_run:_ -> fail "clean");
    make_directories =
      (fun path ->
        if not writable then fail "directory";
        session.directories := path :: !(session.directories);
        Ok ());
    remove_entry = (fun _ -> fail "removal");
    run_process = (fun _ -> fail "process");
    exchange_lsp = exchange;
  }

let editor ?exchange ?writable arguments =
  let session = session () in
  let status =
    Cli.run ~reader:blank
      ~console:(console ?exchange ?writable session)
      (Array.of_list ("ag2o" :: "editor" :: arguments))
  in
  (status, session)

let has session fragment =
  let text = Buffer.contents session.stdout in
  require (Test.contains text fragment) ("missing " ^ fragment ^ " in\n" ^ text)

let package = "/p/.local/share/nvim/site/pack/ag2o/start/ag2o"
let macos = Editor_assets.system = "macosx"

let () =
  describe "ag2o editor" @@ fun it ->
  it "should list editors and explain itself" (fun () ->
      let status, session = editor [ "list" ] in
      equal_int ~expected:0 status;
      Test.equal_string ~expected:"vscode\nneovim\nemacs\nhelix\nzed\n"
        (Buffer.contents session.stdout);
      let status, session = editor [ "setup"; "--help" ] in
      equal_int ~expected:0 status;
      has session "ag2o editor doctor");
  it "should reject malformed requests with the usage" (fun () ->
      List.iter
        (fun arguments ->
          let status, session = editor arguments in
          equal_int ~expected:2 status;
          require
            (Test.contains (Buffer.contents session.stderr) "ag2o editor setup")
            (String.concat " " arguments))
        [
          [ "install" ];
          [ "setup"; "vim" ];
          [ "uninstall" ];
          [ "update"; "neovim" ];
          [ "setup"; "--prefix" ];
          [ "status"; "--color"; "sometimes" ];
          [ "examples" ];
          [ "examples"; "/w"; "neovim" ];
        ]);
  it "should copy the interactive proving examples into a directory" (fun () ->
      let status, session = editor [ "examples"; "/w" ] in
      equal_int ~expected:0 status;
      let modules =
        List.filter
          (fun (path, _) -> Filename.check_suffix path ".agda")
          Example_assets.files
      in
      Test.assert_eq
        ~expected:
          (List.map
             (fun (path, contents) ->
               ("/w/" ^ Filename.basename path, contents))
             modules)
        !(session.written);
      has session "+ create /w/holes_and_give.agda";
      has session "start with holes_and_give.agda";
      let status, session =
        editor ~writable:false [ "examples"; "/w"; "--dry-run" ]
      in
      equal_int ~expected:0 status;
      has session "dry run: nothing is written");
  it "should show a dry run without writing anything" (fun () ->
      let status, session =
        editor ~writable:false
          [ "setup"; "neovim"; "--prefix"; "/p"; "--dry-run" ]
      in
      equal_int ~expected:0 status;
      has session "dry run: nothing is written";
      has session ("+ create " ^ package ^ "/plugin/ag2o_setup.lua");
      has session "1 planned");
  it "should print the configuration snippets without writing" (fun () ->
      let status, session =
        editor ~writable:false [ "setup"; "helix"; "--prefix"; "/p"; "--print" ]
      in
      equal_int ~expected:0 status;
      has session "/p/.config/helix/languages.toml";
      has session "    command = \"/bin/ag2o\"");
  it "should write the editor's files before its manifest" (fun () ->
      let status, session = editor [ "setup"; "nvim"; "--prefix"; "/p" ] in
      equal_int ~expected:0 status;
      let written = !(session.written) in
      let bundled =
        List.filter
          (fun (path, _) -> String.starts_with ~prefix:"neovim/" path)
          Editor_assets.files
      in
      equal_int ~expected:(List.length bundled + 2) (List.length written);
      (match List.rev written with
      | (manifest, record) :: (script, contents) :: _ ->
          Test.equal_string
            ~expected:(package ^ "/plugin/ag2o_setup.lua")
            script;
          require (Test.contains contents "\"/bin/ag2o\", \"lsp\"") contents;
          Test.equal_string
            ~expected:
              (if macos then
                 "/p/Library/Application Support/ag2o/editors/neovim.manifest"
               else "/p/.local/share/ag2o/editors/neovim.manifest")
            manifest;
          require (Test.contains record "server\t/bin/ag2o\n") record
      | _ -> Test.fail "wrote no script and manifest");
      require
        (List.mem (package ^ "/plugin") !(session.directories))
        "did not create the plugin directory";
      has session "next: Restart Neovim";
      has session "ag2o editor doctor");
  it "should set up nothing when no editor is found" (fun () ->
      let status, session =
        editor ~writable:false [ "setup"; "--prefix"; "/p" ]
      in
      equal_int ~expected:0 status;
      has session "No supported editor was found");
  it "should install the bundled VS Code extension and its server setting"
    (fun () ->
      let status, session =
        editor ~writable:false
          [ "setup"; "vscode"; "--prefix"; "/p"; "--dry-run" ]
      in
      equal_int ~expected:0 status;
      has session "+ create /p/.vscode/extensions/ag2o.agda-oxide-";
      has session "/out/extension.cjs";
      has session
        (if macos then
           "+ create /p/Library/Application Support/Code/User/settings.json"
         else "+ create /p/.config/Code/User/settings.json"));
  it "should report every editor's state" (fun () ->
      let status, session = editor [ "status"; "--prefix"; "/p" ] in
      equal_int ~expected:0 status;
      has session "Neovim    not found";
      has session "VS Code   not found");
  it "should check the server handshake in the doctor" (fun () ->
      let answer (process : Io.process) messages =
        require
          (process.program = "/bin/ag2o" && process.arguments = [ "lsp" ])
          "wrong server";
        equal_int ~expected:4 (List.length messages);
        Ok
          [
            Json.parse
              {|{"jsonrpc":"2.0","id":1,"result":{"capabilities":{"experimental":{"ag2o":{"version":1}}}}}|};
            Json.parse {|{"jsonrpc":"2.0","id":2,"result":null}|};
          ]
      in
      let status, session =
        editor ~exchange:answer [ "doctor"; "--prefix"; "/p" ]
      in
      equal_int ~expected:0 status;
      has session "ok /bin/ag2o lsp answers initialize (ag2o protocol 1)";
      let status, session = editor [ "doctor"; "--prefix"; "/p" ] in
      equal_int ~expected:1 status;
      has session "x  /bin/ag2o lsp: no server";
      has session "fix: reinstall ag2o")
