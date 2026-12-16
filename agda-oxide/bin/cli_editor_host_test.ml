module Io = Agx_cli.Cli_io
module Host = Agx_cli.Cli_editor_host
module Paths = Editor_setup.Host_paths
module Plan = Editor_setup.Setup_plan

let describe, require, assert_eq = Test.(describe, require, assert_eq)

(* /usr/local/bin/ag2o links to the running executable; /usr/bin has an
   executable code and a plain file named nvim. *)
let machine : Io.reader =
  {
    read =
      (fun (type a) (input : a Io.input) ~limit:_ : (a, Io.read_error) result ->
        match input with
        | Io.Environment "PATH" -> Ok (Some "/missing::/usr/local/bin:/usr/bin")
        | Io.Environment _ -> Ok None
        | Io.Executable -> Ok "/opt/ag2o/1.2/bin/ag2o"
        | Io.Entry ("/usr/bin/code" | "/usr/local/bin/ag2o" | "/usr/bin/ag2o")
          ->
            Ok Io.Executable_file
        | Io.Entry "/usr/bin/nvim" -> Ok Io.Regular_file
        | Io.Entry _ -> Ok Io.Missing
        | Io.Canonical_directory "/usr/local/bin/ag2o" ->
            Ok (Some "/opt/ag2o/1.2/bin/ag2o")
        | Io.Canonical_directory _ -> Ok None
        | _ -> Error (Io.Io_error "unexpected read"));
  }

let console ~log ~fail_on : Io.console =
  let record entry = log := !log @ [ entry ] in
  let result path = if Some path = fail_on then Error "disk full" else Ok () in
  {
    write = (fun _ _ -> ());
    flush = (fun _ -> ());
    stderr_is_terminal = (fun () -> false);
    use_binary_streams = (fun () -> ());
    serve_lsp = (fun _ -> Test.fail "unexpected LSP session");
    link = (fun ~output:_ _ -> Test.fail "unexpected link");
    write_files =
      (fun files ->
        List.iter
          (fun (path, bytes) -> record ("write " ^ path ^ " " ^ bytes))
          files;
        result (fst (List.hd files)));
    clean = (fun ~dry_run:_ -> Test.fail "unexpected clean");
    make_directories =
      (fun path ->
        record ("mkdir " ^ path);
        Ok ());
    remove_entry =
      (fun path ->
        record ("remove " ^ path);
        result path);
    run_process =
      (fun process ->
        record
          ("run " ^ String.concat " " (process.program :: process.arguments));
        Ok
          {
            status =
              (if process.program = "code" then Io.Exited 0 else Io.Exited 3);
            output = "boom\n";
          });
    exchange_lsp = (fun _ _ -> Test.fail "unexpected language server");
  }

let on_machine ?fail_on action =
  let log = ref [] in
  let value =
    Io.handle ~reader:machine ~console:(console ~log ~fail_on) action
  in
  (value, !log)

let paths platform =
  match Paths.resolve ~platform ~prefix:(Some "/h") (fun _ -> None) with
  | Ok paths -> paths
  | Error _ -> Test.fail "no home"

let () =
  describe "editor host" @@ fun it ->
  it "should find executables on the search path in order" (fun () ->
      let found, _ =
        on_machine (fun () ->
            let paths = paths Paths.Linux in
            ( Host.search_path paths "code",
              Host.search_path paths "nvim",
              Host.found_commands paths Paths.Vscode ))
      in
      assert_eq
        ~expected:(Some "/usr/bin/code", None, [ ("code", "/usr/bin/code") ])
        found);
  it "should prefer a stable link to the running executable" (fun () ->
      let servers, _ =
        on_machine (fun () ->
            let paths = paths Paths.Linux in
            ( Host.server_path paths ~server:None,
              Host.server_path paths ~server:(Some "/custom/ag2o") ))
      in
      assert_eq ~expected:(Ok "/usr/local/bin/ag2o", Ok "/custom/ag2o") servers);
  it "should back up, create directories and write in order" (fun () ->
      let result, log =
        on_machine (fun () ->
            Host.apply
              [
                Plan.Write
                  {
                    path = "/h/a/init.el";
                    before = Some "old";
                    after = "new";
                    backup = true;
                  };
                Plan.Delete { path = "/h/b"; before = "" };
                Plan.Run
                  {
                    command = "code";
                    arguments = [ "--install-extension"; "x" ];
                  };
              ])
      in
      assert_eq ~expected:(Ok ()) result;
      assert_eq
        ~expected:
          [
            "mkdir /h/a";
            "write /h/a/init.el.ag2o-backup old";
            "write /h/a/init.el new";
            "remove /h/b";
            "run code --install-extension x";
          ]
        log);
  it "should stop at the first failed change" (fun () ->
      let result, log =
        on_machine ~fail_on:"/h/b" (fun () ->
            Host.apply
              [
                Plan.Delete { path = "/h/b"; before = "" };
                Plan.Delete { path = "/h/c"; before = "" };
              ])
      in
      assert_eq ~expected:(Error "disk full") result;
      assert_eq ~expected:[ "remove /h/b" ] log;
      let result, _ =
        on_machine (fun () ->
            Host.apply
              [ Plan.Run { command = "codium"; arguments = [ "--version" ] } ])
      in
      match result with
      | Error message ->
          require (Test.contains message "exited with status 3") message;
          require (Test.contains message "boom") message
      | Ok () -> Test.fail "a failed command succeeded")
