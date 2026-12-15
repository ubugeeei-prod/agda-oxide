let describe, equal_string = Test.(describe, equal_string)

let () =
  describe "CLI effect handler" @@ fun it ->
  it "should raise a backend error at the I/O call and keep serving requests"
    (fun () ->
      let reader =
        { Agx_cli.Cli_io.read = (fun _ ~limit:_ -> failwith "unexpected read") }
      in
      let err = Buffer.create 32 in
      let console =
        {
          Agx_cli.Cli_io.write =
            (fun stream text ->
              match stream with
              | Agx_cli.Cli_io.Stdout -> raise (Sys_error "broken pipe")
              | Agx_cli.Cli_io.Stderr -> Buffer.add_string err text);
          Agx_cli.Cli_io.flush = (fun _ -> ());
          Agx_cli.Cli_io.stderr_is_terminal = (fun () -> false);
          Agx_cli.Cli_io.use_binary_streams = (fun () -> ());
          Agx_cli.Cli_io.serve_lsp =
            (fun _ -> failwith "unexpected LSP session");
          Agx_cli.Cli_io.link = (fun ~output:_ _ -> failwith "unexpected link");
          Agx_cli.Cli_io.write_files =
            (fun _ -> failwith "unexpected file write");
          Agx_cli.Cli_io.clean = (fun ~dry_run:_ -> failwith "unexpected clean");
        }
      in
      Agx_cli.Cli_io.handle ~reader ~console (fun () ->
          match Agx_cli.Cli_io.write Agx_cli.Cli_io.Stdout "message" with
          | () -> Test.fail "stdout should have raised"
          | exception Sys_error message ->
              Agx_cli.Cli_io.write Agx_cli.Cli_io.Stderr message);
      equal_string ~expected:"broken pipe" (Buffer.contents err))
