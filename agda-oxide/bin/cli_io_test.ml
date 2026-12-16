module Io = Agx_cli.Cli_io

let describe, equal_string = Test.(describe, equal_string)

let () =
  describe "CLI effect handler" @@ fun it ->
  it "should raise a backend error at the I/O call and keep serving requests"
    (fun () ->
      let reader : Io.reader =
        { read = (fun _ ~limit:_ -> failwith "unexpected read") }
      in
      let err = Buffer.create 32 in
      let console : Io.console =
        {
          write =
            (fun stream text ->
              match stream with
              | Io.Stdout -> raise (Sys_error "broken pipe")
              | Io.Stderr -> Buffer.add_string err text);
          flush = (fun _ -> ());
          stderr_is_terminal = (fun () -> false);
          use_binary_streams = (fun () -> ());
          serve_lsp = (fun _ -> failwith "unexpected LSP session");
          link = (fun ~output:_ _ -> failwith "unexpected link");
          write_files = (fun _ -> failwith "unexpected file write");
          clean = (fun ~dry_run:_ -> failwith "unexpected clean");
          make_directories = (fun _ -> failwith "unexpected directory");
          remove_entry = (fun _ -> failwith "unexpected removal");
          run_process = (fun _ -> failwith "unexpected process");
          exchange_lsp = (fun _ _ -> failwith "unexpected language server");
        }
      in
      Io.handle ~reader ~console (fun () ->
          match Io.write Io.Stdout "message" with
          | () -> Test.fail "stdout should have raised"
          | exception Sys_error message -> Io.write Io.Stderr message);
      equal_string ~expected:"broken pipe" (Buffer.contents err))
