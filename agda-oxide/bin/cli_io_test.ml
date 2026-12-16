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

let () =
  describe "suggestion provider" @@ fun it ->
  let invocation : Suggest.invocation =
    {
      program = "fake-provider";
      arguments = [ "--json" ];
      input = "{\"task\":\"fill\"}";
      timeout = 3.;
      output_limit = 64;
    }
  in
  it "should pass the command and its input and keep standard output" (fun () ->
      let provider =
        Io.suggestion_provider (fun (process : Io.process) ->
            Test.assert_eq ~expected:"fake-provider" process.program;
            Test.assert_eq ~expected:[ "--json" ] process.arguments;
            Test.assert_eq ~expected:"{\"task\":\"fill\"}" process.input;
            Test.assert_eq ~expected:64 process.output_limit;
            Ok { status = Exited 0; output = "{\"suggestions\":[]}" })
      in
      Test.assert_eq ~expected:(Ok "{\"suggestions\":[]}") (provider invocation));
  it "should report a failed, stopped or slow provider" (fun () ->
      let outcome status =
        Io.suggestion_provider
          (fun _ -> Ok { Io.status; output = "partial" })
          invocation
      in
      Test.assert_eq ~expected:(Error "exit status 2") (outcome (Io.Exited 2));
      Test.assert_eq ~expected:(Error "stopped by signal 9")
        (outcome (Io.Signaled 9));
      Test.assert_eq ~expected:(Error "timed out") (outcome Io.Timed_out);
      Test.assert_eq ~expected:(Error "not found")
        (Io.suggestion_provider (fun _ -> Error "not found") invocation))
