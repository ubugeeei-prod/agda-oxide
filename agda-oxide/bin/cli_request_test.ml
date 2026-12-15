module Cli = Agx_cli.Cli
module Io = Agx_cli.Cli_io

let equal_int, require = Test.(equal_int, require)

let register ~console it =
  it "should reject invalid request options before reading a source" (fun () ->
      let reader : Io.reader =
        { read = (fun _ ~limit:_ -> failwith "unexpected read") }
      in
      List.iter
        (fun (arguments, expected) ->
          let errors = Buffer.create 128 in
          let console =
            console (fun stream text ->
                match stream with
                | Io.Stdout -> Test.fail "unexpected output"
                | Io.Stderr -> Buffer.add_string errors text)
          in
          let status = Cli.run ~reader ~console arguments in
          equal_int ~expected:2 status;
          let message = Buffer.contents errors in
          require (Test.contains message expected) message)
        [
          ([| "ag2o"; "check"; "--jobs"; "0"; "-" |], "jobs must be positive");
          ( [| "ag2o"; "run"; "--nat"; "0"; "--arg"; "true"; "-" |],
            "--nat cannot be combined" );
          ( [| "ag2o"; "dump"; "hir"; "--max-dump-bytes"; "0"; "-" |],
            "--max-dump-bytes must be between" );
        ])
