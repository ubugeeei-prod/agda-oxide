module JsonRpc = Json_rpc

let require, equal_string, equal_int, assert_eq, fail =
  Test.(require, equal_string, equal_int, assert_eq, fail)

let fixtures, run_with_exit, containing, write, without_path =
  Agx_process_test.(fixtures, run_with_exit, containing, write, without_path)

let register it =
  it "should serve framed LSP messages and reject invalid framing" (fun () ->
      let frame message =
        Printf.sprintf "Content-Length: %d\r\n\r\n%s" (String.length message)
          message
      in
      let input =
        List.map frame
          [
            "{";
            "{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"initialize\",\"params\":{\"capabilities\":{}}}";
            "{\"jsonrpc\":\"2.0\",\"id\":2,\"method\":\"shutdown\"}";
            "{\"jsonrpc\":\"2.0\",\"method\":\"exit\"}";
          ]
        |> String.concat ""
      in
      let result = run_with_exit ~environment:without_path ~input 0 [ "lsp" ] in
      equal_string ~expected:"" result.stderr;
      containing result.stdout "\"positionEncoding\":\"utf-16\"";
      containing result.stdout "\"code\":-32700";
      let headers =
        String.split_on_char '\n' result.stdout
        |> List.filter (fun line -> Test.contains line "Content-Length:")
      in
      equal_int ~expected:3 (List.length headers);
      containing
        (run_with_exit ~input:"Content-Length: -1\r\n\r\n" 2 [ "lsp" ]).stderr
        "protocol: invalid Content-Length";
      let incomplete =
        run_with_exit ~input:"Content-Length: 2\r\n\r\n{" 2 [ "lsp" ]
      in
      equal_string ~expected:"" incomplete.stdout;
      equal_string ~expected:"ag2o: protocol: truncated message body\n"
        incomplete.stderr;
      ignore (run_with_exit ~input:"" 1 [ "lsp" ]));
  it "should serve goals, the infoview and the input table over stdio"
    (fun () ->
      let frame body = JsonRpc.frame_header (String.length body) ^ body in
      let document = {|"textDocument":{"uri":"untitled:/goals.agda"}|} in
      let input =
        String.concat ""
          (List.map frame
             [
               {|{"jsonrpc":"2.0","id":1,"method":"initialize","params":{"capabilities":{"experimental":{"ag2o":{}}}}}|};
               {|{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{"textDocument":{"uri":"untitled:/goals.agda","languageId":"agda","version":4,"text":"open import Agda.Builtin.Nat\nf : Nat → Nat\nf n = suc {! n !}\n"}}}|};
               {|{"jsonrpc":"2.0","id":2,"method":"ag2o/goals","params":{|}
               ^ document ^ "}}";
               {|{"jsonrpc":"2.0","id":3,"method":"ag2o/infoview","params":{|}
               ^ document ^ {|,"position":{"line":2,"character":12}}}|};
               {|{"jsonrpc":"2.0","id":4,"method":"ag2o/abbreviations"}|};
               {|{"jsonrpc":"2.0","id":6,"method":"workspace/executeCommand","params":{"command":"ag2o.normalize","arguments":[{"uri":"untitled:/goals.agda","version":4,"goal":"0","expression":"n + 2 * 3"}]}}|};
               {|{"jsonrpc":"2.0","id":5,"method":"shutdown"}|};
               {|{"jsonrpc":"2.0","method":"exit"}|};
             ])
      in
      let result = run_with_exit ~input 0 [ "lsp" ] in
      equal_string ~expected:"" result.stderr;
      containing result.stdout
        {|"method":"ag2o/didCheck","params":{"uri":"untitled:/goals.agda","version":4,"goalCount":1}|};
      let nat handle =
        {|{"text":"Nat","spans":[{"start":0,"end":3,"kind":"datatype","definition":{"uri":"agx-builtin:/Agda.Builtin.Nat.agda","range":{"start":{"line":7,"character":5},"end":{"line":7,"character":8}}},"term":"|}
        ^ handle ^ {|/a0"}],"term":"|} ^ handle ^ {|"}|}
      in
      containing result.stdout
        ({|"type":|} ^ nat "0:4:0:t" ^ {|,"context":[{"name":"n","type":|}
       ^ nat "0:4:0:c0" ^ {|,"kind":"local"}],"contents":"n"|});
      containing result.stdout {|"id":3,"result":{"version":4,"goal":{"id":"0"|};
      containing result.stdout
        {|"id":6,"result":{"result":{"text":"n + 6","spans":[{"start":0,"end":1,"kind":"bound"},{"start":2,"end":3,"kind":"function","definition":{"uri":"agx-builtin:/Agda.Builtin.Nat.agda","range":|};
      containing result.stdout {|"to":"→"|});
  it "should republish diagnostics when a range edits an open transitive import"
    (fun () ->
      Exec.with_directory (fun directory ->
          let includes = Filename.concat directory "include files" in
          Unix.mkdir includes 0o700;
          let good =
            "module Base where\nopen import Agda.Builtin.Nat\nx : Nat\nx = 1\n"
          in
          let bad_body =
            "open import Agda.Builtin.Bool\nx : Bool\nx = true\n"
          in
          let bad = "module Base where\n" ^ bad_body in
          write (Filename.concat includes "Base.agda") good;
          write
            (Filename.concat includes "Middle.agda")
            "module Middle where\nopen import Base public\n";
          let root = "file://" ^ directory ^ "/Root.agda" in
          let other = "file://" ^ directory ^ "/Other.agda" in
          let base = "file://" ^ directory ^ "/include%20files/Base.agda" in
          let json pairs = Json.object_ pairs in
          let str = Json.string in
          let integer = Json.int in
          let frame body =
            let body = Json.render body in
            JsonRpc.frame_header (String.length body) ^ body
          in
          let notify method_ fields =
            frame (JsonRpc.notification ~method_ (json fields))
          in
          let document ?version uri fields =
            ( "textDocument",
              json
                (("uri", str uri)
                ::
                (match version with
                | None -> fields
                | Some n -> ("version", integer n) :: fields)) )
          in
          let open_ uri source =
            notify "textDocument/didOpen"
              [
                document ~version:1 uri
                  [ ("languageId", str "agda"); ("text", str source) ];
              ]
          in
          let change version fields =
            notify "textDocument/didChange"
              [
                document ~version base [];
                ("contentChanges", Json.array [ json fields ]);
              ]
          in
          let point line =
            json [ ("line", integer line); ("character", integer 0) ]
          in
          let raw body = JsonRpc.frame_header (String.length body) ^ body in
          let input =
            String.concat ""
              [
                raw
                  {|{"jsonrpc":"2.0","id":1,"method":"initialize","params":{"capabilities":{}}}|};
                open_ root
                  "module Root where\n\
                   open import Agda.Builtin.Nat\n\
                   open import Middle\n\
                   n : Nat\n\
                   n = x\n";
                open_ other "module Other where\nU : Set₁\nU = Set\n";
                open_ base good;
                change 2
                  [
                    ("range", json [ ("start", point 1); ("end", point 4) ]);
                    ("text", str bad_body);
                  ];
                change 1 [ ("text", str good) ];
                change 3 [ ("text", str bad) ];
                notify "textDocument/didClose" [ document base [] ];
                raw {|{"jsonrpc":"2.0","id":2,"method":"shutdown"}|};
                raw {|{"jsonrpc":"2.0","method":"exit"}|};
              ]
          in
          let result =
            run_with_exit ~input 0 [ "lsp"; "--include"; includes ]
          in
          equal_string ~expected:"" result.stderr;
          let field value name = Json.member value name in
          let cursor = ref 0 in
          let next () =
            if !cursor = String.length result.stdout then raise End_of_file;
            let ch = result.stdout.[!cursor] in
            incr cursor;
            ch
          in
          let rec messages acc =
            match JsonRpc.read_length next with
            | None -> List.rev acc
            | Some length -> (
                let body =
                  Json.parse (String.sub result.stdout !cursor length)
                in
                cursor := !cursor + length;
                match (field body "method", field body "params") with
                | Some method_, Some params
                  when method_ = str "textDocument/publishDiagnostics" ->
                    messages (params :: acc)
                | _ -> messages acc)
          in
          let diagnostics = messages [] in
          let for_uri uri =
            List.filter
              (fun value -> field value "uri" = Some (str uri))
              diagnostics
          in
          let root_messages = for_uri root in
          equal_int ~expected:1 (List.length (for_uri other));
          List.iter
            (fun value ->
              assert_eq ~expected:(Some (integer 1)) (field value "version"))
            root_messages;
          match
            List.map (fun value -> field value "diagnostics") root_messages
          with
          | [
           Some (Json.Array []);
           Some (Json.Array []);
           Some (Json.Array [ error ]);
           Some (Json.Array []);
          ] ->
              containing (Json.render error) "Bool !=< Nat"
          | _ -> fail (Json.render (Json.array root_messages))));
  it "should render rich, compact, and JSON diagnostics from the owning source"
    (fun () ->
      Exec.with_directory (fun directory ->
          let broken = Filename.concat directory "Broken.agda" in
          let root = Filename.concat directory "Root.agda" in
          write broken "module Broken where\nbad : Set\nbad = Set\n";
          write root "module Root where\nopen import Broken\n";
          let rich =
            run_with_exit 1
              [ "check"; "--diagnostics"; "rich"; "--color"; "never"; root ]
          in
          containing rich.stderr "bad = ⟦Set⟧";
          containing rich.stderr "Broken.agda:3:7";
          let compact =
            run_with_exit 1 [ "check"; "--diagnostics"; "compact"; root ]
          in
          equal_int ~expected:2
            (List.length (String.split_on_char '\n' compact.stderr));
          containing compact.stderr "typing: Set₁ !=< Set";
          let json =
            run_with_exit 1 [ "check"; "--diagnostics"; "json"; root ]
          in
          containing json.stderr "\"schema\":1";
          containing json.stderr "\"message\":\"Set₁ !=< Set\"";
          require
            (not (String.contains json.stderr '\027'))
            "JSON contains terminal color";
          let style = Filename.concat directory "Style.agda" in
          write style "U : Set₁  \nU = Set\n";
          containing
            (run_with_exit 1 [ "lint"; "--diagnostics"; "json"; style ]).stderr
            "\"replacement\":\"\"";
          let colored =
            run_with_exit 1 [ "check"; "--color"; "always"; root ]
          in
          require
            (String.contains colored.stderr '\027')
            "explicit rich color was ignored";
          ignore (run_with_exit 2 [ "check"; "--diagnostics"; "unknown"; root ])));
  it "should reject oversized argument lists before reading anything" (fun () ->
      let path = "missing.agda" in
      let invalid =
        [
          ( [ "dump"; "hir"; "--max-dump-bytes"; "0"; path ],
            "between 1 and 1048576" );
          ( [ "dump"; "hir"; "--max-dump-bytes"; "1048577"; path ],
            "between 1 and 1048576" );
          ("check" :: List.init 1025 (fun _ -> path), "at most 1024 files");
        ]
      in
      List.iter
        (fun (arguments, message) ->
          let result = run_with_exit 2 arguments in
          equal_string ~expected:"" result.stdout;
          containing result.stderr message)
        invalid);
  it "should read standard input in order alongside ordinary files" (fun () ->
      let fixture = List.hd fixtures in
      let source = "U : Set₁\nU = Set\n" in
      let stdin = (run_with_exit ~input:source 0 [ "check"; "-" ]).stdout in
      let disk = (run_with_exit 0 [ "check"; fixture ]).stdout in
      let both files =
        run_with_exit ~input:source 0 ([ "check"; "--jobs"; "2" ] @ files)
      in
      let prefix = both [ "-"; fixture ] and suffix = both [ fixture; "-" ] in
      equal_string ~expected:(stdin ^ disk) prefix.stdout;
      equal_string ~expected:(disk ^ stdin) suffix.stdout;
      equal_string ~expected:"" prefix.stderr;
      equal_string ~expected:"" suffix.stderr);
  it "should report the number of lint diagnostics past the display limit"
    (fun () ->
      let source = String.concat "" (List.init 70 (fun _ -> "x  \n")) in
      let result =
        run_with_exit ~input:source 1
          [ "lint"; "--diagnostics"; "compact"; "--color"; "auto"; "-" ]
      in
      equal_string ~expected:"" result.stdout;
      containing result.stderr "6 more diagnostics omitted";
      let lines =
        List.filter (( <> ) "") (String.split_on_char '\n' result.stderr)
      in
      equal_int ~expected:65 (List.length lines));
  it "should read empty, special, oversized, and unreadable inputs" (fun () ->
      Exec.with_directory (fun directory ->
          let path name = Filename.concat directory name in
          write (path "Empty.agda") "";
          containing (run_with_exit 0 [ "check"; path "Empty.agda" ]).stdout
            "(0 definitions)";
          containing (run_with_exit 0 [ "check"; "/dev/null" ]).stdout
            "(0 definitions)";
          write (path "Root.agda") "module Root where\nopen import Lib\n";
          write (path "Lib.agda") "";
          containing (run_with_exit 0 [ "check"; path "Root.agda" ]).stdout
            "(0 definitions)";
          write (path "Lib.agda") ("module Lib where\n" ^ String.make 64 '\n');
          let limited =
            run_with_exit 3 [ "check"; "--max-bytes"; "64"; path "Root.agda" ]
          in
          equal_string ~expected:"" limited.stdout;
          Unix.chmod (path "Lib.agda") 0o000;
          let denied =
            Fun.protect
              ~finally:(fun () -> Unix.chmod (path "Lib.agda") 0o600)
              (fun () -> run_with_exit 4 [ "check"; path "Root.agda" ])
          in
          containing denied.stderr "Permission denied"));
  it "should withhold the executable when the host linker fails" (fun () ->
      Exec.with_directory (fun directory ->
          let bin = Filename.concat directory "bin" in
          Unix.mkdir bin 0o700;
          Unix.symlink "/usr/bin/false" (Filename.concat bin "cc");
          let environment =
            Unix.environment () |> Array.to_list
            |> List.filter (fun value ->
                   not (String.starts_with ~prefix:"PATH=" value))
            |> fun retained -> Array.of_list (("PATH=" ^ bin) :: retained)
          in
          let output = Filename.concat directory "program" in
          let good = "open import Agda.Builtin.Nat\nmain : Nat\nmain = 42\n" in
          let failed =
            run_with_exit ~environment ~input:good 4
              [ "build"; "-o"; output; "-" ]
          in
          containing failed.stderr "host cc exited with status 1";
          require (not (Sys.file_exists output)) "failed link was published";
          equal_int ~expected:1 (Array.length (Sys.readdir directory))));
  it "should reject incomplete build and language server arguments" (fun () ->
      List.iter
        (fun arguments ->
          let result = run_with_exit 2 arguments in
          equal_string ~expected:"" result.stdout;
          containing result.stderr "build requires -o OUTPUT")
        [
          [ "build"; "-" ];
          [ "build"; "-o"; "-"; "-" ];
          [ "build"; "-o"; ""; "-" ];
        ];
      containing (run_with_exit 0 [ "build"; "--help" ]).stdout
        "Usage: ag2o build";
      containing (run_with_exit 2 [ "lsp"; "--include"; "" ]).stderr
        "lsp expects up to 64 nonempty include directories";
      let many =
        List.concat_map
          (fun index -> [ "--include"; "dir" ^ string_of_int index ])
          (List.init 65 Fun.id)
      in
      containing (run_with_exit 2 ("lsp" :: many)).stderr
        "lsp expects up to 64 nonempty include directories");
  it "should report lexical nesting exhaustion as a tooling limit" (fun () ->
      let input = String.concat "" (List.init 300 (fun _ -> "{- ")) in
      List.iter
        (fun command ->
          let result = run_with_exit ~input 3 [ command; "-" ] in
          equal_string ~expected:"" result.stdout;
          equal_string ~expected:"<stdin>: resource: tooling budget exhausted\n"
            result.stderr)
        [ "fmt"; "lint" ])
