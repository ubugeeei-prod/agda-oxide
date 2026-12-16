let describe, equal_string, assert_eq = Test.(describe, equal_string, assert_eq)

let () =
  describe "document imports" @@ fun it ->
  let diagnose ~read uri =
    let source = "module Main where\nopen import Lib\nx : Set₁\nx = U\n" in
    let input =
      ref
        [
          {|{"jsonrpc":"2.0","id":1,"method":"initialize","params":{"capabilities":{}}}|};
          Printf.sprintf
            {|{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{"textDocument":{"uri":%s,"languageId":"agda","text":%s,"version":1}}}|}
            (Json.render (Json.string uri))
            (Json.render (Json.string source));
          {|{"jsonrpc":"2.0","id":2,"method":"shutdown"}|};
          {|{"jsonrpc":"2.0","method":"exit"}|};
        ]
    in
    let output = ref [] in
    let files = { Lsp.includes = [ "/include" ]; read; libraries = None } in
    let status =
      Lsp.run ~files (Lsp.create ())
        ~next:(fun () ->
          match !input with
          | [] -> None
          | body :: rest ->
              input := rest;
              Some body)
        ~send:(fun body -> output := Json.parse body :: !output)
    in
    Test.equal_int ~expected:0 status;
    let diagnostics =
      List.find_map
        (fun value ->
          Option.bind (Json.member value "params") (fun params ->
              Json.member params "diagnostics"))
        !output
    in
    match diagnostics with
    | Some (Json.Array values) ->
        List.map (fun value -> Option.get (Json.member value "message")) values
    | _ -> Test.fail "expected a diagnostics notification"
  in
  it "should decode a local URI and search include roots in order" (fun () ->
      let paths = ref [] in
      let read path ~limit:_ =
        paths := path :: !paths;
        if path = "/include/Lib.agda" then
          Ok (Some (Source.of_string "module Lib where\nU : Set₁\nU = Set\n"))
        else Ok None
      in
      let messages =
        diagnose ~read "file://localhost/project%20files/Main.agda"
      in
      assert_eq ~expected:[] messages;
      assert_eq
        ~expected:
          [
            "/project files/Lib.agda";
            "/include/Lib.agda";
            "/include/Lib.lagda";
            "/include/Lib.lagda.md";
            "/include/Lib.lagda.tex";
          ]
        (List.rev !paths));
  it "should go to a definition in an imported file by its file URI" (fun () ->
      let read path ~limit:_ =
        if path = "/project files/Lib.agda" then
          Ok (Some (Source.of_string "module Lib where\n\nU : Set₁\nU = Set\n"))
        else Ok None
      in
      let uri = "file:///project%20files/Main.agda" in
      let source = "module Main where\nopen import Lib\nx : Set₁\nx = U\n" in
      let input =
        ref
          [
            {|{"jsonrpc":"2.0","id":1,"method":"initialize","params":{"capabilities":{}}}|};
            Printf.sprintf
              {|{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{"textDocument":{"uri":%s,"languageId":"agda","text":%s,"version":1}}}|}
              (Json.render (Json.string uri))
              (Json.render (Json.string source));
            Printf.sprintf
              {|{"jsonrpc":"2.0","id":3,"method":"textDocument/definition","params":{"textDocument":{"uri":%s},"position":{"line":3,"character":4}}}|}
              (Json.render (Json.string uri));
            {|{"jsonrpc":"2.0","method":"exit"}|};
          ]
      in
      let output = ref [] in
      let files = { Lsp.includes = []; read; libraries = None } in
      ignore
        (Lsp.run ~files (Lsp.create ())
           ~next:(fun () ->
             match !input with
             | [] -> None
             | body :: rest ->
                 input := rest;
                 Some body)
           ~send:(fun body -> output := Json.parse body :: !output));
      let reply =
        List.find
          (fun value -> Json.member value "id" = Some (Json.int 3))
          !output
      in
      equal_string
        ~expected:
          {|{"uri":"file:///project%20files/Lib.agda","range":{"start":{"line":2,"character":0},"end":{"line":2,"character":1}}}|}
        (Json.render (Option.get (Json.member reply "result"))));
  it "should read literate modules from the document's include roots" (fun () ->
      let read path ~limit:_ =
        if path = "/include/Lib.lagda.md" then
          Ok
            (Some
               (Source.of_string
                  "Notes\n```agda\nmodule Lib where\nU : Set₁\nU = Set\n```\n"))
        else Ok None
      in
      assert_eq ~expected:[] (diagnose ~read "file:///project/Main.agda"));
  it "should stop searching when the reader refuses an import" (fun () ->
      let read path ~limit:_ =
        equal_string ~expected:"/project/Lib.agda" path;
        Error (Check.Import_read "reader refused access")
      in
      let messages = diagnose ~read "file:///project/Main.agda" in
      assert_eq ~expected:[ Json.string "reader refused access" ] messages);
  it "should keep virtual and malformed file URIs away from the reader"
    (fun () ->
      let read _ ~limit:_ = Test.fail "unexpected file read" in
      List.iter
        (fun uri ->
          assert_eq
            ~expected:[ Json.string "module not found: Lib" ]
            (diagnose ~read uri))
        [
          "untitled:Main.agda";
          "file:///project%00/Main.agda";
          "file://remote/project/Main.agda";
        ]);
  it "should normalize dot segments and decode hexadecimal escapes" (fun () ->
      let first_read uri =
        let paths = ref [] in
        let read path ~limit:_ =
          paths := path :: !paths;
          Ok None
        in
        ignore (diagnose ~read uri);
        List.hd (List.rev !paths)
      in
      List.iter
        (fun (uri, expected) -> equal_string ~expected (first_read uri))
        [
          ("file:///a/./b/../%41%62c//Main.agda", "/a/Abc/Lib.agda");
          ("file:///../../p/Main.agda", "/p/Lib.agda");
          ("file:///%c3%a9/%C3%A9/Main.agda", "/\xc3\xa9/\xc3\xa9/Lib.agda");
          ("file:///p%2Fq/Main.agda", "/p/q/Lib.agda");
        ]);
  it "should reject malformed escapes, queries, fragments, and empty paths"
    (fun () ->
      let read _ ~limit:_ = Test.fail "unexpected file read" in
      List.iter
        (fun uri ->
          assert_eq
            ~expected:[ Json.string "module not found: Lib" ]
            (diagnose ~read uri))
        [
          "file://";
          "file:///p/%zz/Main.agda";
          "file:///p/%4g/Main.agda";
          "file:///p/Main.agda%4";
          "file:///p/Main.agda?query";
          "file:///p/Main.agda#fragment";
          "file:///p/%ff/Main.agda";
        ]);
  it "should refuse file URIs that name a directory" (fun () ->
      let read _ ~limit:_ = Test.fail "unexpected file read" in
      List.iter
        (fun uri ->
          assert_eq
            ~expected:[ Json.string "module not found: Lib" ]
            (diagnose ~read uri))
        [
          "file:///";
          "file://localhost/";
          "file:///project/";
          "file:///project%2F";
          "file:///project/.";
          "file:///project/Main.agda/..";
        ]);
  it "should refresh only dependent documents when a closed import changes"
    (fun () ->
      let root = "file:///project/Main.agda" in
      let other = "file:///project/Other.agda" in
      let base = "file:///project/Base.agda" in
      let good =
        "module Base where\nopen import Agda.Builtin.Nat\nx : Nat\nx = 0\n"
      in
      let bad =
        "module Base where\nopen import Agda.Builtin.Bool\nx : Bool\nx = true\n"
      in
      let disk = ref (Some good) in
      let read path ~limit:_ =
        let source =
          match path with
          | "/project/Base.agda" -> !disk
          | "/project/Middle.agda" ->
              Some "module Middle where\nopen import Base public\n"
          | _ -> None
        in
        Ok (Option.map Source.of_string source)
      in
      let open_ uri text =
        Json_rpc.notification ~method_:"textDocument/didOpen"
          (Json.object_
             [
               ( "textDocument",
                 Json.object_
                   [
                     ("uri", Json.string uri);
                     ("languageId", Json.string "agda");
                     ("version", Json.int 1);
                     ("text", Json.string text);
                   ] );
             ])
        |> Json.render
      in
      let watch events =
        Json_rpc.notification ~method_:"workspace/didChangeWatchedFiles"
          (Json.object_
             [
               ( "changes",
                 Json.array
                   (List.map
                      (fun (uri, kind) ->
                        Json.object_
                          [ ("uri", Json.string uri); ("type", Json.int kind) ])
                      events) );
             ])
        |> Json.render
      in
      let close =
        Json_rpc.notification ~method_:"textDocument/didClose"
          (Json.object_
             [ ("textDocument", Json.object_ [ ("uri", Json.string base) ]) ])
        |> Json.render
      in
      let initialized =
        {|{"jsonrpc":"2.0","method":"initialized","params":{}}|}
      in
      let inputs =
        [
          ( Some good,
            {|{"jsonrpc":"2.0","id":1,"method":"initialize","params":{"capabilities":{"workspace":{"didChangeWatchedFiles":{"dynamicRegistration":true}}}}}|}
          );
          (Some good, initialized);
          ( Some good,
            {|{"jsonrpc":"2.0","id":"agx-watch-imports","result":null}|} );
          (Some good, initialized);
          ( Some good,
            open_ root
              "module Main where\n\
               open import Agda.Builtin.Nat\n\
               open import Middle\n\
               n : Nat\n\
               n = x\n" );
          (Some good, open_ other "module Other where\nU : Set₁\nU = Set\n");
          ( Some bad,
            watch
              [ (base, 2); (base, 2); ("file:///project/Unrelated.agda", 1) ] );
          (Some good, watch [ (base, 2) ]);
          (None, watch [ (base, 3) ]);
          (Some good, watch [ (base, 1) ]);
          (Some good, open_ base good);
          (Some bad, watch [ (base, 2) ]);
          (Some bad, close);
          (Some bad, {|{"jsonrpc":"2.0","id":2,"method":"shutdown"}|});
          (Some bad, {|{"jsonrpc":"2.0","method":"exit"}|});
        ]
      in
      let files = { Lsp.includes = []; read; libraries = None } in
      let session = Lsp.create () in
      let steps =
        List.map
          (fun (source, body) ->
            disk := source;
            Lsp.receive ~files session body)
          inputs
      in
      let last = List.hd (List.rev steps) in
      assert_eq ~expected:(Some 0) last.exit_code;
      let output =
        List.concat_map (fun (step : Lsp.step) -> step.messages) steps
      in
      let method_ name value =
        Json.member value "method" = Some (Json.string name)
      in
      let registration =
        List.filter (method_ "client/registerCapability") output
      in
      Test.equal_int ~expected:1 (List.length registration);
      let register = List.hd registration in
      assert_eq
        ~expected:
          (Json.parse
             {|{"jsonrpc":"2.0","id":"agx-watch-imports","method":"client/registerCapability","params":{"registrations":[{"id":"agx-watch-imports","method":"workspace/didChangeWatchedFiles","registerOptions":{"watchers":[{"globPattern":"**/*.agda"},{"globPattern":"**/*.lagda"},{"globPattern":"**/*.lagda.md"},{"globPattern":"**/*.lagda.tex"},{"globPattern":"**/*.agda-lib"}]}}]}}|})
        register;
      assert_eq ~expected:[]
        (List.filter (fun value -> Json.member value "error" <> None) output);
      let diagnostics uri =
        List.filter_map
          (fun value ->
            if method_ "textDocument/publishDiagnostics" value then
              let params = Option.get (Json.member value "params") in
              if Json.member params "uri" = Some (Json.string uri) then
                Some params
              else None
            else None)
          output
      in
      let counts =
        List.map
          (fun params ->
            assert_eq
              ~expected:(Some (Json.int 1))
              (Json.member params "version");
            match Json.member params "diagnostics" with
            | Some (Json.Array diagnostics) -> List.length diagnostics
            | _ -> Test.fail "expected diagnostics")
          (diagnostics root)
      in
      assert_eq ~expected:[ 0; 1; 0; 1; 0; 0; 1 ] counts;
      Test.equal_int ~expected:1 (List.length (diagnostics other)))
