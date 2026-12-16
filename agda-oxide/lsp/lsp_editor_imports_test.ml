let describe, equal_int, require, fail =
  Test.(describe, equal_int, require, fail)

let assert_eq = Test.assert_eq

(* Every recheck of a warm session, which restores checked imports, must
   answer as a session that elaborates every import again. The disk and the
   open buffers change between the steps, so the warm session has to notice
   each change through its recorded inputs. *)
let () =
  describe "lsp editor imports" @@ fun it ->
  let object_ = Json.object_ in
  let base_path = "/p/Base.agda" and lib_path = "/p/Lib.agda" in
  let root_uri = "file:///p/Root.agda" and lib_uri = "file:///p/Lib.agda" in
  let base_text = "module Base where\ndata B : Set where\n  b₀ b₁ : B\n" in
  let lib_text =
    "module Lib where\n\
     open import Base public\n\
     -- | The other one.\n\
     flip : B → B\n\
     flip b₀ = b₁\n\
     flip b₁ = b₀\n"
  in
  let root ?(options = "{-# OPTIONS --no-sized-types #-}\n") body =
    options
    ^ "module Root where\n\
       open import Agda.Builtin.Nat\n\
       open import Lib\n\
       twice : B → B\n\
       twice x = flip (flip x)\n\
       count : Nat\n\
       count = suc zero\n" ^ body
  in
  let session ?(on_read = fun () -> ()) ~warm disk =
    let import_limits =
      if warm then Check.default_editor_limits
      else
        {
          Check.default_editor_limits with
          max_prefixes = 0;
          max_checkpoints = 0;
        }
    in
    let workspace = Workspace.create ~import_limits () in
    let files =
      {
        Lsp.includes = [];
        read =
          (fun path ~limit:_ ->
            on_read ();
            Ok (Option.map Source.of_string (Hashtbl.find_opt disk path)));
        libraries = None;
      }
    in
    let session = Lsp.create ~workspace () in
    let handle value = (Lsp.handle ~files session value).messages in
    let call method_ params =
      handle
        (object_
           [
             ("jsonrpc", Json.string "2.0");
             ("id", Json.int 7);
             ("method", Json.string method_);
             ("params", params);
           ])
    in
    ignore (call "initialize" (object_ [ ("capabilities", object_ []) ]));
    (workspace, handle, call)
  in
  let item uri version text =
    object_
      [
        ( "textDocument",
          object_
            [
              ("uri", Json.string uri);
              ("languageId", Json.string "agda");
              ("version", Json.int version);
              ("text", Json.string text);
            ] );
      ]
  in
  let changed uri version text =
    object_
      [
        ( "textDocument",
          object_ [ ("uri", Json.string uri); ("version", Json.int version) ] );
        ("contentChanges", Json.array [ object_ [ ("text", Json.string text) ] ]);
      ]
  in
  let position line character =
    object_
      [
        ("textDocument", object_ [ ("uri", Json.string root_uri) ]);
        ( "position",
          object_ [ ("line", Json.int line); ("character", Json.int character) ]
        );
      ]
  in
  (* Check hovers, definitions, import links and semantic tokens together. *)
  let queries call =
    let document =
      object_ [ ("textDocument", object_ [ ("uri", Json.string root_uri) ]) ]
    in
    List.concat_map
      (fun (line, character) ->
        call "textDocument/hover" (position line character)
        @ call "textDocument/definition" (position line character))
      [ (2, 12); (3, 12); (4, 8); (5, 10); (5, 16); (7, 9) ]
    @ call "textDocument/documentLink" document
    @ call "textDocument/semanticTokens/full" document
  in
  let notification method_ params = Json_rpc.notification ~method_ params in
  it "should link a direct Unicode import without reading files again"
    (fun () ->
      let disk = Hashtbl.create 2 and reads = ref 0 in
      Hashtbl.replace disk base_path base_text;
      let text = "module 𝔸 where\nopen import Base public\n" in
      Hashtbl.replace disk "/p/𝔸.agda" text;
      let _, handle, call =
        session ~on_read:(fun () -> incr reads) ~warm:true disk
      in
      let open_file uri text =
        ignore (handle (notification "textDocument/didOpen" (item uri 1 text)))
      in
      open_file root_uri "module Root where\nopen import 𝔸\n";
      let document uri =
        object_ [ ("textDocument", object_ [ ("uri", Json.string uri) ]) ]
      in
      let expect target =
        let before = !reads in
        let expected =
          Json.array
            [
              object_
                [
                  ( "range",
                    object_
                      [ ("start", Wire.point 1 12); ("end", Wire.point 1 14) ]
                  );
                  ("target", Json.string target);
                ];
            ]
        in
        match call "textDocument/documentLink" (document root_uri) with
        | [ reply ] ->
            assert_eq ~show:Json.render ~expected
              (Option.get (Json.member reply "result"));
            equal_int ~expected:before !reads
        | _ -> fail "expected one document link reply"
      in
      let file = "file:///p/%F0%9D%94%B8.agda" in
      let overlay = "file://localhost/p/%F0%9D%94%B8.agda" in
      expect file;
      open_file overlay ("\r\n" ^ text);
      expect overlay;
      ignore (handle (notification "textDocument/didClose" (document overlay)));
      expect file);
  it "should return the open import's exact URI until it closes" (fun () ->
      let disk = Hashtbl.create 2 in
      Hashtbl.replace disk base_path base_text;
      Hashtbl.replace disk lib_path lib_text;
      let _, handle, call = session ~warm:true disk in
      let open_file uri text =
        ignore (handle (notification "textDocument/didOpen" (item uri 1 text)))
      in
      let expect_definition uri line =
        let range =
          object_ [ ("start", Wire.point line 0); ("end", Wire.point line 4) ]
        in
        let expected = object_ [ ("uri", Json.string uri); ("range", range) ] in
        match call "textDocument/definition" (position 5 10) with
        | [ reply ] ->
            assert_eq ~show:Json.render ~expected
              (Option.get (Json.member reply "result"))
        | _ -> fail "expected one definition reply"
      in
      open_file root_uri (root "");
      expect_definition lib_uri 3;
      let overlay = "file://localhost/p/%4Cib.agda" in
      open_file overlay ("\r\n" ^ lib_text);
      expect_definition overlay 4;
      ignore
        (handle
           (notification "textDocument/didClose"
              (object_
                 [ ("textDocument", object_ [ ("uri", Json.string overlay) ]) ])));
      expect_definition lib_uri 3);
  it "should answer warm rechecks as a cold session does" (fun () ->
      let disk = Hashtbl.create 4 in
      Hashtbl.replace disk base_path base_text;
      let warm_workspace, warm, warm_call = session ~warm:true disk in
      let _, cold, cold_call = session ~warm:false disk in
      let step label message =
        let render values = String.concat "\n" (List.map Json.render values) in
        let expected = cold message @ queries cold_call in
        let actual = warm message @ queries warm_call in
        if render expected <> render actual then
          Test.failf "%s:\nexpected\n%s\nactual\n%s" label (render expected)
            (render actual)
      in
      let statistics () =
        Check.editor_statistics (Workspace.imports warm_workspace)
      in
      step "open Lib"
        (notification "textDocument/didOpen" (item lib_uri 1 lib_text));
      step "open Root"
        (notification "textDocument/didOpen" (item root_uri 1 (root "")));
      step "edit Root"
        (notification "textDocument/didChange"
           (changed root_uri 2 (root "other : B\nother = twice b₀\n")));
      step "break Root"
        (notification "textDocument/didChange"
           (changed root_uri 3 (root "other : B\nother = count\n")));
      require ((statistics ()).hits >= 2) "the edits restored no imports";
      equal_int ~expected:0 (statistics ()).invalidations;
      step "edit the open import"
        (notification "textDocument/didChange"
           (changed lib_uri 2 (lib_text ^ "flop : B → B\nflop x = flip x\n")));
      equal_int ~expected:1 (statistics ()).invalidations;
      step "use the edited import"
        (notification "textDocument/didChange"
           (changed root_uri 4 (root "other : B\nother = flop b₁\n")));
      Hashtbl.replace disk base_path
        (base_text ^ "data C : Set where\n  c : C\n");
      step "change a transitive import on disk"
        (notification "workspace/didChangeWatchedFiles"
           (object_
              [
                ( "changes",
                  Json.array
                    [
                      object_
                        [
                          ("uri", Json.string "file:///p/Base.agda");
                          ("type", Json.int 2);
                        ];
                    ] );
              ]));
      (* Both prefixes read Base: Lib's own and the root's. *)
      equal_int ~expected:3 (statistics ()).invalidations;
      let captures = (statistics ()).captures in
      step "change the root's options"
        (notification "textDocument/didChange"
           (changed root_uri 5
              (root ~options:"{-# OPTIONS --no-guardedness #-}\n"
                 "other : B\nother = flop b₁\n")));
      equal_int ~expected:(captures + 1) (statistics ()).captures;
      step "refuse an import under the root's options"
        (notification "textDocument/didChange"
           (changed root_uri 6
              (root ~options:"{-# OPTIONS --safe --without-K #-}\n"
                 "other : B\nother = flop b₁\n")));
      step "close the open import"
        (notification "textDocument/didClose"
           (object_
              [ ("textDocument", object_ [ ("uri", Json.string lib_uri) ]) ]));
      step "check without the open import"
        (notification "textDocument/didChange"
           (changed root_uri 7 (root "other : B\nother = flip b₁\n")));
      Hashtbl.replace disk lib_path lib_text;
      step "read the import from disk"
        (notification "textDocument/didChange"
           (changed root_uri 8 (root "other : C\nother = c\n")));
      require ((statistics ()).hits >= 6) "too few rechecks restored imports")
