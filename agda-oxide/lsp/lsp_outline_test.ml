let describe, require, equal_int, equal_string =
  Test.(describe, require, equal_int, equal_string)

let same, fail, assert_eq = Test.(same, fail, assert_eq)

let object_, field, int_field, messages =
  Lsp_fixture_test.(object_, field, int_field, messages)

let only, result, error_code, call =
  Lsp_fixture_test.(only, result, error_code, call)

let notify, initialize, uri, identifier =
  Lsp_fixture_test.(notify, initialize, uri, identifier)

let valid, open_document, change, replace =
  Lsp_fixture_test.(valid, open_document, change, replace)

let range, edit, document_params, format_params =
  Lsp_fixture_test.(range, edit, document_params, format_params)

let () =
  describe "lsp outline" @@ fun it ->
  it "should share one query graph between fmt, symbols, and check" (fun () ->
      let workspace = Workspace.create () in
      let session = Lsp.create ~workspace () in
      ignore (initialize session);
      ignore (open_document session (valid ^ "  "));
      let document = Option.get (Workspace.find workspace ~uri) in
      let checked = Result.get_ok (Workspace.check document) in
      (match result (call session "textDocument/formatting" format_params) with
      | Json.Array edits -> require (edits <> []) "lost formatting edits"
      | _ -> fail "expected formatting edits");
      (match
         result (call session "textDocument/documentSymbol" document_params)
       with
      | Json.Array [ symbol ] ->
          equal_string ~expected:"\"id\"" (Json.render (field symbol "name"))
      | _ -> fail "expected one document symbol");
      ignore (replace session 2 (valid ^ "  "));
      same checked (Result.get_ok (Workspace.check document));
      let counters = Workspace.statistics document in
      equal_int ~expected:1 counters.scans;
      equal_int ~expected:1 counters.parses;
      equal_int ~expected:1 counters.checks);
  it "should fold nested declarations without including a following sibling"
    (fun () ->
      let session = Lsp.create () in
      ignore (initialize session);
      let text =
        String.concat "\r\n"
          [
            "module identity where";
            "";
            "  module 入れ子 where";
            "    private";
            "      x : Set₁";
            "      x = missing";
            "";
            "  y : Set₁";
            "  y = Set";
            "";
            "  -- Trailing comment outside the fold.";
            "";
          ]
      in
      ignore (open_document session text);
      let fold first last =
        object_ [ ("startLine", Json.int first); ("endLine", Json.int last) ]
      in
      let request () =
        result (call session "textDocument/foldingRange" document_params)
      in
      assert_eq ~show:Json.render
        ~expected:(Json.array [ fold 2 5; fold 3 5 ])
        (request ());
      ignore (replace session 2 "module identity where\n  x = (\n");
      assert_eq ~show:Json.render ~expected:(Json.array []) (request ());
      ignore (replace session 3 text);
      assert_eq ~show:Json.render
        ~expected:(Json.array [ fold 2 5; fold 3 5 ])
        (request ()));
  it "should respect a client's folding range limit" (fun () ->
      let session = Lsp.create () in
      let capability =
        object_
          [
            ( "textDocument",
              object_
                [ ("foldingRange", object_ [ ("rangeLimit", Json.int 1) ]) ] );
          ]
      in
      ignore
        (call session "initialize" (object_ [ ("capabilities", capability) ]));
      ignore
        (open_document session
           "module identity where\n\
           \  module Nested where\n\
           \    private\n\
           \      A : Set₁\n\
           \      A = Set\n");
      assert_eq ~show:Json.render
        ~expected:
          (Json.array
             [ object_ [ ("startLine", Json.int 1); ("endLine", Json.int 4) ] ])
        (result (call session "textDocument/foldingRange" document_params)));
  it "should link only resolved imports and refresh them after edits" (fun () ->
      let session = Lsp.create () in
      ignore (initialize session);
      let source =
        "import {- 😀 -} Agda.Builtin.Nat as N\r\nopen N\r\n-- import Ghost\r\n"
      in
      ignore (open_document session source);
      let links () = call session "textDocument/documentLink" document_params in
      let expected =
        Json.array
          [
            object_
              [
                ("range", range (0, 16) (0, 32));
                ("target", Json.string "agx-builtin:/Agda.Builtin.Nat.agda");
              ];
          ]
      in
      assert_eq ~show:Json.render ~expected (result (links ()));
      assert_eq ~expected:[]
        (messages
           (notify session "$/cancelRequest" (object_ [ ("id", Json.int 7) ])));
      assert_eq ~show:Json.render ~expected (result (links ()));
      ignore (change session 2 [ edit (0, 16) (0, 32) "Missing" ]);
      assert_eq ~expected:(Json.array []) (result (links ()));
      ignore (replace session 3 "import (\n");
      assert_eq ~expected:(Json.array []) (result (links ()));
      ignore (replace session 4 source);
      assert_eq ~show:Json.render ~expected (result (links ()));
      ignore (change session 5 [ edit (0, 11) (0, 11) "x" ]);
      equal_int ~expected:(-32602) (error_code (links ())));
  it "should link nested imports in source order and omit qualified uses"
    (fun () ->
      let session = Lsp.create () in
      ignore (initialize session);
      ignore
        (open_document session
           "module Main where\n\
            import Agda.Builtin.Nat as N\n\
            module Nested where\n\
           \  open import Agda.Builtin.Bool using (Bool)\n\
           \  open N\n\
           \  int : Set\n\
           \  int = N.Nat\n");
      let link line first last target =
        object_
          [
            ("range", range (line, first) (line, last));
            ("target", Json.string target);
          ]
      in
      let links () = call session "textDocument/documentLink" document_params in
      assert_eq ~show:Json.render
        ~expected:
          (Json.array
             [
               link 1 7 23 "agx-builtin:/Agda.Builtin.Nat.agda";
               link 3 14 31 "agx-builtin:/Agda.Builtin.Bool.agda";
             ])
        (result (links ()));
      ignore
        (replace session 2 (String.concat "" (List.init 300 (fun _ -> "{- "))));
      equal_int ~expected:(-32001) (error_code (links ())));
  let selection session positions =
    call session "textDocument/selectionRange"
      (object_ [ ("textDocument", identifier); ("positions", positions) ])
  in
  let chains reply =
    let rec ranges value =
      field value "range"
      ::
      (match Json.member value "parent" with
      | None -> []
      | Some parent -> ranges parent)
    in
    match result reply with
    | Json.Array values -> List.map ranges values
    | _ -> fail "expected selection ranges"
  in
  it
    "should expand repeated UTF-16 cursors in request order from the same \
     syntax" (fun () ->
      let workspace = Workspace.create () in
      let session = Lsp.create ~workspace () in
      ignore (initialize session);
      ignore
        (open_document session
           "module M where\r\n  𝔸 = suc (suc zero)\r\n  b = 𝔸\r\n-- 😀 tail\r\n");
      let document = Option.get (Workspace.find workspace ~uri) in
      let before = Workspace.statistics document in
      let positions =
        Json.array
          [
            Wire.point 1 17;
            Wire.point 1 2;
            Wire.point 1 17;
            Wire.point 3 5;
            Wire.point 4 99;
          ]
      in
      let whole = range (0, 0) (4, 0) in
      let clause = range (1, 2) (1, 21) in
      let zero =
        [
          range (1, 16) (1, 20);
          range (1, 12) (1, 20);
          range (1, 11) (1, 21);
          range (1, 7) (1, 21);
          clause;
          whole;
        ]
      in
      assert_eq
        ~show:(fun lists ->
          Json.render (Json.array (List.map Json.array lists)))
        ~expected:
          [
            zero;
            [ range (1, 2) (1, 4); clause; whole ];
            zero;
            [ range (3, 0) (3, 10); whole ];
            [ range (4, 0) (4, 0); whole ];
          ]
        (chains (selection session positions));
      assert_eq ~expected:before (Workspace.statistics document));
  it "should stop a nested selection before the next sibling declaration"
    (fun () ->
      let session = Lsp.create () in
      ignore (initialize session);
      ignore
        (open_document session
           "module Main where\n\
           \  module M where\n\
           \    f : Set → (Set → Set)\n\
           \  x = Set\n");
      let whole = range (0, 0) (4, 0) in
      assert_eq
        ~expected:
          [
            [
              range (2, 15) (2, 18);
              range (2, 15) (2, 24);
              range (2, 14) (2, 25);
              range (2, 8) (2, 25);
              range (2, 4) (2, 25);
              range (1, 2) (2, 25);
              whole;
            ];
            [ range (3, 1) (3, 1); whole ];
          ]
        (chains
           (selection session (Json.array [ Wire.point 2 16; Wire.point 3 1 ]))));
  it "should drop stale expression ranges during a broken edit and recover"
    (fun () ->
      let session = Lsp.create () in
      ignore (initialize session);
      ignore (open_document session "x : Set₁\nx = (Set)\n");
      let select () =
        chains (selection session (Json.array [ Wire.point 1 6 ]))
      in
      let name = range (1, 5) (1, 8) and whole = range (0, 0) (2, 0) in
      let parsed =
        [ [ name; range (1, 4) (1, 9); range (1, 0) (1, 9); whole ] ]
      in
      assert_eq ~expected:parsed (select ());
      ignore (change session 2 [ edit (1, 8) (1, 9) "" ]);
      assert_eq ~expected:[ [ name; whole ] ] (select ());
      ignore (change session 3 [ edit (1, 8) (1, 8) ")" ]);
      assert_eq ~expected:parsed (select ()));
  it
    "should reject invalid selection positions without returning a partial list"
    (fun () ->
      let session = Lsp.create () in
      ignore (initialize session);
      ignore (open_document session "😀 : Set₁\n");
      let point = Wire.point 0 0 in
      assert_eq ~expected:[] (chains (selection session (Json.array [])));
      List.iter
        (fun positions ->
          equal_int ~expected:(-32602)
            (error_code (selection session positions)))
        [
          Json.null;
          Json.array [ point; Wire.point 0 1 ];
          Json.array [ Wire.point 2 0 ];
          Json.array [ Wire.point 0 (-1) ];
          Json.array [ object_ [] ];
        ];
      ignore (change session 2 [ edit (0, 1) (0, 1) "x" ]);
      equal_int ~expected:(-32602)
        (error_code (selection session (Json.array [ point ]))));
  it "should fit the largest selection reply and reject excess work" (fun () ->
      let session = Lsp.create () in
      ignore (initialize session);
      let nested n =
        "x : " ^ String.make n '(' ^ "Set" ^ String.make n ')' ^ "\n"
      in
      let positions count =
        Json.array (List.init count (fun _ -> Wire.point 0 66))
      in
      ignore (open_document session (nested 61));
      let full = selection session (positions 64) in
      let ranges = chains full in
      equal_int ~expected:64 (List.length ranges);
      equal_int ~expected:64 (List.length (List.hd ranges));
      assert_eq ~expected:(only full) (Json.parse (Lsp.encode (only full)));
      let exhausted count =
        equal_int ~expected:(-32001)
          (error_code (selection session (positions count)))
      in
      exhausted 65;
      ignore (replace session 2 (nested 62));
      exhausted 1;
      ignore
        (replace session 3 (String.concat "" (List.init 300 (fun _ -> "{- "))));
      exhausted 1);
  it "should outline datatype and constructor symbols from source" (fun () ->
      let session = Lsp.create () in
      ignore (initialize session);
      ignore
        (open_document session
           "data Nat : Set where\n  zero : Nat\n  suc : Nat → Nat\n");
      match
        result (call session "textDocument/documentSymbol" document_params)
      with
      | Json.Array symbols ->
          let actual =
            List.map
              (fun symbol ->
                (Json.render (field symbol "name"), int_field symbol "kind"))
              symbols
          in
          require
            (actual = [ ("\"Nat\"", 10); ("\"zero\"", 9); ("\"suc\"", 9) ])
            "datatype and constructor outlines lost source order or symbol \
             kinds"
      | _ -> fail "expected datatype outline symbols")
