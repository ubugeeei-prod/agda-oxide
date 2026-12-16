let describe, require, equal_int = Test.(describe, require, equal_int)
let equal_string, fail, assert_eq = Test.(equal_string, fail, assert_eq)

let () =
  describe "navigate" @@ fun it ->
  let object_ = Json.object_ in
  let field value name = Option.get (Json.member value name) in
  let int_field value name = Option.get (Json.integer (field value name)) in
  let only (step : Lsp.step) =
    match step.messages with
    | [ value ] -> value
    | _ -> fail "expected one protocol message"
  in
  let result step = field (only step) "result" in
  let error_code step = int_field (field (only step) "error") "code" in
  let call session method_ params =
    Lsp.receive session
      (Json.render
         (object_
            [
              ("jsonrpc", Json.string "2.0");
              ("id", Json.int 7);
              ("method", Json.string method_);
              ("params", params);
            ]))
  in
  let notify session method_ params =
    Lsp.handle session (Json_rpc.notification ~method_ params)
  in
  let initialize session =
    ignore
      (call session "initialize" (object_ [ ("capabilities", object_ []) ]))
  in
  let uri = "file:///identity.agda" in
  let identifier = object_ [ ("uri", Json.string uri) ] in
  let open_document session text =
    notify session "textDocument/didOpen"
      (object_
         [
           ( "textDocument",
             object_
               [
                 ("uri", Json.string uri);
                 ("languageId", Json.string "agda");
                 ("version", Json.int 1);
                 ("text", Json.string text);
               ] );
         ])
  in
  let replace session version text =
    notify session "textDocument/didChange"
      (object_
         [
           ( "textDocument",
             object_ [ ("uri", Json.string uri); ("version", Json.int version) ]
           );
           ( "contentChanges",
             Json.array [ object_ [ ("text", Json.string text) ] ] );
         ])
  in
  let range first last =
    let position (line, character) =
      object_ [ ("line", Json.int line); ("character", Json.int character) ]
    in
    object_ [ ("start", position first); ("end", position last) ]
  in
  let navigation_source =
    "open import Agda.Builtin.Nat\n\
     -- | Two, by construction. Apply `suc` twice.\n\
     two : Nat\n\
     two = suc (suc zero)\n\
     \u{1D538} : Nat\n\
     \u{1D538} = two + 1\n"
  in
  let position line character =
    object_
      [
        ("textDocument", identifier);
        ( "position",
          object_ [ ("line", Json.int line); ("character", Json.int character) ]
        );
      ]
  in
  let hover_text session line character =
    match
      result (call session "textDocument/hover" (position line character))
    with
    | Json.Null -> None
    | reply ->
        let contents = field reply "contents" in
        equal_string ~expected:"\"markdown\""
          (Json.render (field contents "kind"));
        Some (Json.render (field contents "value"), field reply "range")
  in
  it "should hover a datatype with its constructors, input and definition"
    (fun () ->
      let session = Lsp.create () in
      ignore
        (call session "initialize"
           (object_
              [
                ("capabilities", object_ []);
                ( "initializationOptions",
                  object_
                    [
                      ( "ag2o",
                        object_
                          [
                            ( "hover",
                              object_ [ ("commandLinks", Json.bool true) ] );
                          ] );
                    ] );
              ]));
      ignore
        (open_document session "data ℕ : Set where\n  zero : ℕ\n  suc : ℕ → ℕ\n");
      let at = position 0 5 in
      let hover = result (call session "textDocument/hover" at) in
      let reveal =
        "%5B%7B%22uri%22%3A%22file%3A%2F%2F%2Fidentity.agda%22%2C%22range%22%3A%7B%22start%22%3A%7B%22line%22%3A0%2C%22character%22%3A5%7D%2C%22end%22%3A%7B%22line%22%3A0%2C%22character%22%3A6%7D%7D%7D%5D"
      in
      let expected =
        "```agda\n\
         data ℕ : Set\n\
         ```\n\n\
         **data type** · `ℕ`\n\n\
         Constructors:\n\
         ```agda\n\
         zero : ℕ\n\
         suc  : ℕ → ℕ\n\
         ```\n\n\
         ---\n\n\
         Input: `ℕ` `\\bN`  \n\
         Defined at [identity.agda:1](file:///identity.agda#L1)  \n\
         [Go to definition](command:ag2o.revealDefinition?" ^ reveal
        ^ ") · [Show in infoview](command:ag2o.showInfoview?"
      in
      let text =
        match field (field hover "contents") "value" with
        | Json.String text -> text
        | other -> Json.render other
      in
      (* The infoview link's argument follows. *)
      equal_string ~expected
        (String.sub text 0 (min (String.length expected) (String.length text)));
      equal_string
        ~expected:
          "{\"version\":1,\"range\":{\"start\":{\"line\":0,\"character\":5},\"end\":{\"line\":0,\"character\":6}},\"name\":\"ℕ\",\"kind\":\"data \
           type\",\"signature\":{\"text\":\"ℕ : \
           Set\"},\"qualified\":\"ℕ\",\"constructors\":[{\"name\":\"zero\",\"type\":{\"text\":\"ℕ\"}},{\"name\":\"suc\",\"type\":{\"text\":\"ℕ \
           → \
           ℕ\"}}],\"definition\":{\"uri\":\"file:///identity.agda\",\"range\":{\"start\":{\"line\":0,\"character\":5},\"end\":{\"line\":0,\"character\":6}}},\"input\":[{\"character\":\"ℕ\",\"key\":\"\\\\bN\"}]}"
        (Json.render (result (call session "ag2o/hoverInfo" at))));
  it "should hover with the checker's types, kinds, bindings, and comments"
    (fun () ->
      let session = Lsp.create () in
      initialize session;
      ignore (open_document session navigation_source);
      (match hover_text session 3 7 with
      | Some (text, range_value) ->
          require (Test.contains text "suc : Nat → Nat") "constructor type";
          require
            (Test.contains text
               "**constructor** of `Nat` · `Agda.Builtin.Nat.suc`")
            "constructor kind";
          require (Test.contains text "BUILTIN SUC") "builtin binding";
          assert_eq ~show:Json.render
            ~expected:(range (3, 6) (3, 9))
            range_value
      | None -> fail "expected a hover for suc");
      (match hover_text session 2 1 with
      | Some (text, _) ->
          require (Test.contains text "two : Nat") "declared type";
          require (Test.contains text "Two, by construction.") "doc comment"
      | None -> fail "expected a hover for two");
      (* After a surrogate pair, columns count UTF-16 code units. *)
      (match hover_text session 5 6 with
      | Some (text, range_value) ->
          require (Test.contains text "two : Nat") "use after a surrogate pair";
          assert_eq ~show:Json.render
            ~expected:(range (5, 5) (5, 8))
            range_value
      | None -> fail "expected a hover after a surrogate pair");
      (match hover_text session 5 0 with
      | Some (text, range_value) ->
          require
            (Test.contains text "**function** · `\u{1D538}`"
            && not (Test.contains text "in module"))
            "a name made of a surrogate pair";
          assert_eq ~show:Json.render
            ~expected:(range (5, 0) (5, 2))
            range_value
      | None -> fail "expected a hover for a surrogate pair name");
      (match hover_text session 5 12 with
      | Some (text, _) ->
          require (Test.contains text "1 : Nat") "literal type";
          require (Test.contains text "BUILTIN NATURAL") "literal binding"
      | None -> fail "expected a hover for a literal");
      assert_eq ~expected:None (hover_text session 1 0);
      equal_int ~expected:(-32602)
        (error_code (call session "textDocument/hover" (position 5 1))));
  let initialize_hover session formats =
    let hover = object_ [ ("contentFormat", formats) ] in
    let document = object_ [ ("hover", hover) ] in
    let capabilities = object_ [ ("textDocument", document) ] in
    call session "initialize" (object_ [ ("capabilities", capabilities) ])
  in
  it "should honor the first supported hover format in each session" (fun () ->
      let start formats =
        let session = Lsp.create () in
        ignore
          (result
             (initialize_hover session
                (Json.array (List.map Json.string formats))));
        ignore (open_document session navigation_source);
        session
      in
      let plain = start [ "plaintext" ] in
      let markdown = start [ "markdown"; "plaintext" ] in
      let hover session line character =
        result (call session "textDocument/hover" (position line character))
      in
      let reply = hover plain 5 6 in
      assert_eq ~show:Json.render
        ~expected:(range (5, 5) (5, 8))
        (field reply "range");
      assert_eq ~show:Json.render
        ~expected:
          (object_
             [
               ("kind", Json.string "plaintext");
               ( "value",
                 Json.string
                   "two : Nat\n\
                    Function two\n\n\
                    Two, by construction. Apply `suc` twice." );
             ])
        (field reply "contents");
      assert_eq ~show:Json.render ~expected:reply
        (hover (start [ "future"; "plaintext"; "markdown" ]) 5 6);
      assert_eq ~show:Json.render
        ~expected:
          (Json.string
             "suc : Nat → Nat\n\
              Constructor Agda.Builtin.Nat.suc\n\
              Module Agda.Builtin.Nat (embedded)\n\
              BUILTIN SUC")
        (field (field (hover plain 3 7) "contents") "value");
      assert_eq ~expected:Json.null (hover plain 1 0);
      let rich = hover_text markdown 5 6 in
      require (Option.is_some rich) "missing Markdown hover";
      assert_eq ~expected:rich (hover_text (start []) 5 6);
      assert_eq ~expected:rich (hover_text (start [ "future" ]) 5 6));
  it "should reject malformed hover formats and allow initialization to retry"
    (fun () ->
      let session = Lsp.create () in
      List.iter
        (fun formats ->
          equal_int ~expected:(-32602)
            (error_code (initialize_hover session formats)))
        [
          Json.string "plaintext";
          Json.array [ Json.string "plaintext"; Json.null ];
        ];
      initialize session;
      ignore (open_document session navigation_source);
      require (Option.is_some (hover_text session 5 6)) "missing default hover");
  let highlight session line character =
    call session "textDocument/documentHighlight" (position line character)
  in
  let ranges positions =
    Json.array
      (List.map
         (fun (first, last) -> object_ [ ("range", range first last) ])
         positions)
  in
  it "should highlight resolved local and imported names in UTF-16 order"
    (fun () ->
      let session = Lsp.create () in
      initialize session;
      ignore (open_document session navigation_source);
      assert_eq ~show:Json.render
        ~expected:
          (ranges [ ((2, 0), (2, 3)); ((3, 0), (3, 3)); ((5, 5), (5, 8)) ])
        (result (highlight session 5 8));
      assert_eq ~show:Json.render
        ~expected:(ranges [ ((4, 0), (4, 2)); ((5, 0), (5, 2)) ])
        (result (highlight session 5 0));
      assert_eq ~show:Json.render
        ~expected:(ranges [ ((3, 6), (3, 9)); ((3, 11), (3, 14)) ])
        (result (highlight session 3 7));
      assert_eq ~show:Json.render
        ~expected:(ranges [ ((2, 6), (2, 9)); ((4, 5), (4, 8)) ])
        (result (highlight session 2 7));
      assert_eq ~expected:Json.null (result (highlight session 1 8));
      assert_eq ~expected:Json.null (result (highlight session 5 12));
      equal_int ~expected:(-32602) (error_code (highlight session 5 1));
      equal_int ~expected:(-32602) (error_code (highlight session 99 0));
      equal_int ~expected:(-32602) (error_code (highlight session 5 (-1))));
  it "should keep shadowed bindings distinct and use the current revision"
    (fun () ->
      let session = Lsp.create () in
      initialize session;
      let source =
        "open import Agda.Builtin.Nat\n\
         x : Nat\n\
         x = zero\n\
         f : Nat → Nat\n\
         f x = x\n\
         g : Nat\n\
         g = x\n"
      in
      ignore (open_document session source);
      let binder = ranges [ ((4, 2), (4, 3)); ((4, 6), (4, 7)) ] in
      assert_eq ~show:Json.render ~expected:binder
        (result (highlight session 4 6));
      assert_eq ~show:Json.render ~expected:binder
        (result (highlight session 4 2));
      ignore (replace session 2 ("\n" ^ source));
      assert_eq ~show:Json.render
        ~expected:
          (ranges [ ((2, 0), (2, 1)); ((3, 0), (3, 1)); ((7, 4), (7, 5)) ])
        (result (highlight session 7 4)));
  it "should go to declarations in the document and in builtin documents"
    (fun () ->
      let session = Lsp.create () in
      initialize session;
      ignore (open_document session navigation_source);
      let definition line character =
        result
          (call session "textDocument/definition" (position line character))
      in
      let local = definition 5 6 in
      equal_string
        ~expected:(Json.render (Json.string uri))
        (Json.render (field local "uri"));
      assert_eq ~show:Json.render
        ~expected:(range (2, 0) (2, 3))
        (field local "range");
      let builtin = definition 2 7 in
      equal_string ~expected:"\"agx-builtin:/Agda.Builtin.Nat.agda\""
        (Json.render (field builtin "uri"));
      let text =
        field
          (result
             (call session "agx/virtualDocument"
                (object_ [ ("uri", field builtin "uri") ])))
          "text"
      in
      let text =
        match text with Json.String text -> text | _ -> fail "text"
      in
      let line_of n = List.nth (String.split_on_char '\n' text) n in
      let start = field (field builtin "range") "start" in
      let line = int_field start "line"
      and character = int_field start "character" in
      equal_string ~expected:"Nat" (String.sub (line_of line) character 3);
      require
        (Test.contains (line_of line) "data Nat")
        "the datatype declaration";
      let module_ = definition 0 20 in
      equal_string ~expected:"\"agx-builtin:/Agda.Builtin.Nat.agda\""
        (Json.render (field module_ "uri"));
      assert_eq ~show:Json.render ~expected:Json.null (definition 1 3);
      equal_int ~expected:(-32602)
        (error_code
           (call session "agx/virtualDocument"
              (object_ [ ("uri", Json.string "agx-builtin:/Missing.agda") ]))));
  it "should navigate names resolved before a failing declaration" (fun () ->
      let session = Lsp.create () in
      initialize session;
      ignore
        (open_document session
           "open import Agda.Builtin.Nat\n\
            one : Nat\n\
            one = suc zero\n\
            bad : Nat\n\
            bad = Set\n");
      (match hover_text session 2 7 with
      | Some (text, _) -> require (Test.contains text "suc : Nat → Nat") "suc"
      | None -> fail "expected a hover before the failure");
      ignore (replace session 2 "open import Agda.Builtin.Nat\none : Nat\n");
      match hover_text session 1 7 with
      | Some (text, _) -> require (Test.contains text "Nat : Set") "Nat"
      | None -> fail "expected a hover after the change");
  it "should hover an infix clause head of a check that fails in its body"
    (fun () ->
      let session = Lsp.create () in
      initialize session;
      ignore
        (open_document session
           "module Example where\n\n\
            open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)\n\n\
            data Vec (A : Set) : Nat → Set where\n\
           \  []  : Vec A zero\n\
           \  _∷_ : ∀ {n} → A → Vec A n → Vec A (suc n)\n\n\
            infixr 5 _∷_ _++_\n\n\
            -- Appending adds the lengths.\n\
            _++_ : ∀ {A m n} → Vec A m → Vec A n → Vec A (n + m)\n\
            []       ++ ys = ys\n\
            (x ∷ xs) ++ ys = x ∷ (xs ++ ys)\n");
      match hover_text session 12 10 with
      | Some (text, _) ->
          require
            (Test.contains text "_++_ : {A : Set} {m n : Nat} → Vec A m"
            || fail text)
            "the clause head's type"
      | None -> fail "expected a hover for the clause head");
  it "should publish every error and navigate past the first" (fun () ->
      let session = Lsp.create () in
      initialize session;
      let opened =
        open_document session
          "open import Agda.Builtin.Nat\n\
           open import Agda.Builtin.Bool\n\
           first : Nat\n\
           first = true\n\
           second : Nat\n\
           second = first\n\
           third : Bool\n\
           third = suc zero\n\
           fourth : Nat\n\
           fourth = suc zero\n"
      in
      let diagnostics =
        match opened.messages with
        | [ publication ] -> (
            match field (field publication "params") "diagnostics" with
            | Json.Array values ->
                List.filter_map
                  (fun value ->
                    if int_field value "severity" = 1 then
                      Some
                        ( int_field (field (field value "range") "start") "line",
                          match field value "message" with
                          | Json.String text -> text
                          | _ -> "" )
                    else None)
                  values
            | _ -> fail "expected diagnostics")
        | _ -> fail "expected one publication"
      in
      assert_eq
        ~expected:[ (3, "Bool !=< Nat"); (7, "Nat !=< Bool") ]
        diagnostics;
      match hover_text session 9 9 with
      | Some (text, _) ->
          require
            (Test.contains text "suc : Nat → Nat")
            "a hover past the errors"
      | None -> fail "expected a hover past the errors")
