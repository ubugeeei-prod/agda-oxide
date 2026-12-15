let describe, require, fail = Test.(describe, require, fail)
let assert_eq = Test.assert_eq

let () =
  describe "highlight" @@ fun it ->
  let object_ = Json.object_ in
  let field value name = Option.get (Json.member value name) in
  let only (step : Lsp.step) =
    match step.messages with
    | [ value ] -> value
    | _ -> fail "expected one protocol message"
  in
  let call session method_ params =
    Lsp.handle session
      (object_
         [
           ("jsonrpc", Json.string "2.0");
           ("id", Json.int 7);
           ("method", Json.string method_);
           ("params", params);
         ])
  in
  let uri = "file:///identity.agda" in
  let session text =
    let session = Lsp.create () in
    let capabilities =
      field
        (field
           (only
              (call session "initialize"
                 (object_ [ ("capabilities", object_ []) ])))
           "result")
        "capabilities"
    in
    ignore
      (Lsp.handle session
         (Json_rpc.notification ~method_:"textDocument/didOpen"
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
               ])));
    (session, capabilities)
  in
  let strings = function
    | Json.Array values ->
        List.map
          (function Json.String text -> text | _ -> fail "expected a string")
          values
    | _ -> fail "expected an array"
  in
  let range first last =
    let position (line, character) =
      object_ [ ("line", Json.int line); ("character", Json.int character) ]
    in
    object_ [ ("start", position first); ("end", position last) ]
  in
  let response ?range session =
    let document = ("textDocument", object_ [ ("uri", Json.string uri) ]) in
    let method_, fields =
      match range with
      | None -> ("textDocument/semanticTokens/full", [ document ])
      | Some value ->
          ("textDocument/semanticTokens/range", [ document; ("range", value) ])
    in
    only (call session method_ (object_ fields))
  in
  (* Decoded tokens: line, character, length, type, and modifier names. *)
  let request ?range session capabilities =
    let legend = field (field capabilities "semanticTokensProvider") "legend" in
    let types = Array.of_list (strings (field legend "tokenTypes")) in
    let modifiers = Array.of_list (strings (field legend "tokenModifiers")) in
    let reply = field (response ?range session) "result" in
    let data =
      match field reply "data" with
      | Json.Array values ->
          List.map (fun value -> Option.get (Json.integer value)) values
      | _ -> fail "expected token data"
    in
    let rec decode line character = function
      | delta_line :: delta :: length :: kind :: flags :: rest ->
          let line = line + delta_line in
          let character = if delta_line = 0 then character + delta else delta in
          let names =
            List.filteri
              (fun bit _ -> flags land (1 lsl bit) <> 0)
              (Array.to_list modifiers)
          in
          (line, character, length, types.(kind), names)
          :: decode line character rest
      | [] -> []
      | _ -> fail "token data is not a multiple of five"
    in
    decode 0 0 data
  in
  let tokens text =
    let session, capabilities = session text in
    request session capabilities
  in
  let replace session version text =
    ignore
      (Lsp.handle session
         (Json_rpc.notification ~method_:"textDocument/didChange"
            (object_
               [
                 ( "textDocument",
                   object_
                     [ ("uri", Json.string uri); ("version", Json.int version) ]
                 );
                 ( "contentChanges",
                   Json.array [ object_ [ ("text", Json.string text) ] ] );
               ])))
  in
  let role_at decoded line character =
    match
      List.find_opt
        (fun (token_line, start, length, _, _) ->
          token_line = line && start <= character && character < start + length)
        decoded
    with
    | Some (_, _, _, role, modifiers) -> Some (role, modifiers)
    | None -> None
  in
  let source =
    "open import Agda.Builtin.Nat\n\
     open import Agda.Builtin.Equality\n\
     {- two\n\
    \   lines -}\n\
     postulate Thing : Set\n\
     data Box (A : Set) : Set where\n\
    \  box : A → Box A\n\
     record Pair : Set where\n\
    \  field fst : Nat\n\
     \u{1D538} : Nat\n\
     \u{1D538} = suc 1\n\
     same : \u{1D538} ≡ \u{1D538}\n\
     same = refl\n\
     open Pair\n\
     first : Pair → Nat\n\
     first p = fst p\n\
     {-# BUILTIN NATURAL Nat #-}\n"
  in
  it "should advertise a legend with Agda's kinds" (fun () ->
      let _, capabilities = session "" in
      let provider = field capabilities "semanticTokensProvider" in
      assert_eq ~expected:(Json.bool true) (field provider "full");
      assert_eq ~expected:(Json.bool true) (field provider "range");
      let legend = field provider "legend" in
      let types = strings (field legend "tokenTypes") in
      List.iter
        (fun name ->
          require (List.mem name types) ("missing token type " ^ name))
        [
          "keyword";
          "namespace";
          "type";
          "struct";
          "enumMember";
          "function";
          "property";
          "variable";
          "postulate";
          "primitive";
          "sort";
          "number";
          "string";
          "comment";
          "pragma";
          "hole";
          "operator";
        ]);
  it "should return the complete overlapping UTF-16 segments of the full reply"
    (fun () ->
      let session, capabilities =
        session (String.concat "\r\n" (String.split_on_char '\n' source))
      in
      let all = request session capabilities in
      let check (first, last) =
        let expected =
          List.filter
            (fun (line, character, length, _, _) ->
              first < last
              && first < (line, character + length)
              && (line, character) < last)
            all
        in
        assert_eq ~expected
          (request ~range:(range first last) session capabilities)
      in
      List.iter check
        [
          ((0, 0), (17, 0));
          ((0, 13), (0, 22));
          ((2, 1), (3, 0));
          ((2, 6), (3, 0));
          ((3, 1), (3, 3));
          ((9, 0), (9, 2));
          ((9, 2), (10, 6));
          ((10, 6), (10, 6));
          ((10, 5), (10, 999));
          ((17, 0), (17, 42));
        ]);
  it
    "should reject malformed ranges and preserve the next request after \
     cancellation" (fun () ->
      let session, capabilities = session "𝔸 : Set₁\n𝔸 = Set\n" in
      let selected () =
        request ~range:(range (0, 0) (0, 2)) session capabilities
      in
      let expected = [ (0, 0, 2, "function", [ "declaration" ]) ] in
      assert_eq ~expected (selected ());
      let cancel =
        Json_rpc.notification ~method_:"$/cancelRequest"
          (object_ [ ("id", Json.int 7) ])
      in
      assert_eq ~expected:[] (Lsp.handle session cancel).messages;
      List.iter
        (fun range ->
          let error = field (response ~range session) "error" in
          assert_eq ~expected:(Json.int (-32602)) (field error "code"))
        [
          Json.null;
          object_ [];
          range (0, 1) (0, 2);
          range (0, 0) (0, 1);
          range (0, 999) (0, 998);
          range (0, 0) (3, 0);
          range (0, -1) (0, 0);
        ];
      assert_eq ~expected (selected ()));
  it "should retain the full revision's classes across range-only edits"
    (fun () ->
      let source = "open import Agda.Builtin.Nat\n𝔸 : Nat\n𝔸 = suc zero\n" in
      let ranged, legend = session source
      and full, full_legend = session source in
      let visible () = request ~range:(range (2, 6) (2, 11)) ranged legend in
      let check () =
        let expected =
          request full full_legend
          |> List.filter (fun (line, start, _, _, _) -> line = 2 && start >= 5)
        in
        assert_eq ~expected (visible ())
      in
      check ();
      let change version text =
        replace full version text;
        replace ranged version text;
        check ()
      in
      change 2 "open import Agda.Builtin.Nat\n𝔸 : Nat\n𝔸 = (suc zero\n";
      change 3 source;
      assert_eq ~expected:(request full full_legend) (request ranged legend));
  it
    "should keep small ranges available when a full response exceeds the JSON \
     budget" (fun () ->
      let comment lines =
        "{-\n"
        ^ String.concat "" (List.init (lines - 2) (fun _ -> "x\n"))
        ^ "-}\n"
      in
      let session, capabilities = session (comment 19_998) in
      let accepted = Json.parse (Lsp.encode (response session)) in
      (match field (field accepted "result") "data" with
      | Json.Array values ->
          assert_eq ~expected:(19_998 * 5) (List.length values)
      | _ -> fail "expected token data");
      replace session 2 (comment 19_999);
      let exhausted reply =
        assert_eq ~expected:(Json.int (-32001))
          (field (field reply "error") "code")
      in
      exhausted (response session);
      exhausted (response ~range:(range (0, 0) (19_999, 0)) session);
      assert_eq
        ~expected:[ (19_997, 0, 1, "comment", []) ]
        (request ~range:(range (19_997, 0) (19_998, 0)) session capabilities));
  it "should keep lexical exhaustion distinct from an empty token range"
    (fun () ->
      let session, capabilities =
        session (String.concat "" (List.init 300 (fun _ -> "{- ")))
      in
      let exhausted reply =
        assert_eq ~expected:(Json.int (-32001))
          (field (field reply "error") "code")
      in
      assert_eq ~expected:[]
        (request ~range:(range (0, 0) (0, 0)) session capabilities);
      exhausted (response ~range:(range (0, 0) (0, 2)) session);
      exhausted (response session));
  it "should give each name the kind the checker resolved" (fun () ->
      let decoded = tokens source in
      let at = role_at decoded in
      assert_eq ~expected:(Some ("keyword", [])) (at 0 0);
      assert_eq ~expected:(Some ("namespace", [ "defaultLibrary" ])) (at 0 13);
      assert_eq ~expected:(Some ("postulate", [ "declaration" ])) (at 4 11);
      assert_eq ~expected:(Some ("sort", [ "defaultLibrary" ])) (at 4 19);
      assert_eq ~expected:(Some ("type", [ "declaration" ])) (at 5 6);
      assert_eq ~expected:(Some ("variable", [])) (at 6 8);
      assert_eq ~expected:(Some ("enumMember", [ "declaration" ])) (at 6 2);
      assert_eq ~expected:(Some ("operator", [])) (at 6 10);
      assert_eq ~expected:(Some ("struct", [ "declaration" ])) (at 7 8);
      assert_eq ~expected:(Some ("property", [ "declaration" ])) (at 8 9);
      assert_eq ~expected:(Some ("type", [ "defaultLibrary" ])) (at 8 15);
      assert_eq ~expected:(Some ("enumMember", [ "defaultLibrary" ])) (at 10 5);
      assert_eq ~expected:(Some ("number", [])) (at 10 9);
      assert_eq ~expected:(Some ("enumMember", [ "defaultLibrary" ])) (at 12 7);
      assert_eq ~expected:(Some ("property", [])) (at 15 10);
      assert_eq ~expected:(Some ("variable", [])) (at 15 14);
      assert_eq ~expected:(Some ("pragma", [])) (at 16 3));
  it "should count UTF-16 units and split comments at line breaks" (fun () ->
      let decoded = tokens source in
      let at = role_at decoded in
      (* The name is one surrogate pair: two UTF-16 units. *)
      assert_eq ~expected:(Some ("function", [ "declaration" ])) (at 9 0);
      assert_eq ~expected:(Some ("function", [ "declaration" ])) (at 9 1);
      assert_eq ~expected:(Some ("operator", [])) (at 9 3);
      assert_eq ~expected:(Some ("type", [ "defaultLibrary" ])) (at 9 5);
      assert_eq ~expected:(Some ("comment", [])) (at 2 0);
      assert_eq ~expected:(Some ("comment", [])) (at 3 3);
      List.iter
        (fun (line, start, _, role, _) ->
          if role = "comment" then
            require
              (line = 2 || line = 3)
              "comment tokens stay on their own lines";
          ignore start)
        decoded;
      let rec ordered = function
        | (line, start, length, _, _)
          :: ((next_line, next_start, _, _, _) :: _ as rest) ->
            require
              (line < next_line
              || (line = next_line && start + length <= next_start))
              "tokens are ordered and disjoint";
            ordered rest
        | _ -> ()
      in
      ordered decoded);
  it "should keep lexical roles when the source does not check" (fun () ->
      let decoded = tokens "x : Set\nx = 42 \"text\" -- note\n" in
      let at = role_at decoded in
      assert_eq ~expected:(Some ("number", [])) (at 1 4);
      assert_eq ~expected:(Some ("string", [])) (at 1 8);
      assert_eq ~expected:(Some ("comment", [])) (at 1 16);
      assert_eq ~expected:(Some ("operator", [])) (at 0 2));
  it "should color tags as types and attributes as properties in markup"
    (fun () ->
      let session, capabilities =
        session
          "{-# OPTIONS --html-syntax #-}\n\
           x = html⟦<div class=\"c\" hidden>a {f {A} y}<br/></div>⟧\n"
      in
      let decoded = request session capabilities in
      assert_eq
        ~expected:[ (1, 14, 5, "property", []) ]
        (request ~range:(range (1, 15) (1, 17)) session capabilities);
      let at = role_at decoded in
      assert_eq ~expected:(Some ("type", [])) (at 1 11);
      assert_eq ~expected:(Some ("property", [])) (at 1 16);
      assert_eq ~expected:(Some ("string", [])) (at 1 21);
      assert_eq ~expected:(Some ("property", [])) (at 1 26);
      assert_eq ~expected:(Some ("string", [])) (at 1 31);
      assert_eq ~expected:None (at 1 37);
      assert_eq ~expected:(Some ("type", [])) (at 1 43);
      assert_eq ~expected:(Some ("operator", [])) (at 1 45);
      assert_eq ~expected:(Some ("type", [])) (at 1 50));
  it "should resolve names after an error by checking past it" (fun () ->
      let decoded =
        tokens
          "open import Agda.Builtin.Nat\n\
           two : Nat\n\
           two = suc (suc zero)\n\
           bad : Nat\n\
           bad = Set\n\
           three : Nat\n\
           three = suc two\n"
      in
      let at = role_at decoded in
      assert_eq ~expected:(Some ("function", [ "declaration" ])) (at 5 0);
      assert_eq ~expected:(Some ("type", [ "defaultLibrary" ])) (at 5 8);
      assert_eq ~expected:(Some ("enumMember", [ "defaultLibrary" ])) (at 6 8);
      assert_eq ~expected:(Some ("function", [])) (at 6 12));
  it "should color names inside a failed declaration by their spelling"
    (fun () ->
      let decoded =
        tokens
          "open import Agda.Builtin.Nat\n\
           two : Nat\n\
           two = suc (suc zero)\n\
           bad : Nat\n\
           bad = missing two\n"
      in
      let at = role_at decoded in
      (* Checking stops at [missing]; [two] after it never resolves. *)
      assert_eq ~expected:(Some ("function", [])) (at 4 14);
      assert_eq ~expected:None (at 4 6));
  it "should carry the previous revision's classes past a new early error"
    (fun () ->
      let text =
        "open import Agda.Builtin.Nat\n\
         one : Nat\n\
         one = suc zero\n\
         later : Nat\n\
         later = one\n"
      in
      let session, capabilities = session text in
      let before = request session capabilities in
      assert_eq
        ~expected:(Some ("function", [ "declaration" ]))
        (role_at before 3 0);
      replace session 2 ("bad : Nat\nbad = Set\n" ^ text);
      let after = request session capabilities in
      (* The same declaration, two lines down, after the new error. *)
      assert_eq
        ~expected:(Some ("function", [ "declaration" ]))
        (role_at after 5 0);
      assert_eq ~expected:(Some ("function", [])) (role_at after 6 8))
