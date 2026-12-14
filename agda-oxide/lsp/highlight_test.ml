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
  (* Decoded tokens: line, character, length, type, and modifier names. *)
  let request session capabilities =
    let legend = field (field capabilities "semanticTokensProvider") "legend" in
    let types = Array.of_list (strings (field legend "tokenTypes")) in
    let modifiers = Array.of_list (strings (field legend "tokenModifiers")) in
    let reply =
      field
        (only
           (call session "textDocument/semanticTokens/full"
              (object_
                 [ ("textDocument", object_ [ ("uri", Json.string uri) ]) ])))
        "result"
    in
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
      let legend =
        field (field capabilities "semanticTokensProvider") "legend"
      in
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
      let decoded =
        tokens
          "{-# OPTIONS --html-syntax #-}\n\
           x = html⟦<div class=\"c\" hidden>a {f {A} y}<br/></div>⟧\n"
      in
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
