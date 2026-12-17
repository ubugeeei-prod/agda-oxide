module Fixture = Lsp_fixture_test

let describe, assert_eq, equal_int, equal_string =
  Test.(describe, assert_eq, equal_int, equal_string)

let object_, field, result, call = Fixture.(object_, field, result, call)
let initialize = Fixture.initialize

let () =
  describe "lsp interaction" @@ fun it ->
  it "should advertise the ag2o extension" (fun () ->
      let session = Lsp.create () in
      let capabilities = field (result (initialize session)) "capabilities" in
      let ag2o = field (field capabilities "experimental") "ag2o" in
      assert_eq ~expected:(Some (Json.int 1)) (Json.member ag2o "version");
      assert_eq
        ~expected:(Some (Json.bool true))
        (Json.member ag2o "abbreviations");
      assert_eq ~expected:(Some (Json.bool true)) (Json.member ag2o "spans"));
  it "should serve Agda's input table" (fun () ->
      let session = Lsp.create () in
      ignore (initialize session);
      let table = result (call session "ag2o/abbreviations" (object_ [])) in
      equal_string ~expected:"\"\\\\\"" (Json.render (field table "leader"));
      let abbreviations = field table "abbreviations" in
      assert_eq
        ~expected:(Some (Json.string "→"))
        (Json.member abbreviations "to");
      assert_eq
        ~expected:(Some (Json.string "ℕ"))
        (Json.member abbreviations "bN");
      let candidates = field table "candidates" in
      assert_eq
        ~expected:(Some (Json.array [ Json.string "→"; Json.string "⇒" ]))
        (Option.map
           (function
             | Json.Array (first :: second :: _) -> Json.array [ first; second ]
             | other -> other)
           (Json.member candidates "r"));
      equal_int ~expected:(Input.count ())
        (match abbreviations with
        | Json.Object fields -> List.length fields
        | _ -> -1))

let messages, only, open_document = Fixture.(messages, only, open_document)
let goal, document_params, uri = Fixture.(goal, document_params, uri)

let initialize_client session =
  call session "initialize"
    (object_
       [
         ( "capabilities",
           object_ [ ("experimental", object_ [ ("ag2o", object_ []) ]) ] );
       ])

let position line character =
  object_ [ ("line", Json.int line); ("character", Json.int character) ]

let text value name = Json.render (field value name)

let () =
  describe "lsp goals" @@ fun it ->
  it "should list goals with their types and contexts" (fun () ->
      let session = Lsp.create () in
      ignore (initialize session);
      ignore (open_document session ~version:3 goal);
      let reply = result (call session "ag2o/goals" document_params) in
      equal_string ~expected:"3" (text reply "version");
      match field reply "goals" with
      | Json.Array [ found ] ->
          equal_string ~expected:"\"0\"" (text found "id");
          equal_string
            ~expected:
              "{\"start\":{\"line\":1,\"character\":9},\"end\":{\"line\":1,\"character\":10}}"
            (text found "range");
          equal_string
            ~expected:
              "{\"text\":\"A\",\"spans\":[{\"start\":0,\"end\":1,\"kind\":\"bound\",\"term\":\"0:3:0:t/a0\"}],\"term\":\"0:3:0:t\"}"
            (text found "type");
          equal_string
            ~expected:
              "[{\"name\":\"A\",\"type\":{\"text\":\"Set\",\"spans\":[{\"start\":0,\"end\":3,\"kind\":\"keyword\"}],\"term\":\"0:3:0:c0\"},\"kind\":\"local\"},{\"name\":\"x\",\"type\":{\"text\":\"A\",\"spans\":[{\"start\":0,\"end\":1,\"kind\":\"bound\",\"term\":\"0:3:0:c1/a0\"}],\"term\":\"0:3:0:c1\"},\"kind\":\"local\"}]"
            (text found "context")
      | _ -> Test.fail "expected one goal");
  it "should link the names of goal types to their declarations" (fun () ->
      let session = Lsp.create () in
      ignore (initialize session);
      ignore
        (open_document session
           "open import Agda.Builtin.Nat\n\
            data D : Nat → Set where\n\
           \  c : (n : Nat) → D (suc n)\n\
            f : (n : Nat) → D (suc n)\n\
            f n = ?\n");
      match
        field (result (call session "ag2o/goals" document_params)) "goals"
      with
      | Json.Array [ found ] ->
          assert_eq
            ~expected:
              [
                ("0", "1", "\"datatype\"", Some ("\"" ^ uri ^ "\":1"));
                ( "3",
                  "6",
                  "\"constructor\"",
                  Some "\"agx-builtin:/Agda.Builtin.Nat.agda\":9" );
                ("7", "8", "\"bound\"", None);
              ]
            (Commands_test.spans (field found "type"))
      | _ -> Test.fail "expected one goal");
  it "should show the goal and diagnostics at a position" (fun () ->
      let session = Lsp.create () in
      ignore (initialize session);
      ignore (open_document session goal);
      let reply =
        result
          (call session "ag2o/infoview"
             (object_
                [
                  ("textDocument", Fixture.identifier);
                  ("position", position 1 9);
                ]))
      in
      equal_string ~expected:"\"0\"" (text (field reply "goal") "id");
      (match field reply "diagnostics" with
      | Json.Array [ error; lint ] ->
          equal_string ~expected:"\"unsolved goal\"" (text error "message");
          equal_string ~expected:"\"visible unsolved goal\""
            (text lint "message")
      | other ->
          Test.fail ("expected the goal's diagnostic: " ^ Json.render other));
      let elsewhere =
        result
          (call session "ag2o/infoview"
             (object_
                [
                  ("textDocument", Fixture.identifier);
                  ("position", position 0 17);
                ]))
      in
      assert_eq ~expected:None (Json.member elsewhere "goal");
      equal_string ~expected:"{\"text\":\"Set\"}"
        (text (field elsewhere "term") "type"));
  it "should notify an extension client after each check" (fun () ->
      let session = Lsp.create () in
      ignore (initialize_client session);
      match messages (open_document session ~version:2 goal) with
      | [ _; notification ] ->
          equal_string ~expected:"\"ag2o/didCheck\""
            (text notification "method");
          equal_string
            ~expected:("{\"uri\":\"" ^ uri ^ "\",\"version\":2,\"goalCount\":1}")
            (text notification "params")
      | _ -> Test.fail "expected diagnostics and didCheck");
  it "should not notify a client without the extension" (fun () ->
      let session = Lsp.create () in
      ignore (initialize session);
      ignore (only (open_document session goal)))

let () =
  describe "lsp explore" @@ fun it ->
  let explore session term action =
    call session "ag2o/explore"
      (object_ [ ("term", Json.string term); ("action", Json.string action) ])
  in
  let shown step = text (field (result step) "display") "text" in
  it "should expand, type and normalise sub-terms of a goal's context"
    (fun () ->
      let session = Lsp.create () in
      ignore (initialize session);
      ignore
        (open_document session
           "open import Agda.Builtin.Nat\n\
            postulate P : {A : Set} → A → Set\n\
            f : (n : Nat) → P n → Nat\n\
            f n p = ?\n");
      ignore (call session "ag2o/goals" document_params);
      (* [p : P n] is the second context entry. *)
      equal_string ~expected:"\"P {Nat} n\""
        (shown (explore session "0:1:0:c1" "implicit"));
      equal_string ~expected:"\"0:1:0:c1/i\""
        (text
           (field (result (explore session "0:1:0:c1" "implicit")) "display")
           "term");
      equal_string ~expected:"\"{A : Set} → A → Set\""
        (shown (explore session "0:1:0:c1/a0" "type"));
      equal_string ~expected:"\"Nat\""
        (shown (explore session "0:1:0:c1/a1" "type"));
      (* Exploring nests: the braced [Nat] is the second atom. *)
      equal_string ~expected:"\"Set\""
        (shown (explore session "0:1:0:c1/i/a1" "type"));
      equal_string ~expected:"\"Nat\""
        (shown (explore session "0:1:0:t" "normalise"));
      equal_int ~expected:(-32803)
        (Fixture.error_code (explore session "0:1:0:c1/a0" "unfold"));
      equal_int ~expected:(-32602)
        (Fixture.error_code (explore session "0:9:0:t" "type"));
      equal_int ~expected:(-32602)
        (Fixture.error_code (explore session "0:1:0:t" "fold")))

let () =
  Commands_test.run ();
  Case_split_test.run ();
  Interaction_session_test.run ()
