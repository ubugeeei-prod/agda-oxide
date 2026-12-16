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
        (Json.member ag2o "abbreviations"));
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
      equal_int ~expected:Input.count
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
          equal_string ~expected:"{\"text\":\"A\"}" (text found "type");
          equal_string
            ~expected:
              "[{\"name\":\"A\",\"type\":{\"text\":\"Set\"},\"kind\":\"local\"},{\"name\":\"x\",\"type\":{\"text\":\"A\"},\"kind\":\"local\"}]"
            (text found "context")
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

let error_code = Fixture.error_code

let open_text session ?(version = 1) text =
  ignore (open_document session ~version text)

let command ?(id = 9) ?expression ?(version = 1) session name goal =
  call ~id session "workspace/executeCommand"
    (object_
       [
         ("command", Json.string name);
         ( "arguments",
           Json.array
             [
               object_
                 ([
                    ("uri", Json.string uri);
                    ("version", Json.int version);
                    ("goal", Json.string goal);
                  ]
                 @
                 match expression with
                 | Some text -> [ ("expression", Json.string text) ]
                 | None -> []);
             ] );
       ])

let shown step =
  match Json.member (only step) "error" with
  | Some error -> Test.fail (Json.render error)
  | None -> Json.render (field (result step) "result")

(* The [newText] of the edit a command proposes without applying it. *)
let proposed step =
  let edit = field (result step) "edit" in
  match field edit "documentChanges" with
  | Json.Array [ change ] -> (
      match field change "edits" with
      | Json.Array [ edit ] -> Json.render (field edit "newText")
      | _ -> Test.fail "expected one edit")
  | _ -> Test.fail "expected one document change"

let nat = "open import Agda.Builtin.Nat\n"

let () =
  describe "lsp commands" @@ fun it ->
  it "should show a goal and its context as Agda does" (fun () ->
      let session = Lsp.create () in
      ignore (initialize session);
      open_text session goal;
      equal_string
        ~expected:
          ("{\"text\":\"Goal: A\\n"
          ^ String.concat "" (List.init 60 (fun _ -> "—"))
          ^ "\\nx : A\\nA : Set\"}")
        (shown (command session "ag2o.goalTypeAndContext" "0")));
  it "should infer and normalise an expression at a goal" (fun () ->
      let session = Lsp.create () in
      ignore (initialize session);
      open_text session (nat ^ "f : Nat → Nat\nf n = ?\n");
      equal_string ~expected:"{\"text\":\"Nat\"}"
        (shown (command session "ag2o.inferType" "0" ~expression:"n + 1"));
      equal_string ~expected:"{\"text\":\"5\"}"
        (shown (command session "ag2o.normalize" "0" ~expression:"2 + 3")));
  it "should give a checked expression and refuse an ill-typed one" (fun () ->
      let session = Lsp.create () in
      ignore (initialize session);
      open_text session (nat ^ "f : Nat → Nat\nf n = {! suc n !}\n");
      equal_string ~expected:"\"suc n\""
        (proposed (command session "ag2o.give" "0"));
      equal_int ~expected:(-32803)
        (error_code (command session "ag2o.give" "0" ~expression:"Nat"));
      equal_int ~expected:(-32602)
        (error_code (command session "ag2o.give" "0" ~version:2));
      equal_int ~expected:(-32602)
        (error_code (command session "ag2o.give" "7")));
  it "should refine by introduction or by applying to new goals" (fun () ->
      let session = Lsp.create () in
      ignore (initialize session);
      open_text session
        (nat ^ "f : Nat → Nat\nf = ?\ng : Nat\ng = ?\nh : Nat → Nat\nh n = ?\n");
      equal_string ~expected:"\"λ x → ?\""
        (proposed (command session "ag2o.refine" "0"));
      equal_int ~expected:(-32803)
        (error_code (command session "ag2o.refine" "1"));
      equal_string ~expected:"\"suc ?\""
        (proposed (command session "ag2o.refine" "1" ~expression:"suc"));
      equal_string ~expected:"\"_+_ n ?\""
        (proposed (command session "ag2o.refine" "2" ~expression:"_+_ n")));
  it "should apply an edit through the client and report the outcome" (fun () ->
      let session = Lsp.create () in
      ignore
        (call session "initialize"
           (object_
              [
                ( "capabilities",
                  object_
                    [ ("workspace", object_ [ ("applyEdit", Json.bool true) ]) ]
                );
              ]));
      open_text session goal;
      let request =
        only (command ~id:11 session "ag2o.give" "0" ~expression:"x")
      in
      equal_string ~expected:"\"workspace/applyEdit\"" (text request "method");
      let answer =
        Lsp.handle session
          (object_
             [
               ("jsonrpc", Json.string "2.0");
               ("id", field request "id");
               ("result", object_ [ ("applied", Json.bool true) ]);
             ])
      in
      equal_string ~expected:"11" (text (only answer) "id");
      equal_string ~expected:"{\"applied\":true}" (text (only answer) "result"))

let list = "open import Agda.Builtin.List\n"

let () =
  describe "lsp case split" @@ fun it ->
  it "should split a variable into its constructors as Agda does" (fun () ->
      let session = Lsp.create () in
      ignore (initialize session);
      open_text session
        (nat ^ list
       ^ "f : Nat → Nat\nf n = ?\ng : List Nat → Nat\ng xs = {! xs !}\n");
      equal_string ~expected:"\"f zero = ?\\nf (suc n) = ?\""
        (proposed (command session "ag2o.caseSplit" "0" ~expression:"n"));
      equal_string ~expected:"\"g [] = ?\\ng (x ∷ xs) = ?\""
        (proposed (command session "ag2o.caseSplit" "1")));
  it "should bind the arguments when nothing is split" (fun () ->
      let session = Lsp.create () in
      ignore (initialize session);
      open_text session (nat ^ "h : Nat → Nat → Nat\nh = ?\n");
      equal_string ~expected:"\"h x x₁ = ?\""
        (proposed (command session "ag2o.caseSplit" "0"));
      equal_string ~expected:"\"λ x x₁ → ?\""
        (proposed (command session "ag2o.refine" "0")));
  it "should omit impossible cases and write an absurd pattern" (fun () ->
      let session = Lsp.create () in
      ignore (initialize session);
      open_text session
        (nat
       ^ "data Fin : Nat → Set where\n\
         \  fz : {n : Nat} → Fin (suc n)\n\
         \  fs : {n : Nat} → Fin n → Fin (suc n)\n\
          k : Fin zero → Nat\n\
          k i = ?\n\
          m : Fin (suc zero) → Nat\n\
          m i = ?\n");
      equal_string ~expected:"\"k ()\""
        (proposed (command session "ag2o.caseSplit" "0" ~expression:"i"));
      (* Agda also omits [fs x], whose field has the empty type [Fin zero]. *)
      equal_string ~expected:"\"m fz = ?\\nm (fs x) = ?\""
        (proposed (command session "ag2o.caseSplit" "1" ~expression:"i")));
  it "should refuse what it cannot split" (fun () ->
      let session = Lsp.create () in
      ignore (initialize session);
      open_text session (nat ^ "f : Nat → Nat\nf n = suc ?\n");
      equal_int ~expected:(-32803)
        (error_code (command session "ag2o.caseSplit" "0" ~expression:"n"));
      equal_int ~expected:(-32803)
        (error_code (command session "ag2o.caseSplit" "0" ~expression:"y")))

let () =
  describe "lsp goal history and search" @@ fun it ->
  it "should show the previous type of a changed goal" (fun () ->
      let session = Lsp.create () in
      ignore (initialize session);
      open_text session (nat ^ "f : Nat → Nat\nf n = ?\n");
      ignore (call session "ag2o/goals" document_params);
      ignore (Fixture.replace session 2 (nat ^ "f : Nat → Set\nf n = ?\n"));
      match
        field (result (call session "ag2o/goals" document_params)) "goals"
      with
      | Json.Array [ found ] ->
          equal_string ~expected:"{\"text\":\"Set\"}" (text found "type");
          equal_string ~expected:"{\"text\":\"Nat\"}" (text found "previous")
      | _ -> Test.fail "expected one goal");
  it "should fill a goal by proof search while others stay open" (fun () ->
      let session = Lsp.create () in
      ignore (initialize session);
      open_text session
        (nat ^ "id : (A : Set) → A → A\nid A x = ?\nn : Nat\nn = ?\n");
      equal_string ~expected:"\"x\""
        (proposed (command session "ag2o.auto" "0"));
      equal_int ~expected:(-32803)
        (error_code (command session "ag2o.auto" "1")))
