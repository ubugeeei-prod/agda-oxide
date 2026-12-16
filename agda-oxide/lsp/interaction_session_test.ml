module Fixture = Lsp_fixture_test

let describe, equal_string, equal_int = Test.(describe, equal_string, equal_int)

let field, result, call, initialize, document_params, error_code =
  Fixture.(field, result, call, initialize, document_params, error_code)

let nat, open_text, command, proposed, text =
  Commands_test.(nat, open_text, command, proposed, text)

let run () =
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
          equal_string ~expected:"\"Set\"" (text (field found "type") "text");
          equal_string ~expected:"\"Nat\""
            (text (field found "previous") "text")
      | _ -> Test.fail "expected one goal");
  it "should fill a goal by proof search while others stay open" (fun () ->
      let session = Lsp.create () in
      ignore (initialize session);
      open_text session
        (nat ^ "id : (A : Set) → A → A\nid A x = ?\nn : Nat\nn = ?\n");
      equal_string ~expected:"\"x\""
        (proposed (command session "ag2o.auto" "0"));
      equal_string ~expected:"\"zero\""
        (proposed (command session "ag2o.auto" "1")))
