module Fixture = Lsp_fixture_test

let describe, equal_string = Test.(describe, equal_string)
let object_, result, call = Fixture.(object_, result, call)
let initialize, open_document = Fixture.(initialize, open_document)
let params extra = object_ (("textDocument", Fixture.identifier) :: extra)

let () =
  describe "hints" @@ fun it ->
  (* [A] has no use in the clause, so its binder has no recorded type. *)
  it "should show the types of clause variables but not written ones" (fun () ->
      let session = Lsp.create () in
      ignore (initialize session);
      ignore (open_document session Fixture.valid);
      equal_string
        ~expected:
          "[{\"position\":{\"line\":1,\"character\":6},\"label\":\": \
           A\",\"kind\":1,\"paddingLeft\":true}]"
        (Json.render
           (result
              (call session "textDocument/inlayHint"
                 (params [ ("range", Fixture.range (0, 0) (2, 0)) ])))));
  it "should show each declaration's status" (fun () ->
      let session = Lsp.create () in
      ignore (initialize session);
      ignore
        (open_document session
           "id : (A : Set) → A → A\nid A x = ?\nU : Set₁\nU = Set\n");
      equal_string
        ~expected:
          "[{\"range\":{\"start\":{\"line\":0,\"character\":0},\"end\":{\"line\":0,\"character\":0}},\"command\":{\"title\":\"◯ \
           1 \
           goal\",\"command\":\"\"}},{\"range\":{\"start\":{\"line\":2,\"character\":0},\"end\":{\"line\":2,\"character\":0}},\"command\":{\"title\":\"✓ \
           checks\",\"command\":\"\"}}]"
        (Json.render
           (result (call session "textDocument/codeLens" (params [])))))
