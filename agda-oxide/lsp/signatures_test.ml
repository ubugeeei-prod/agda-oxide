module Fixture = Lsp_fixture_test

let describe, equal_string = Test.(describe, equal_string)
let object_, result, call = Fixture.(object_, result, call)
let initialize, open_document = Fixture.(initialize, open_document)

let help session line character =
  Json.render
    (result
       (call session "textDocument/signatureHelp"
          (object_
             [
               ("textDocument", Fixture.identifier);
               ( "position",
                 object_
                   [
                     ("line", Json.int line); ("character", Json.int character);
                   ] );
             ])))

let () =
  describe "signatures" @@ fun it ->
  it "should show the applied function and the argument at the cursor"
    (fun () ->
      let session = Lsp.create () in
      ignore (initialize session);
      ignore
        (open_document session
           "id : (A : Set) → A → A\n\
            id A x = x\n\
            k : (A : Set) → A → A\n\
            k A x = id A x\n");
      let signature active =
        "{\"signatures\":[{\"label\":\"id : (A : Set) → A → \
         A\",\"parameters\":[{\"label\":[5,14]},{\"label\":[17,18]}]}],\"activeSignature\":0,\"activeParameter\":"
        ^ active ^ "}"
      in
      equal_string ~expected:(signature "0") (help session 3 11);
      equal_string ~expected:(signature "1") (help session 3 13);
      equal_string ~expected:"null" (help session 1 0))
