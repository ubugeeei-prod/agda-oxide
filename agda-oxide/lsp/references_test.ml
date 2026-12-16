module Fixture = Lsp_fixture_test

let describe, equal_int, equal_string = Test.(describe, equal_int, equal_string)
let object_, field, result, call = Fixture.(object_, field, result, call)
let initialize, open_document, uri = Fixture.(initialize, open_document, uri)

let source =
  "id : (A : Set) → A → A\n\
   id A x = x\n\
   twice : (A : Set) → A → A\n\
   twice A x = id A (id A x)\n"

let at line character =
  object_
    [
      ("textDocument", Fixture.identifier);
      ( "position",
        object_ [ ("line", Json.int line); ("character", Json.int character) ]
      );
    ]

let with_fields value fields =
  match value with
  | Json.Object existing -> object_ (existing @ fields)
  | _ -> value

let ranges value =
  match value with
  | Json.Array locations ->
      List.map
        (fun location ->
          let start = field (field location "range") "start" in
          (Fixture.int_field start "line", Fixture.int_field start "character"))
        locations
  | _ -> Test.fail ("expected locations: " ^ Json.render value)

let edits value =
  match field value "documentChanges" with
  | Json.Array [ change ] -> (
      match field change "edits" with
      | Json.Array edits -> List.length edits
      | _ -> -1)
  | _ -> -1

let () =
  describe "references" @@ fun it ->
  let session = Lsp.create () in
  ignore (initialize session);
  ignore (open_document session source);
  it "should find a declaration and its uses" (fun () ->
      let found =
        ranges (result (call session "textDocument/references" (at 0 0)))
      in
      Test.require (List.mem (0, 0) found) "the declaration is a reference";
      Test.require (List.mem (3, 12) found) "the first use is found";
      Test.require (List.mem (3, 18) found) "the nested use is found";
      let uses =
        ranges
          (result
             (call session "textDocument/references"
                (with_fields (at 0 0)
                   [
                     ( "context",
                       object_ [ ("includeDeclaration", Json.bool false) ] );
                   ])))
      in
      Test.require (not (List.mem (0, 0) uses)) "the declaration is excluded");
  it "should rename a variable within its clause" (fun () ->
      equal_string
        ~expected:
          "{\"start\":{\"line\":1,\"character\":9},\"end\":{\"line\":1,\"character\":10}}"
        (Json.render
           (result (call session "textDocument/prepareRename" (at 1 9))));
      equal_int ~expected:2
        (edits
           (result
              (call session "textDocument/rename"
                 (with_fields (at 1 9) [ ("newName", Json.string "y") ])))));
  it "should refuse a name Agda cannot parse" (fun () ->
      equal_int ~expected:(-32602)
        (Fixture.error_code
           (call session "textDocument/rename"
              (with_fields (at 1 9) [ ("newName", Json.string "a b") ]))));
  it "should list the open documents' symbols matching a query" (fun () ->
      match
        result
          (call session "workspace/symbol"
             (object_ [ ("query", Json.string "TWI") ]))
      with
      | Json.Array [ symbol ] ->
          equal_string ~expected:"\"twice\"" (Json.render (field symbol "name"));
          equal_string
            ~expected:("\"" ^ uri ^ "\"")
            (Json.render (field (field symbol "location") "uri"))
      | other -> Test.fail (Json.render other))
