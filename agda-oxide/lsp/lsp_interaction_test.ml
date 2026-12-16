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
