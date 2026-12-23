let describe, require, equal_int = Test.(describe, require, equal_int)
let equal_string, raises, assert_eq = Test.(equal_string, raises, assert_eq)

let () =
  describe "wire" @@ fun it ->
  let object_ = Json.object_ in
  let field value name = Option.get (Json.member value name) in
  let int_field value name = Option.get (Json.integer (field value name)) in
  let rejected code run =
    raises
      ~expected:(Printf.sprintf "request error %d" code)
      ~matches:(function
        | Wire.Request_error (found, _) -> found = code | _ -> false)
      (fun () -> ignore (run ()))
  in
  it "should require typed fields" (fun () ->
      let value =
        object_ [ ("name", Json.string "x"); ("count", Json.int 3) ]
      in
      let fields = Wire.require_object value in
      equal_string ~expected:"x" (Wire.text (Wire.required fields "name"));
      equal_int ~expected:3 (Wire.integer (Wire.required fields "count"));
      rejected (-32602) (fun () -> Wire.required fields "missing");
      rejected (-32602) (fun () -> Wire.text (Wire.required fields "count"));
      rejected (-32602) (fun () -> Wire.integer (Wire.required fields "name"));
      rejected (-32602) (fun () -> Wire.require_object (Json.string "x"));
      match value with
      | Json.Object original ->
          require (fields == original) "the object fields were copied"
      | _ -> Test.fail "expected an object");
  it "should read integers as signed 32-bit" (fun () ->
      equal_int ~expected:2147483647 (Wire.integer (Json.int 2147483647));
      equal_int ~expected:(-2147483648) (Wire.integer (Json.int (-2147483648)));
      rejected (-32602) (fun () -> Wire.integer (Json.int 2147483648));
      rejected (-32602) (fun () -> Wire.integer (Json.int (-2147483649))));
  it "should require object parameters" (fun () ->
      let request params : Json_rpc.request =
        { id = None; method_ = "m"; params }
      in
      let value = object_ [ ("a", Json.int 1) ] in
      require
        (Wire.params (request (Some value)) == Wire.require_object value)
        "the parameters";
      rejected (-32602) (fun () -> Wire.params (request None));
      rejected (-32602) (fun () -> Wire.params (request (Some (Json.array [])))));
  it "should cut long text at a scalar boundary" (fun () ->
      equal_string ~expected:"short" (Wire.bounded_text "short");
      let exact = String.make 4096 'a' in
      require (Wire.bounded_text exact == exact) "text at the limit was copied";
      equal_int ~expected:4096
        (String.length (Wire.bounded_text (String.make 5000 'a')));
      (* "é" is two bytes. With one byte before it, the 4096th byte is the first
     half of a scalar, which must not be kept. *)
      let odd = "a" ^ String.concat "" (List.init 3000 (fun _ -> "é")) in
      let cut = Wire.bounded_text odd in
      equal_int ~expected:4095 (String.length cut);
      require (String.is_valid_utf_8 cut) "the cut text is not valid UTF-8";
      require
        (String.starts_with ~prefix:cut odd)
        "the cut text is not a prefix");
  it "should use UTF-16 positions in ranges" (fun () ->
      let workspace = Workspace.create () in
      let document =
        Workspace.open_document workspace ~uri:"file:///a.agda" ~version:1
          (Source.of_string "x\n𝔸𝔹 y\n")
      in
      (* "y" starts after two astral scalars and a space: 2 + 2 + 1 code units. *)
      let range = Wire.range document 11 1 in
      equal_int ~expected:1 (int_field (field range "start") "line");
      equal_int ~expected:5 (int_field (field range "start") "character");
      equal_int ~expected:6 (int_field (field range "end") "character");
      let diagnostic =
        Wire.diagnostic document ~severity:1 ~start:0 ~length:1 "m"
      in
      equal_int ~expected:1 (int_field diagnostic "severity");
      assert_eq ~show:Json.render ~expected:(Json.string "agx")
        (field diagnostic "source"));
  it "should publish a diagnostics version only when given" (fun () ->
      let params message = field message "params" in
      let with_version = params (Wire.publish ~uri:"u" ~version:(-4) []) in
      equal_int ~expected:(-4) (int_field with_version "version");
      let without = params (Wire.publish ~uri:"u" []) in
      assert_eq ~expected:None (Json.member without "version");
      assert_eq ~show:Json.render ~expected:(Json.array [])
        (field without "diagnostics"));
  it "should read absent nested objects as empty" (fun () ->
      let value =
        Wire.require_object
          (object_ [ ("a", object_ [ ("b", object_ [ ("c", Json.int 1) ]) ]) ])
      in
      let nested = Wire.object_path value [ "a"; "b" ] in
      equal_int ~expected:1
        (Option.get (Json.integer (Wire.required nested "c")));
      assert_eq ~expected:[] (Wire.object_path value [ "a"; "x"; "y" ]);
      rejected (-32602) (fun () ->
          Wire.object_path
            (Wire.require_object (object_ [ ("a", Json.int 1) ]))
            [ "a" ]));
  it "should find the open document a request names" (fun () ->
      let workspace = Workspace.create () in
      let uri = "file:///a.agda" in
      let params =
        Wire.require_object
          (object_ [ ("textDocument", object_ [ ("uri", Json.string uri) ]) ])
      in
      rejected (-32602) (fun () -> Wire.document workspace params);
      let opened =
        Workspace.open_document workspace ~uri ~version:1 (Source.of_string "")
      in
      let identifier, found = Wire.document workspace params in
      require (found == opened) "another document was found";
      assert_eq ~show:Json.render ~expected:(Json.string uri)
        (Wire.required identifier "uri");
      rejected (-32602) (fun () -> Wire.document workspace []));
  it "should tell a character's width from its first byte" (fun () ->
      List.iter
        (fun character ->
          equal_int ~expected:(String.length character)
            (Wire.character_width character.[0]))
        [ "\000"; "x"; "\x7f"; "λ"; "→"; "𝟘" ])
