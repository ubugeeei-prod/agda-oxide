let describe, assert_eq, equal_int, equal_string, require =
  Test.(describe, assert_eq, equal_int, equal_string, require)

let () =
  describe "input" @@ fun it ->
  it "should translate Agda's common abbreviations" (fun () ->
      List.iter
        (fun (key, expected) ->
          assert_eq ~expected:(Some expected) (Input.first key))
        [
          ("to", "→");
          ("bN", "ℕ");
          ("==", "≡");
          ("all", "∀");
          ("Gl", "λ");
          ("lambda", "λ");
          ("x", "×");
          ("o", "∘");
          ("::", "∷");
          ("_1", "₁");
          ("^1", "¹");
          ("bb", "𝕓");
          ("\\", "\\");
          ("{{", "⦃");
          ("u+", "⊎");
          ("neg", "¬");
          ("qed", "∎");
        ];
      equal_string ~expected:"\\" Input.leader);
  it "should list every candidate of a key in Agda's order" (fun () ->
      assert_eq
        ~expected:[ "≤"; "≦"; "≲"; "≶"; "≺"; "≼"; "≾" ]
        (List.filteri
           (fun index _ -> index >= 3 && index < 10)
           (Input.candidates "leq"));
      assert_eq ~expected:[] (Input.candidates "no such key");
      assert_eq ~expected:None (Input.first ""));
  it "should keep each key once with at least one candidate" (fun () ->
      let entries = Input.entries () in
      equal_int ~expected:(Input.count ()) (List.length entries);
      let keys = List.sort_uniq String.compare (List.map fst entries) in
      equal_int ~expected:(Input.count ()) (List.length keys);
      List.iter
        (fun (key, candidates) ->
          require (candidates <> []) ("no candidates for " ^ key);
          assert_eq ~expected:candidates (Input.candidates key))
        entries);
  it "should render the protocol's JSON table" (fun () ->
      let value = Input.json () in
      assert_eq ~expected:(Some (Json.string "\\")) (Json.member value "leader");
      let member name =
        match Json.member value name with
        | Some found -> found
        | None -> Test.fail ("missing " ^ name)
      in
      assert_eq
        ~expected:(Some (Json.string "→"))
        (Json.member (member "abbreviations") "to");
      assert_eq
        ~expected:(Some (Json.array [ Json.string "ℕ" ]))
        (Json.member (member "candidates") "bN");
      let rendered = Json.render ~max_bytes:(1024 * 1024) value in
      require (Json.parse rendered = value) "the table must round-trip")
