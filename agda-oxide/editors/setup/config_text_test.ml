module Text = Editor_setup.Config_text

let describe, equal_string, assert_eq = Test.(describe, equal_string, assert_eq)
let ok = function Ok value -> value | Error message -> Test.fail message
let error = function Ok _ -> Test.fail "expected an error" | Error _ -> ()

let block_start =
  "-- >>> ag2o editor setup: managed by `ag2o editor setup`; edits are replaced\n"

let block_end = "-- <<< ag2o editor setup <<<\n"

let () =
  describe "configuration text edits" @@ fun it ->
  it "should append a block after a blank line and keep the user's text"
    (fun () ->
      let text = "vim.o.number = true\n" in
      let edited = ok (Text.set_block ~comment:"--" ~body:"local a = 1" text) in
      equal_string
        ~expected:
          ("vim.o.number = true\n\n" ^ block_start ^ "local a = 1\n" ^ block_end)
        edited;
      equal_string
        ~expected:(block_start ^ "x\n" ^ block_end)
        (ok (Text.set_block ~comment:"--" ~body:"x\n" ""));
      assert_eq ~expected:(Some "local a = 1\n")
        (ok (Text.block ~comment:"--" edited)));
  it "should replace only the block's body and stay idempotent" (fun () ->
      let text =
        "a = 1\n" ^ block_start ^ "old\n" ^ block_end ^ "b = 2 -- after\n"
      in
      let edited = ok (Text.set_block ~comment:"--" ~body:"new" text) in
      equal_string
        ~expected:
          ("a = 1\n" ^ block_start ^ "new\n" ^ block_end ^ "b = 2 -- after\n")
        edited;
      equal_string ~expected:edited
        (ok (Text.set_block ~comment:"--" ~body:"new" edited)));
  it "should remove the block and the blank line it added" (fun () ->
      List.iter
        (fun original ->
          let edited = ok (Text.set_block ~comment:";;" ~body:"(x)" original) in
          equal_string ~expected:original
            (ok (Text.remove_block ~comment:";;" edited)))
        [ ""; "(setq a 1)\n"; "(setq a 1)\n\n(setq b 2)\n" ];
      equal_string ~expected:"no block\n"
        (ok (Text.remove_block ~comment:"#" "no block\n")));
  it "should recognize indented markers and CRLF lines" (fun () ->
      let text =
        "x\r\n\
        \  # >>> ag2o editor setup: old\r\n\
         body\r\n\
        \  # <<< ag2o editor setup <<<\r\n\
         y\r\n"
      in
      assert_eq ~expected:(Some "body\r\n") (ok (Text.block ~comment:"#" text));
      equal_string ~expected:"x\r\ny\r\n"
        (ok (Text.remove_block ~comment:"#" text)));
  it "should refuse unbalanced or repeated markers" (fun () ->
      error (Text.set_block ~comment:"--" ~body:"x" (block_start ^ "body\n"));
      error (Text.set_block ~comment:"--" ~body:"x" ("a\n" ^ block_end));
      error
        (Text.remove_block ~comment:"--"
           (block_start ^ block_end ^ block_start ^ block_end));
      error (Text.block ~comment:"--" (block_start ^ block_start ^ block_end)));
  it "should read a member through comments and trailing commas" (fun () ->
      let settings =
        "// user settings\n\
         {\n\
        \  /* theme */ \"editor.theme\": \"x\",\n\
        \  \"lsp\": { \"ag2o\": { \"binary\": [1, \"]\"] }, },\n\
         }\n"
      in
      assert_eq ~expected:(Some "\"x\"")
        (ok (Text.json_member settings ~path:[ "editor.theme" ]));
      assert_eq ~expected:(Some "[1, \"]\"]")
        (ok (Text.json_member settings ~path:[ "lsp"; "ag2o"; "binary" ]));
      assert_eq ~expected:None
        (ok (Text.json_member settings ~path:[ "lsp"; "x" ]));
      assert_eq ~expected:None (ok (Text.json_member "" ~path:[ "a" ])));
  it "should insert a member at the object's indentation" (fun () ->
      let settings = "{\n    \"a\": 1\n}\n" in
      equal_string ~expected:"{\n    \"a\": 1,\n    \"b\": true\n}\n"
        (ok (Text.set_json_member settings ~path:[ "b" ] ~value:"true"));
      equal_string ~expected:"{\n  \"a\": 1,\n  \"b\": 2,\n}"
        (ok (Text.set_json_member "{\n  \"a\": 1,\n}" ~path:[ "b" ] ~value:"2"));
      equal_string ~expected:"{\n  \"b\": 2\n}\n"
        (ok (Text.set_json_member "  \n" ~path:[ "b" ] ~value:"2"));
      equal_string ~expected:"{\n  \"b\": 2\n}"
        (ok (Text.set_json_member "{}" ~path:[ "b" ] ~value:"2")));
  it "should create the missing objects on a nested path" (fun () ->
      let settings = "{\n  \"lsp\": {\n    \"other\": {}\n  }\n}" in
      let edited =
        ok
          (Text.set_json_member settings
             ~path:[ "lsp"; "ag2o"; "binary" ]
             ~value:"{\"path\": \"/a\"}")
      in
      equal_string
        ~expected:
          "{\n\
          \  \"lsp\": {\n\
          \    \"other\": {},\n\
          \    \"ag2o\": {\n\
          \      \"binary\": {\"path\": \"/a\"}\n\
          \    }\n\
          \  }\n\
           }"
        edited;
      assert_eq ~expected:(Some "{\"path\": \"/a\"}")
        (ok (Text.json_member edited ~path:[ "lsp"; "ag2o"; "binary" ]));
      error
        (Text.set_json_member "{\"lsp\": 3}" ~path:[ "lsp"; "x" ] ~value:"1"));
  it "should replace an existing value and leave comments alone" (fun () ->
      let settings =
        "{\n  // keep\n  \"a\": \"old\", // trailing\n  \"b\": 1\n}"
      in
      equal_string
        ~expected:"{\n  // keep\n  \"a\": \"new\", // trailing\n  \"b\": 1\n}"
        (ok (Text.set_json_member settings ~path:[ "a" ] ~value:"\"new\"")));
  it "should remove a member and its separating comma" (fun () ->
      let remove text path = ok (Text.remove_json_member text ~path) in
      equal_string ~expected:"{\n  \"b\": 2\n}"
        (remove "{\n  \"a\": 1,\n  \"b\": 2\n}" [ "a" ]);
      equal_string ~expected:"{\n  \"a\": 1\n}"
        (remove "{\n  \"a\": 1,\n  \"b\": 2\n}" [ "b" ]);
      equal_string ~expected:"{\n  \"a\": 1,\n}"
        (remove "{\n  \"a\": 1,\n  \"b\": 2,\n}" [ "b" ]);
      equal_string ~expected:"{}" (remove "{\n  \"a\": 1\n}" [ "a" ]);
      equal_string ~expected:"{\"x\": {}}"
        (remove "{\"x\": {\"y\": 1}}" [ "x"; "y" ]);
      equal_string ~expected:"{\"a\": 1}" (remove "{\"a\": 1}" [ "z" ]));
  it "should round-trip an inserted member" (fun () ->
      List.iter
        (fun settings ->
          let edited =
            ok
              (Text.set_json_member settings ~path:[ "ag2o.server" ]
                 ~value:"\"/s\"")
          in
          equal_string ~expected:settings
            (ok (Text.remove_json_member edited ~path:[ "ag2o.server" ])))
        [
          "{\n  \"a\": 1\n}\n";
          "{\n  \"a\": 1,\n}\n";
          "{\n  // c\n  \"a\": [1, 2]\n}";
        ]);
  it "should report malformed settings instead of editing them" (fun () ->
      List.iter
        (fun settings ->
          error (Text.set_json_member settings ~path:[ "a" ] ~value:"1"))
        [
          "[]";
          "{";
          "{\"a\" 1}";
          "{\"a\": }";
          "{} {}";
          "{\"a\": \"x}";
          "/* open {}";
        ];
      let deep = String.make 100 '[' ^ String.make 100 ']' in
      error (Text.json_member ("{\"a\": " ^ deep ^ "}") ~path:[ "a" ]))
