module Cursor = Infoview_bridge.Cursor

let describe, assert_eq, require = Test.(describe, assert_eq, require)

let () =
  describe "cursor" @@ fun it ->
  let at line character : Cursor.position = { line; character } in
  let observe tracker text = Cursor.observe tracker (Json.parse text) in
  let position tracker =
    Option.map
      (fun (cursor : Cursor.t) -> cursor.position)
      (Cursor.current tracker)
  in
  let request method_ params =
    Printf.sprintf {|{"jsonrpc":"2.0","id":1,"method":"%s","params":%s}|}
      method_ params
  in
  let document = {|"textDocument":{"uri":"file:///a.agda"}|} in

  it "should follow the positions of navigation requests" (fun () ->
      let tracker = Cursor.create () in
      require
        (observe tracker
           (request "textDocument/hover"
              (Printf.sprintf {|{%s,"position":{"line":3,"character":7}}|}
                 document)))
        "hover moves";
      assert_eq ~expected:(Some (at 3 7)) (position tracker);
      require
        (not
           (observe tracker
              (request "textDocument/documentHighlight"
                 (Printf.sprintf {|{%s,"position":{"line":3,"character":7}}|}
                    document))))
        "the same position is no change";
      require
        (observe tracker
           (request "textDocument/codeAction"
              (Printf.sprintf
                 {|{%s,"range":{"start":{"line":1,"character":0},"end":{"line":2,"character":4}},"context":{"diagnostics":[]}}|}
                 document)))
        "code action moves";
      assert_eq ~expected:(Some (at 2 4)) (position tracker);
      require
        (not
           (observe tracker
              (request "textDocument/formatting"
                 (Printf.sprintf "{%s}" document))))
        "formatting has no position");

  it "should put the cursor after the latest edit" (fun () ->
      let tracker = Cursor.create () in
      let change text =
        Printf.sprintf
          {|{"jsonrpc":"2.0","method":"textDocument/didChange","params":{"textDocument":{"uri":"file:///a.agda","version":2},"contentChanges":[{"range":{"start":{"line":0,"character":0},"end":{"line":0,"character":0}},"text":"x"},{"range":{"start":{"line":4,"character":2},"end":{"line":4,"character":2}},"text":%s}]}}|}
          (Json.render (Json.string text))
      in
      require (observe tracker (change "ab")) "edit moves";
      assert_eq ~expected:(Some (at 4 4)) (position tracker);
      require (observe tracker (change "a\n\240\159\153\130b")) "multiline edit";
      assert_eq ~expected:(Some (at 5 3)) (position tracker);
      require
        (not
           (observe tracker
              {|{"jsonrpc":"2.0","method":"textDocument/didChange","params":{"textDocument":{"uri":"file:///a.agda","version":3},"contentChanges":[{"text":"whole"}]}}|}))
        "a full replacement has no position");

  it "should count UTF-16 code units after an insertion" (fun () ->
      assert_eq ~expected:(at 1 5) (Cursor.end_of_insertion (at 1 2) "λ→x");
      assert_eq ~expected:(at 1 4)
        (Cursor.end_of_insertion (at 1 2) "\240\159\153\130");
      assert_eq ~expected:(at 3 1) (Cursor.end_of_insertion (at 1 2) "\n\nz"));

  it "should prefer the cursor a client states" (fun () ->
      let tracker = Cursor.create () in
      require
        (observe tracker
           (Printf.sprintf
              {|{"jsonrpc":"2.0","method":"ag2o/cursor","params":{%s,"position":{"line":9,"character":1}}}|}
              document))
        "stated cursor";
      require
        (not
           (observe tracker
              (request "textDocument/hover"
                 (Printf.sprintf {|{%s,"position":{"line":3,"character":7}}|}
                    document))))
        "inferred positions are ignored";
      assert_eq ~expected:(Some (at 9 1)) (position tracker));

  it "should start at an opened document and ignore malformed messages"
    (fun () ->
      let tracker = Cursor.create () in
      let opened uri =
        Printf.sprintf
          {|{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{"textDocument":{"uri":"%s","languageId":"agda","version":1,"text":""}}}|}
          uri
      in
      require (observe tracker (opened "file:///a.agda")) "first document";
      require
        (not (observe tracker (opened "file:///b.agda")))
        "a later document";
      assert_eq ~expected:(Some "file:///a.agda")
        (Option.map
           (fun (cursor : Cursor.t) -> cursor.uri)
           (Cursor.current tracker));
      List.iter
        (fun text -> require (not (observe tracker text)) text)
        [
          request "textDocument/hover"
            (Printf.sprintf {|{%s,"position":{"line":-1,"character":0}}|}
               document);
          request "textDocument/hover" {|{"position":{"line":1,"character":0}}|};
          {|{"jsonrpc":"2.0","id":1,"method":"textDocument/hover","method":"x","params":{}}|};
          {|{"jsonrpc":"2.0","id":1,"result":null}|};
        ]);

  it "should render the params of infoview/cursor" (fun () ->
      assert_eq
        ~expected:
          {|{"uri":"file:///a.agda","position":{"line":1,"character":2}}|}
        (Json.render
           (Cursor.to_json { uri = "file:///a.agda"; position = at 1 2 })))
