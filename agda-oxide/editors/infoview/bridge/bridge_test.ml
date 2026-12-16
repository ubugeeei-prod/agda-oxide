module Bridge = Infoview_bridge.Bridge

let describe, assert_eq, require = Test.(describe, assert_eq, require)

let () =
  describe "bridge" @@ fun it ->
  let uri = "file:///A.agda" in
  let source =
    "module A where\n\n\
     open import Agda.Builtin.Nat using (Nat)\n\n\
     x : Nat\n\
     x = ?\n"
  in
  let member value path =
    List.fold_left
      (fun value name ->
        match Json.member value name with
        | Some v -> v
        | None -> Test.fail ("no " ^ name))
      value path
  in
  let editor_messages outputs =
    List.filter_map
      (function Bridge.To_editor body -> Some (Json.parse body) | _ -> None)
      outputs
  in
  let page_messages page outputs =
    List.filter_map
      (function
        | Bridge.To_page (p, body) when p = page -> Some (Json.parse body)
        | _ -> None)
      outputs
  in
  let methods messages =
    List.filter_map
      (fun message ->
        match Json.member message "method" with
        | Some (Json.String m) -> Some m
        | _ -> None)
      messages
  in
  let editor bridge text = Bridge.step bridge (Bridge.Editor text) in
  let page bridge text = Bridge.step bridge (Bridge.Page (1, text)) in
  let start ?open_on_start ?(show = true) () =
    let bridge = Bridge.create ?open_on_start (Lsp.create ()) in
    let outputs =
      editor bridge
        (Printf.sprintf
           {|{"jsonrpc":"2.0","id":1,"method":"initialize","params":{"capabilities":{"window":{"showDocument":{"support":%b}},"workspace":{"applyEdit":true}}}}|}
           show)
    in
    (bridge, outputs)
  in
  let open_document bridge =
    editor bridge
      (Printf.sprintf
         {|{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{"textDocument":{"uri":"%s","languageId":"agda","version":1,"text":%s}}}|}
         uri
         (Json.render (Json.string source)))
  in

  it "should advertise the open command and the infoview server" (fun () ->
      let _, outputs = start () in
      match editor_messages outputs with
      | [ reply ] ->
          let capabilities = member reply [ "result"; "capabilities" ] in
          require
            (List.mem
               (Json.string Bridge.open_command)
               (match
                  member capabilities [ "executeCommandProvider"; "commands" ]
                with
               | Json.Array commands -> commands
               | _ -> []))
            "command";
          assert_eq ~expected:(Json.bool true)
            (member capabilities [ "experimental"; "ag2o"; "infoviewServer" ])
      | _ -> Test.fail "one reply");

  it "should greet a page and tell it the capabilities and cursor" (fun () ->
      let bridge, _ = start () in
      let hello = page_messages 1 (Bridge.step bridge (Bridge.Opened 1)) in
      assert_eq ~expected:[ "infoview/hello" ] (methods hello);
      let opened = open_document bridge in
      require
        (List.mem "textDocument/publishDiagnostics"
           (methods (editor_messages opened)))
        "editor";
      let to_page = methods (page_messages 1 opened) in
      require (List.mem "infoview/cursor" to_page) "cursor";
      require (List.mem "textDocument/publishDiagnostics" to_page) "diagnostics";
      match
        page_messages 1
          (page bridge
             {|{"jsonrpc":"2.0","id":"c","method":"infoview/connect","params":{}}|})
      with
      | [ reply ] ->
          assert_eq ~expected:(Json.string "c") (member reply [ "id" ]);
          assert_eq ~expected:(Json.bool true)
            (member reply [ "result"; "capabilities"; "infoview" ]);
          assert_eq ~expected:(Json.string uri)
            (member reply [ "result"; "cursor"; "uri" ]);
          assert_eq ~expected:(Json.bool true)
            (member reply [ "result"; "host"; "reveal" ])
      | _ -> Test.fail "one reply");

  it "should answer a page's requests under the page's own ids" (fun () ->
      let bridge, _ = start () in
      ignore (Bridge.step bridge (Bridge.Opened 1));
      ignore (open_document bridge);
      let outputs =
        page bridge
          (Printf.sprintf
             {|{"jsonrpc":"2.0","id":7,"method":"ag2o/goals","params":{"textDocument":{"uri":"%s"}}}|}
             uri)
      in
      assert_eq ~expected:[] (editor_messages outputs);
      match page_messages 1 outputs with
      | [ reply ] -> (
          assert_eq ~expected:(Json.int 7) (member reply [ "id" ]);
          match member reply [ "result"; "goals" ] with
          | Json.Array [ _ ] -> ()
          | _ -> Test.fail "one goal")
      | _ -> Test.fail "one reply");

  it "should keep the session's lifecycle and other commands from pages"
    (fun () ->
      let bridge, _ = start () in
      ignore (Bridge.step bridge (Bridge.Opened 1));
      List.iter
        (fun request ->
          match page_messages 1 (page bridge request) with
          | [ reply ] ->
              assert_eq ~expected:(Json.int (-32601))
                (member reply [ "error"; "code" ])
          | _ -> Test.fail request)
        [
          {|{"jsonrpc":"2.0","id":1,"method":"shutdown"}|};
          {|{"jsonrpc":"2.0","id":2,"method":"textDocument/formatting","params":{}}|};
          {|{"jsonrpc":"2.0","id":3,"method":"ag2o/cursor","params":{}}|};
          {|{"jsonrpc":"2.0","id":4,"method":"workspace/executeCommand","params":{"command":"ag2o.openInfoview"}}|};
          {|{"jsonrpc":"2.0","id":5,"method":"workspace/executeCommand","params":{"command":"other"}}|};
        ];
      assert_eq ~expected:[] (page bridge {|{"jsonrpc":"2.0","method":"exit"}|});
      match page_messages 1 (page bridge "{") with
      | [ reply ] ->
          assert_eq ~expected:(Json.int (-32700))
            (member reply [ "error"; "code" ])
      | _ -> Test.fail "parse error");

  it "should start the server for the open command and open the page" (fun () ->
      let bridge, _ = start () in
      let command id =
        editor bridge
          (Printf.sprintf
             {|{"jsonrpc":"2.0","id":%d,"method":"workspace/executeCommand","params":{"command":"ag2o.openInfoview","arguments":[]}}|}
             id)
      in
      assert_eq ~expected:[ Bridge.Listen ] (command 2);
      assert_eq ~expected:[] (command 3);
      let opened =
        editor_messages
          (Bridge.listening bridge ~url:"http://127.0.0.1:1/#token=t")
      in
      assert_eq ~expected:[ "window/showDocument" ] (methods opened);
      let show = List.hd opened in
      assert_eq ~expected:(Json.bool true)
        (member show [ "params"; "external" ]);
      assert_eq
        ~expected:[ Json.int 2; Json.int 3 ]
        (List.filter_map
           (fun m ->
             if Json.member m "method" = None then Json.member m "id" else None)
           opened);
      (* The editor's answer to the bridge's own request stays with it. *)
      let id = Json.render (member show [ "id" ]) in
      assert_eq ~expected:[]
        (editor bridge
           (Printf.sprintf
              {|{"jsonrpc":"2.0","id":%s,"result":{"success":true}}|} id));
      assert_eq ~expected:[ "window/showDocument" ]
        (methods (editor_messages (command 4))));

  it "should show the address when the editor cannot open it" (fun () ->
      let bridge, _ = start ~open_on_start:true ~show:false () in
      assert_eq ~expected:[ Bridge.Listen ]
        (List.filter (( = ) Bridge.Listen)
           (editor bridge
              {|{"jsonrpc":"2.0","method":"initialized","params":{}}|}));
      match
        editor_messages
          (Bridge.listening bridge ~url:"http://127.0.0.1:1/#token=t")
      with
      | [ message ] ->
          assert_eq
            ~expected:(Json.string "window/showMessage")
            (member message [ "method" ]);
          require
            (Test.contains (Json.render message) "http://127.0.0.1:1/#token=t")
            "address"
      | _ -> Test.fail "one message");

  it "should reveal ranges in the editor and forget closed pages" (fun () ->
      let bridge, _ = start () in
      ignore (Bridge.step bridge (Bridge.Opened 1));
      let outputs =
        page bridge
          {|{"jsonrpc":"2.0","id":1,"method":"infoview/reveal","params":{"uri":"file:///A.agda","range":{"start":{"line":1,"character":0},"end":{"line":1,"character":1}}}}|}
      in
      assert_eq ~expected:[ "window/showDocument" ]
        (methods (editor_messages outputs));
      assert_eq ~expected:1 (List.length (page_messages 1 outputs));
      assert_eq ~expected:[] (Bridge.step bridge (Bridge.Closed 1));
      ignore (open_document bridge);
      assert_eq ~expected:[] (page_messages 1 (open_document bridge)));

  it "should end with the session" (fun () ->
      let bridge, _ = start () in
      ignore (editor bridge {|{"jsonrpc":"2.0","id":9,"method":"shutdown"}|});
      let outputs = editor bridge {|{"jsonrpc":"2.0","method":"exit"}|} in
      assert_eq ~expected:(Some (Bridge.Exit 0))
        (List.find_opt (function Bridge.Exit _ -> true | _ -> false) outputs))
