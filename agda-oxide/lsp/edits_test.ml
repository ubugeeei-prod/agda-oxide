let describe, require, equal_int = Test.(describe, require, equal_int)
let raises, fail, assert_eq = Test.(raises, fail, assert_eq)

let () =
  describe "edits" @@ fun it ->
  let object_ = Json.object_ in
  let formatting document value =
    Edits.formatting
      (Edits.formatting_document document (Wire.require_object value))
  in
  let proof_actions document value =
    Edits.proof_actions document
      (Edits.parse_code_actions (Wire.require_object value))
  in
  let field value name = Option.get (Json.member value name) in
  let int_field value name = Option.get (Json.integer (field value name)) in
  let uri = "file:///a.agda" in
  let open_ text =
    let workspace = Workspace.create () in
    Workspace.open_document workspace ~uri ~version:7 (Source.of_string text)
  in
  let position line character =
    object_ [ ("line", Json.int line); ("character", Json.int character) ]
  in
  let range first last = object_ [ ("start", first); ("end", last) ] in
  let rejected code run =
    raises
      ~expected:(Printf.sprintf "request error %d" code)
      ~matches:(function
        | Wire.Request_error (found, _) -> found = code | _ -> false)
      (fun () -> ignore (run ()))
  in
  let options ?(tab = Json.int 2) ?(spaces = Json.bool true) () =
    object_
      [ ("options", object_ [ ("tabSize", tab); ("insertSpaces", spaces) ]) ]
  in
  (* The goal is the token "?" at line 1, characters 9 to 10. *)
  let goal = "id : (A : Set) → A → A\nid A x = ?\n" in
  let touching document first last =
    let selection = Edits.selected_range (range first last) in
    let tokens =
      match Workspace.tokens document with
      | Ok tokens -> tokens
      | Error _ -> fail "the source did not scan"
    in
    let found = ref false in
    for index = 0 to Lex.count tokens - 1 do
      if Lex.matches tokens index "?" then
        found := Edits.touches document selection (Lex.token tokens index)
    done;
    !found
  in
  it "should return formatting edits for trailing space" (fun () ->
      let document = open_ "x : Set₁  \nx = Set\n" in
      (match formatting document (options ()) with
      | Json.Array [ edit ] ->
          assert_eq ~show:Json.render ~expected:(Json.string "")
            (field edit "newText");
          let range = field edit "range" in
          equal_int ~expected:0 (int_field (field range "start") "line");
          equal_int ~expected:8 (int_field (field range "start") "character");
          equal_int ~expected:10 (int_field (field range "end") "character")
      | _ -> fail "expected one edit");
      match formatting (open_ "x : Set₁\nx = Set\n") (options ()) with
      | Json.Array [] -> ()
      | _ -> fail "formatted text was edited");
  it "should validate formatting options" (fun () ->
      let document = open_ "x : Set₁\n" in
      rejected (-32602) (fun () ->
          formatting document (options ~tab:(Json.int 0) ()));
      rejected (-32602) (fun () ->
          formatting document (options ~spaces:(Json.int 1) ()));
      rejected (-32602) (fun () -> formatting document (object_ [])));
  it "should read a selection as an ordered pair of positions" (fun () ->
      let selection =
        Edits.selected_range (range (position 1 2) (position 3 0))
      in
      equal_int ~expected:1 selection.first_line;
      equal_int ~expected:2 selection.first_column;
      equal_int ~expected:3 selection.last_line;
      equal_int ~expected:0 selection.last_column;
      rejected (-32602) (fun () ->
          Edits.selected_range (range (position 3 0) (position 1 2)));
      rejected (-32602) (fun () ->
          Edits.selected_range (range (position 1 5) (position 1 4)));
      rejected (-32602) (fun () ->
          Edits.selected_range (range (position (-1) 0) (position 1 4)));
      rejected (-32602) (fun () -> Edits.selected_range (object_ [])));
  it "should let a cursor touch a token at either end" (fun () ->
      (* Leave a space after the goal so column 11 is past the token. *)
      let document = open_ "\nid A x = ? \n" in
      require
        (touching document (position 1 9) (position 1 9))
        "before the token";
      require
        (touching document (position 1 10) (position 1 10))
        "after the token";
      require (not (touching document (position 1 8) (position 1 8))) "one left";
      require
        (not (touching document (position 1 11) (position 1 11)))
        "one right";
      require
        (not (touching document (position 0 9) (position 0 9)))
        "another line");
  it "should let a selection touch a token it overlaps" (fun () ->
      let document = open_ goal in
      require
        (touching document (position 1 9) (position 1 10))
        "the token itself";
      require (touching document (position 0 0) (position 2 0)) "the whole text";
      require (touching document (position 1 0) (position 1 10)) "ending inside";
      (* A selection that only meets the token at a boundary does not overlap it. *)
      require
        (not (touching document (position 1 0) (position 1 9)))
        "ending before";
      require
        (not (touching document (position 1 10) (position 2 0)))
        "starting after");
  it "should offer only quickfixes" (fun () ->
      let context only =
        object_
          (("diagnostics", Json.array [])
          ::
          (match only with
          | None -> []
          | Some kinds -> [ ("only", Json.array (List.map Json.string kinds)) ])
          )
      in
      require (Edits.wants_quickfix (context None)) "no filter";
      require (Edits.wants_quickfix (context (Some [ "quickfix" ]))) "quickfix";
      require
        (Edits.wants_quickfix (context (Some [ "refactor"; "quickfix" ])))
        "mixed";
      require
        (not (Edits.wants_quickfix (context (Some [ "refactor" ]))))
        "refactor";
      require (not (Edits.wants_quickfix (context (Some [])))) "an empty filter";
      rejected (-32602) (fun () -> Edits.wants_quickfix (object_ [])));
  it "should fill a goal under the selection with a versioned edit" (fun () ->
      let action_params first last =
        object_
          [
            ("range", range first last);
            ("context", object_ [ ("diagnostics", Json.array []) ]);
          ]
      in
      let document = open_ goal in
      (match
         proof_actions document (action_params (position 1 9) (position 1 9))
       with
      | Json.Array [ action ] -> (
          assert_eq ~show:Json.render ~expected:(Json.string "quickfix")
            (field action "kind");
          match field (field action "edit") "documentChanges" with
          | Json.Array [ change ] -> (
              equal_int ~expected:7
                (int_field (field change "textDocument") "version");
              match field change "edits" with
              | Json.Array [ edit ] ->
                  assert_eq ~show:Json.render ~expected:(Json.string "x")
                    (field edit "newText")
              | _ -> fail "expected one edit")
          | _ -> fail "expected one document change")
      | _ -> fail "expected one action");
      (* Elsewhere in the document nothing is offered. *)
      match
        proof_actions document (action_params (position 0 0) (position 0 0))
      with
      | Json.Array [] -> ()
      | _ -> fail "an action was offered away from the goal");
  it "should map formatter failures to request errors" (fun () ->
      rejected (-32803) (fun () -> formatting (open_ "x\xff  \n") (options ()));
      let many = String.concat "" (List.init 4097 (fun _ -> "x \n")) in
      equal_int ~expected:4096
        (match
           formatting
             (open_ (String.concat "" (List.init 4096 (fun _ -> "x \n"))))
             (options ())
         with
        | Json.Array edits -> List.length edits
        | _ -> fail "expected an edit array");
      rejected (-32001) (fun () -> formatting (open_ many) (options ())));
  it "should accept an empty kind and reject malformed action contexts"
    (fun () ->
      require
        (Edits.wants_quickfix
           (object_
              [
                ("diagnostics", Json.array []);
                ("only", Json.array [ Json.string "" ]);
              ]))
        "an empty kind";
      rejected (-32602) (fun () ->
          Edits.wants_quickfix
            (object_
               [ ("diagnostics", Json.array []); ("only", Json.string "x") ]));
      rejected (-32602) (fun () ->
          Edits.wants_quickfix (object_ [ ("diagnostics", Json.null) ])));
  it "should separate proof resource exhaustion from failed checks" (fun () ->
      let document = open_ goal in
      let selection =
        Edits.Quickfix
          (Edits.selected_range (range (position 1 9) (position 1 9)))
      in
      let failing kind =
        Error
          {
            Check.kind;
            source = None;
            file = None;
            start = 0;
            length = 0;
            line = 1;
            column = 1;
            message = "failed";
          }
      in
      require
        (Edits.proof_actions
           ~prove:(fun _ -> failing Check.Typing)
           document selection
        = Json.array [])
        "a failed check offered an action";
      rejected (-32001) (fun () ->
          Edits.proof_actions
            ~prove:(fun _ -> failing Check.Resource)
            document selection);
      assert_eq ~show:Json.render ~expected:(Json.array [])
        (Edits.proof_actions document Edits.Skip));
  it "should snapshot a quick fix that fills every solved goal" (fun () ->
      let document =
        open_
          "id : (A : Set) → A → A\nid A x = ?\nk : (A : Set) → A → A\nk = ?\n"
      in
      let action =
        proof_actions document
          (object_
             [
               ("range", range (position 1 9) (position 1 10));
               ("context", object_ [ ("diagnostics", Json.array []) ]);
             ])
      in
      let edits =
        match action with
        | Json.Array [ action ] -> (
            match field (field action "edit") "documentChanges" with
            | Json.Array [ change ] -> (
                match field change "edits" with
                | Json.Array edits -> (field action "title", change, edits)
                | _ -> fail "expected an edit array")
            | _ -> fail "expected one document change")
        | _ -> fail "expected one action"
      in
      let title, change, edits = edits in
      let lines =
        Json.render title
        :: Json.render (field change "textDocument")
        :: List.map Json.render edits
      in
      Snap.check ~file:".snap/fill_goals.snap"
        ~path:"agda-oxide/lsp/.snap/fill_goals.snap"
        (String.concat "\n" lines ^ "\n"));
  it "should report lexical exhaustion while formatting as a resource error"
    (fun () ->
      let nested = String.concat "" (List.init 300 (fun _ -> "{- ")) in
      rejected (-32001) (fun () -> formatting (open_ nested) (options ())))
