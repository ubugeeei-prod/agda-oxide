let describe, require, equal_string = Test.(describe, require, equal_string)
let assert_eq, fail, failf = Test.(assert_eq, fail, failf)

(* [html⟦ … ⟧] under [--html-syntax]. *)
let run () =
  describe "grammar markup" @@ fun it ->
  let markup text =
    let tokens =
      Lex.scan (Source.of_string ("{-# OPTIONS --html-syntax #-}\n" ^ text))
    in
    let cursor = Cursor.cursor_of tokens in
    cursor.position <- 1;
    (tokens, Grammar.expression cursor)
  in
  let root text =
    match markup text with
    | tokens, { form = Concrete.Html root; _ } -> (tokens, root)
    | _ -> failf "%S is not markup" text
  in
  let rejects text fragment =
    match markup text with
    | _ -> failf "accepted %S" text
    | exception Concrete.Error { token; message } ->
        require
          (String.length fragment <= String.length message
          && String.sub message 0 (String.length fragment) = fragment)
          (Printf.sprintf "expected %S, got %S" fragment message);
        token
  in
  it "should leave html⟦ a name without the option" (fun () ->
      let cursor = Cursor.cursor_of (Lex.scan (Source.of_string "html⟦ x ⟧")) in
      match (Grammar.expression cursor).form with
      | Concrete.Raw_app
          [ { form = Concrete.Ident; _ }; _; { form = Concrete.Ident; _ } ] ->
          ()
      | _ -> fail "html⟦ changed meaning without the option");
  it "should parse an element with attributes, text, splices, and a void child"
    (fun () ->
      let tokens, root =
        root
          "html⟦\n\
          \  <div class=\"c\" onClick={modify n suc}>\n\
          \    Count: {show n}\n\
          \    <br/>\n\
          \  </div>\n\
           ⟧"
      in
      let text token = Lex.text tokens token in
      match root.node with
      | Concrete.Html_element
          {
            tag;
            attributes =
              [
                { attribute = c; value = Concrete.Html_quoted value };
                {
                  attribute = click;
                  value =
                    Concrete.Html_braced
                      {
                        node =
                          Concrete.Html_splice
                            { form = Concrete.Raw_app [ _; _; _ ]; _ };
                        _;
                      };
                };
              ];
            children =
              Some
                [
                  { node = Concrete.Html_text count; _ };
                  { node = Concrete.Html_splice _; _ };
                  {
                    node =
                      Concrete.Html_element
                        { tag = br; attributes = []; children = None };
                    _;
                  };
                ];
          } ->
          assert_eq
            ~expected:[ "div"; "class"; "\"c\""; "onClick"; "br" ]
            (List.map text [ tag; c; value; click; br ]);
          assert_eq ~expected:(Ok (Lex.Text "Count: "))
            (Lex.literal tokens count);
          equal_string ~expected:"<" (text root.markup_first);
          equal_string ~expected:">" (text root.markup_last)
      | _ -> fail "unexpected markup tree");
  it "should parse an element as an attribute value and keep html⟦ an atom"
    (fun () ->
      match markup "f html⟦<S fallback={<p>Wait</p>}><h1>{x}</h1></S>⟧ y" with
      | ( _,
          {
            form =
              Concrete.Raw_app
                [
                  _;
                  {
                    form =
                      Concrete.Html
                        {
                          node =
                            Concrete.Html_element
                              {
                                attributes =
                                  [
                                    {
                                      value =
                                        Concrete.Html_braced
                                          {
                                            node =
                                              Concrete.Html_nested
                                                {
                                                  node = Concrete.Html_element _;
                                                  _;
                                                };
                                            _;
                                          };
                                      _;
                                    };
                                  ];
                                children = Some [ _ ];
                                _;
                              };
                          _;
                        };
                    _;
                  };
                  _;
                ];
            _;
          } ) ->
          ()
      | _ -> fail "unexpected markup tree");
  it "should report mismatched and unclosed elements at their names" (fun () ->
      let at text fragment expected =
        let token = rejects text fragment in
        let tokens =
          Lex.scan (Source.of_string ("{-# OPTIONS --html-syntax #-}\n" ^ text))
        in
        equal_string ~expected (Lex.text tokens token)
      in
      at "html⟦<div><p>a</span></div>⟧" "closing tag </span> does not match <p>"
        "span";
      at "html⟦<div><p>a</div>⟧" "closing tag </div> does not match <p>" "div";
      at "html⟦<div>a⟧" "element <div> is not closed" "div";
      at "html⟦<p>a</p><p>b</p>⟧" "html⟦ … ⟧ holds one element" "<";
      at "html⟦\n  ⟧" "html⟦ ⟧ needs an element" "html⟦";
      at "html⟦<p>{}</p>⟧" "expected an expression between" "}";
      at "html⟦<p x=y></p>⟧" "expected a string or {…}" "y";
      at "html⟦</p>⟧" "a closing tag without its element" "</";
      at "html⟦<>a</p>⟧" "closing tag </p> does not match <>" "p";
      at "html⟦<>a⟧" "fragment <> is not closed" "<");
  it "should parse fragments and bare attributes" (fun () ->
      match root "html⟦<>a<input disabled value=\"v\"/>{<>b</>}</>⟧" with
      | ( tokens,
          {
            node =
              Concrete.Html_fragment
                [
                  { node = Concrete.Html_text _; _ };
                  {
                    node =
                      Concrete.Html_element
                        {
                          attributes =
                            [
                              { attribute; value = Concrete.Html_bare };
                              { value = Concrete.Html_quoted _; _ };
                            ];
                          children = None;
                          _;
                        };
                    _;
                  };
                  {
                    node =
                      Concrete.Html_nested
                        { node = Concrete.Html_fragment [ _ ]; _ };
                    _;
                  };
                ];
            _;
          } ) ->
          equal_string ~expected:"disabled" (Lex.text tokens attribute)
      | _ -> fail "unexpected markup tree")
