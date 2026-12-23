let equal_string, fail = Test.(equal_string, fail)

let cursor, expression, rejects =
  Grammar_support_test.(cursor, expression, rejects)

let register it =
  it "should keep the pattern forms of atoms" (fun () ->
      let atom text = (Grammar.atom (cursor text)).form in
      (match atom ".x" with Concrete.Dot _ -> () | _ -> fail "dot");
      (match atom "()" with Concrete.Absurd -> () | _ -> fail "absurd");
      (match atom "x@(c y)" with Concrete.As (_, _) -> () | _ -> fail "as");
      (match atom "{x = y}" with
      | Concrete.Braces { form = Concrete.Named (_, _); _ } -> ()
      | _ -> fail "named");
      (match atom "{{x}}" with
      | Concrete.Double_braces _ -> ()
      | _ -> fail "instance");
      (match atom "..." with Concrete.Ellipsis -> () | _ -> fail "ellipsis");
      (match atom "A.B.c" with Concrete.Ident -> () | _ -> fail "qualified");
      (* [R.constructor] ends a qualified name with the keyword. *)
      (match expression "R.constructor x" with
      | {
       form = Concrete.Raw_app [ { form = Concrete.Ident; first; last }; _ ];
       _;
      }
        when last = first + 2 ->
          ()
      | _ -> fail "R.constructor");
      match atom "record { a = x ; b = y }" with
      | Concrete.Record_expr [ _; _ ] -> ()
      | _ -> fail "record");
  it "should keep a record update base and its field assignments" (fun () ->
      let cursor = cursor "record (make x) { first = y ; second = z }" in
      let update = Grammar.expression cursor in
      (match update.form with
      | Concrete.Record_update (original, [ (first, _); (second, _) ]) ->
          equal_string ~expected:"(make x)"
            (Concrete.name_text cursor.tokens original);
          equal_string ~expected:"first" (Lex.text cursor.tokens first);
          equal_string ~expected:"second" (Lex.text cursor.tokens second)
      | _ -> fail "the update did not retain its base and fields");
      (match (expression "record old {}").form with
      | Concrete.Record_update ({ form = Ident; _ }, []) -> ()
      | _ -> fail "the update did not keep the empty field list");
      rejects "record make x { a = y }" "expected left_brace";
      rejects "record old { Fields }" "expected a field assignment";
      rejects "record old { R.a = y }" "expected an unqualified field name");
  it "should bound nesting through record update bases" (fun () ->
      let tokens =
        Lex.scan (Source.of_string "record (record (record old {}) {}) {}")
      in
      let parse max_depth = Grammar.atom (Cursor.cursor_of ~max_depth tokens) in
      ignore (parse 32);
      match parse 3 with
      | _ -> fail "a record update exceeded its depth limit"
      | exception Concrete.Resource_exhausted -> ());
  it "should preserve instance visibility and the original delimiters"
    (fun () ->
      let parse text expected =
        let cursor = cursor text in
        let node = Grammar.atom cursor in
        equal_string ~expected:text (Concrete.name_text cursor.tokens node);
        match node.form with
        | Concrete.Double_braces { form = Ident; _ } -> ()
        | _ -> fail expected
      in
      parse "⦃ x ⦄" "a Unicode pair is an instance argument";
      parse "{{ x ⦄" "a Unicode close completes an ASCII instance argument";
      parse "⦃ x }}" "an ASCII close completes a Unicode instance argument";
      (match (expression "∀ ⦃ x : A ⦄ ⦃ @0 y ⦄ → A").form with
      | Concrete.Pi
          ( [
              { visibility = Instance; type_ = Some _; erasure = None; _ };
              { visibility = Instance; type_ = None; erasure = Some _; _ };
            ],
            _ ) ->
          ()
      | _ -> fail "the Unicode binders did not survive the telescope");
      rejects "⦃ x } }" "expected adjacent closing instance braces";
      rejects "{ x ⦄" "expected right_brace");
  it "should read idiom brackets standing alone" (fun () ->
      let atom text = (Grammar.atom (cursor text)).form in
      (match atom "⦇ f a b ⦈" with
      | Concrete.Idiom [ { form = Concrete.Raw_app [ _; _; _ ]; _ } ] -> ()
      | _ -> fail "an idiom bracket around an application");
      (match atom "⦇ f ⦈" with
      | Concrete.Idiom [ { form = Concrete.Ident; _ } ] -> ()
      | _ -> fail "an idiom bracket around a name");
      (* Joined to other characters the brackets are part of a name. *)
      (match atom "⦇f" with Concrete.Ident -> () | _ -> fail "a name with ⦇");
      (match (expression "f ⦇ g a ⦈ b").form with
      | Concrete.Raw_app [ _; { form = Concrete.Idiom _; _ }; _ ] -> ()
      | _ -> fail "an idiom bracket as an argument");
      (match (expression "f (| g (| h a |) b |)").form with
      | Concrete.Raw_app
          [
            _;
            {
              form =
                Concrete.Idiom
                  [
                    {
                      form =
                        Concrete.Raw_app
                          [ _; { form = Concrete.Idiom _; _ }; _ ];
                      _;
                    };
                  ];
              _;
            };
          ] ->
          ()
      | _ -> fail "nested ASCII idiom brackets");
      List.iter
        (fun text ->
          match atom text with
          | Concrete.Idiom [] -> ()
          | _ -> fail "an idiom bracket without alternatives")
        [ "(|)"; "⦇⦈" ];
      (match atom "⦇ x | (| f a | g b |) | y ⦈" with
      | Concrete.Idiom
          [
            { form = Ident; _ };
            {
              form = Idiom [ { form = Raw_app _; _ }; { form = Raw_app _; _ } ];
              _;
            };
            { form = Ident; _ };
          ] ->
          ()
      | _ -> fail "alternatives with nested ASCII and Unicode delimiters");
      rejects "(| f a )" "expected |) to close the idiom bracket";
      rejects "(| f a | )" "expected |) to close the idiom bracket";
      rejects "(| f a | |)" "expected an expression";
      rejects "(| λ a → a | f |)" "parenthesize this expression";
      rejects "(| |)" "expected an expression";
      rejects "(| )" "expected an expression";
      rejects "⦇ f a" "expected ⦈ to close the idiom bracket";
      rejects "⦇ ⦈" "expected an expression")
