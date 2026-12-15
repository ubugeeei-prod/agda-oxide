let equal_string = Test.equal_string
let fail = Test.fail
let cursor, expression = Grammar_support_test.(cursor, expression)

let register it =
  it "should preserve do statements and their source intervals" (fun () ->
      let cursor = cursor "do\n  x ← f y\n  _ <- g x\n  h x\n  x" in
      let expression = Grammar.expression cursor in
      let text = Concrete.name_text cursor.tokens in
      equal_string ~expected:"do\n  x ← f y\n  _ <- g x\n  h x\n  x"
        (text expression);
      match expression.form with
      | Concrete.Do
          ([ Do_bind first; Do_bind second; Do_then action ], Do_result result)
        ->
          equal_string ~expected:"x" (Lex.text cursor.tokens first.name);
          equal_string ~expected:"←" (Lex.text cursor.tokens first.arrow);
          equal_string ~expected:"f y" (text first.value);
          equal_string ~expected:"_" (Lex.text cursor.tokens second.name);
          equal_string ~expected:"<-" (Lex.text cursor.tokens second.arrow);
          equal_string ~expected:"g x" (text second.value);
          equal_string ~expected:"h x" (text action);
          equal_string ~expected:"x" (text result)
      | _ -> fail "the do statements were not parsed in source order");
  it "should preserve the pattern and value of a final absurd bind" (fun () ->
      let cursor = cursor "do\n  x ← m\n  whole@(()) <- f x" in
      let text = Concrete.name_text cursor.tokens in
      match (Grammar.expression cursor).form with
      | Concrete.Do ([ Do_bind _ ], Do_absurd { pattern; arrow; value }) ->
          equal_string ~expected:"whole@(())" (text pattern);
          equal_string ~expected:"<-" (Lex.text cursor.tokens arrow);
          equal_string ~expected:"f x" (text value)
      | _ -> fail "an absurd bind should be the last statement");
  it "should keep the pattern of a do bind that is not one name" (fun () ->
      let cursor = cursor "do\n  (a , b) ← f\n  c x ← g a\n  h b" in
      let expression = Grammar.expression cursor in
      let text = Concrete.name_text cursor.tokens in
      match expression.form with
      | Concrete.Do ([ Do_match pair; Do_match applied ], _) ->
          equal_string ~expected:"(a , b)" (text pair.pattern);
          equal_string ~expected:"f" (text pair.value);
          equal_string ~expected:"c x" (text applied.pattern);
          equal_string ~expected:"←" (Lex.text cursor.tokens applied.arrow);
          equal_string ~expected:"g a" (text applied.value)
      | _ -> fail "the pattern binds were not kept in source order");
  it "should keep the alternatives of a bind in a do block" (fun () ->
      let cursor =
        cursor
          "do\n\
          \  just y ← m where nothing → n\n\
          \  z ← k y\n\
          \    where suc w → w\n\
          \          zero → o\n\
          \  f z"
      in
      let text = Concrete.name_text cursor.tokens in
      match (Grammar.expression cursor).form with
      | Concrete.Do
          ( [
              Do_match { pattern; alternatives = [ nothing ]; _ };
              Do_match
                {
                  pattern = { form = Concrete.Ident; _ } as name;
                  alternatives = [ { patterns = [ successor ]; _ }; _ ];
                  _;
                };
            ],
            _ ) ->
          equal_string ~expected:"just y" (text pattern);
          equal_string ~expected:"nothing" (text (List.hd nothing.patterns));
          equal_string ~expected:"z" (text name);
          equal_string ~expected:"suc w" (text successor)
      | _ -> fail "the binds and alternatives were not kept")
