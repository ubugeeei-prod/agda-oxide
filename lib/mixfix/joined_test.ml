let describe, equal_string, fail = Test.(describe, equal_string, fail)
let fixity = Mixfix_fixture_test.fixity
let show, resolve = Mixfix_fixture_test.(show, resolve)

let () =
  describe "joined mixfix parts" @@ fun it ->
  it "should take the trailing opening from the qualified operator" (fun () ->
      let op =
        Option.get (Mixfix.notation "if_then_else_" Mixfix.default_fixity)
      in
      let suffix = Mixfix.Joined ("then_else_", [ "then"; "else"; "" ], []) in
      let resolve head = Mixfix.resolve [| head; Mixfix.Atom "x"; suffix |] in
      (match resolve (Mixfix.Qualified_part ("Q.if", "if", [ op ])) with
      | Ok tree ->
          equal_string ~expected:"<within 1,2 if_then_else_ x>" (show tree)
      | Error _ -> fail "qualified suffix was rejected");
      match resolve (Mixfix.Part ("if", "if", [ op ])) with
      | Error _ -> ()
      | Ok _ -> fail "an unqualified head accepted invisible delimiters");
  it "should ensure that two parts joined leave the hole between them open"
    (fun () ->
      equal_string ~expected:"<within 1 ⟨_,_⟩ a>" (resolve "⟨ a ,_⟩");
      equal_string ~expected:"<within 0 ⟨_,_⟩ b>" (resolve "⟨_, b ⟩");
      (* The other holes are read as if the open one had been filled. *)
      equal_string ~expected:"<within 1 ⟨_,_⟩ [_+_ a b]>"
        (resolve "⟨ a + b ,_⟩");
      equal_string ~expected:"<within 1 _[_]≔_ m v>" (resolve "m [_]≔ v");
      equal_string ~expected:"<within 0 if_then_else_ a b>"
        (resolve "if_then a else b");
      equal_string ~expected:"<within 0 if_then_ a>" (resolve "if_then a");
      (* A closed operator is an operand wherever it stands. *)
      equal_string ~expected:"(f <within 1 ⟨_,_⟩ a> c)" (resolve "f ⟨ a ,_⟩ c");
      equal_string ~expected:"[_+_ <within 1 ⟨_,_⟩ a> c]"
        (resolve "⟨ a ,_⟩ + c");
      equal_string ~expected:"<within 1 ⟨_,_⟩ <within 0 ⟨_,_⟩ b>>"
        (resolve "⟨ ⟨_, b ⟩ ,_⟩");
      (* A position that cannot be parsed is reported in the tokens as given. *)
      equal_string ~expected:"error at 3" (resolve "⟨ a ,_⟩ ⟩");
      equal_string ~expected:"error at 1" (resolve "a ,_⟩");
      (* Parts that do not follow each other in any operator are no token. *)
      equal_string ~expected:"(a ⟩_, b)" (resolve "a ⟩_, b"));
  it "should ensure that several joined parts leave every inner hole open"
    (fun () ->
      equal_string ~expected:"<within 1,2 _⟦_≈_⟧ c>" (resolve "c ⟦_≈_⟧");
      equal_string ~expected:"<within 0,1 if_then_else_ c>"
        (resolve "if_then_else c");
      (* The operand before the parts is a whole application or operator. *)
      equal_string ~expected:"<within 1,2 _⟦_≈_⟧ (f c)>" (resolve "f c ⟦_≈_⟧");
      (* An empty piece at an end opens that outer hole as well. *)
      equal_string ~expected:"<within 1,2 if_then_else_ c>"
        (resolve "if c then_else_");
      equal_string ~expected:"<within 0,1 _⟦_≈_⟧ a>" (resolve "_⟦_≈ a ⟧");
      equal_string ~expected:"(f <within 0,1 _⟦_≈_⟧ a>)" (resolve "f _⟦_≈ a ⟧");
      equal_string ~expected:"[_*_ f <within 0,1 _⟦_≈_⟧ a>]"
        (resolve "f * _⟦_≈ a ⟧");
      (* An open last hole ends the operator, as in Agda's [placeholder End]:
         what follows is applied to the section. *)
      equal_string ~expected:"(<within 1,2 if_then_else_ c> a b)"
        (resolve "if c then_else_ a b");
      (* The operator still needs its remaining parts. *)
      equal_string ~expected:"error at 1" (resolve "f _⟦_≈");
      (* Parts out of order are no token. *)
      equal_string ~expected:"(c ≈_⟦_⟧)" (resolve "c ≈_⟦_⟧");
      equal_string ~expected:"error at 2" (resolve "c ⟦_≈_⟧ ⟧"));
  it "should retain a qualified head when a delimiter opens holes" (fun () ->
      let resolve name tokens =
        let op = Option.get (Mixfix.notation name (fixity Mixfix.Non 0.0)) in
        Mixfix.resolve (tokens [ op ])
      in
      let hom tail =
        resolve "Hom[_][_,_]" (fun ops ->
            Array.append
              [|
                Mixfix.Qualified_part ("Q.Hom[", "Hom[", ops); Mixfix.Atom "x";
              |]
              (tail ops))
      in
      (match
         hom (fun ops ->
             [| Mixfix.Joined ("][_,_]", [ "]["; ","; "]" ], ops) |])
       with
      | Ok (Mixfix.Section_holes (_, "Q.Hom[", [ 1; 2 ], [ Mixfix.Leaf "x" ]))
        ->
          ()
      | _ -> fail "two missing operands");
      (match
         hom (fun ops ->
             [|
               Mixfix.Part ("][", "][", ops);
               Mixfix.Atom "y";
               Mixfix.Joined (",_]", [ ","; "]" ], ops);
             |])
       with
      | Ok
          (Mixfix.Section
            (Mixfix.Within 2, _, "Q.Hom[", [ Mixfix.Leaf "x"; Mixfix.Leaf "y" ]))
        ->
          ()
      | _ -> fail "one missing operand");
      match
        resolve "pick_then_else_" (fun ops ->
            [|
              Mixfix.Qualified_part ("Q.pick", "pick", ops);
              Mixfix.Atom "x";
              Mixfix.Joined ("then_else_", [ "then"; "else"; "" ], ops);
            |])
      with
      | Ok (Mixfix.Section_holes (_, "Q.pick", [ 1; 2 ], [ Mixfix.Leaf "x" ]))
        ->
          ()
      | _ -> fail "inner and trailing missing operands");
  it "should keep joined holes open in a section with an open outer hole"
    (fun () ->
      let section name tokens =
        match Mixfix.notation name (fixity Mixfix.Non 0.0) with
        | Some notation -> (
            match Mixfix.resolve (Array.of_list (tokens [ notation ])) with
            | Ok tree -> show tree
            | Error position -> "error at " ^ string_of_int position)
        | None -> fail "not a notation"
      in
      equal_string ~expected:"(<within 0,2 if_then_else_ a> c b)"
        (section "if_then_else_" (fun only ->
             [
               Mixfix.Joined ("if_then", [ "if"; "then" ], only);
               Mixfix.Atom "a";
               Mixfix.Opening (Mixfix.After, "else_", "else", only);
               Mixfix.Atom "c";
               Mixfix.Atom "b";
             ]));
      equal_string ~expected:"<within 0,2 _⟦_≈_⟧ a>"
        (section "_⟦_≈_⟧" (fun only ->
             [
               Mixfix.Opening (Mixfix.Before, "_⟦", "⟦", only);
               Mixfix.Atom "a";
               Mixfix.Joined ("≈_⟧", [ "≈"; "⟧" ], only);
             ]));
      equal_string ~expected:"<within 0,2,3 _⟨_,_⟩_ a>"
        (section "_⟨_,_⟩_" (fun only ->
             [
               Mixfix.Opening (Mixfix.Before, "_⟨", "⟨", only);
               Mixfix.Atom "a";
               Mixfix.Joined (",_⟩_", [ ","; "⟩"; "" ], only);
             ]));
      (* A section without joined holes stays as the resolver left it. *)
      let notation name =
        Option.get (Mixfix.notation name (fixity Mixfix.Non 0.0))
      in
      let if_ = [ notation "if_then_else_" ] and pair = [ notation "⟨_,_⟩" ] in
      equal_string ~expected:"(<after if_then_else_ a c> <within 0 ⟨_,_⟩ b>)"
        (match
           Mixfix.resolve
             [|
               Mixfix.Part ("if", "if", if_);
               Mixfix.Atom "a";
               Mixfix.Part ("then", "then", if_);
               Mixfix.Atom "c";
               Mixfix.Opening (Mixfix.After, "else_", "else", if_);
               Mixfix.Joined ("⟨_,", [ "⟨"; "," ], pair);
               Mixfix.Atom "b";
               Mixfix.Part ("⟩", "⟩", pair);
             |]
         with
        | Ok tree -> show tree
        | Error position -> "error at " ^ string_of_int position))
