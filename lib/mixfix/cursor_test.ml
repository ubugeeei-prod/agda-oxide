let describe, require, equal_string, raises =
  Test.(describe, require, equal_string, raises)

let invalid_argument, fail, failf = Test.(invalid_argument, fail, failf)

let fixity, notations, tokens, show =
  Mixfix_fixture_test.(fixity, notations, tokens, show)

let resolve, level = Mixfix_fixture_test.(resolve, level)

let () =
  describe "mixfix cursor" @@ fun it ->
  (* An operator continues only with its own parts, in order, each spelled as
   the operator spells it and naming the operator among its candidates. *)
  it "should ensure that operators continue only with their own parts"
    (fun () ->
      equal_string ~expected:"error at 0" (resolve "then c then a else b");
      equal_string ~expected:"error" (level "if c then a then");
      equal_string ~expected:"error" (level "if c then a then_");
      (* Only an operator of one part is a section [e ∙_] of its first part. *)
      equal_string ~expected:"error" (level "a ⟨_");
      equal_string ~expected:"error" (level "_⟩ f ⟩ b");
      let if_then =
        List.filter
          (fun (notation : Mixfix.notation) -> notation.name = "if_then_")
          notations
      in
      let stranger =
        [|
          Mixfix.Part ("if", "if", if_then);
          Mixfix.Atom "c";
          Mixfix.Part ("then", "then", []);
          Mixfix.Atom "a";
        |]
      in
      require
        (Result.is_error (Mixfix.resolve stranger))
        "a part that does not name the operator continued it");
  it "should let a qualified first part select its plain delimiters" (fun () ->
      let choices =
        [ Option.get (Mixfix.notation "if_then_" Mixfix.default_fixity) ]
      in
      let first = Mixfix.Qualified_part ("M.if", "if", choices) in
      let phrase delimiter =
        [| first; Mixfix.Atom "c"; delimiter; Mixfix.Atom "a" |]
      in
      assert (
        Mixfix.resolve (phrase (Mixfix.Part ("then", "then", [])))
        = Ok
            (Mixfix.Operator
               ("if_then_", "M.if", [ Mixfix.Leaf "c"; Mixfix.Leaf "a" ])));
      assert (
        Result.is_error
          (Mixfix.resolve
             (phrase (Mixfix.Qualified_part ("M.then", "then", choices))))));
  it "should ensure that unparsable sequences report how far they got"
    (fun () ->
      equal_string ~expected:"error at 1" (resolve "a +");
      equal_string ~expected:"error at 0" (resolve "+ a");
      equal_string ~expected:"error at 2" (resolve "a + +");
      equal_string ~expected:"error at 3" (resolve "⟨ a , b");
      match Mixfix.resolve [||] with
      | Error 0 | Error -1 -> ()
      | _ -> fail "an empty sequence parsed");
  (* One step for the atom, then one for each attempt at an operator and each
   operand: [a + b] costs three. *)
  it "should ensure that every attempt costs a step" (fun () ->
      let exhausted max_steps words =
        match Mixfix.resolve ~max_steps (tokens words) with
        | _ -> false
        | exception Mixfix.Resource_exhausted -> true
      in
      require (not (exhausted 1 [ "a" ])) "one atom needs one step";
      require (exhausted 0 [ "a" ]) "no step resolved an atom";
      require (not (exhausted 3 [ "a"; "+"; "b" ])) "an infix needs three steps";
      require (exhausted 2 [ "a"; "+"; "b" ]) "an attempt cost no step");
  it "should ensure that backtracking is bounded" (fun () ->
      let words =
        List.init 200 (fun index -> if index mod 2 = 0 then "a" else "+")
      in
      raises ~expected:"Mixfix.Resource_exhausted"
        ~matches:(function Mixfix.Resource_exhausted -> true | _ -> false)
        (fun () -> ignore (Mixfix.resolve ~max_steps:10 (tokens words)));
      invalid_argument (fun () -> ignore (Mixfix.resolve ~max_steps:(-1) [||]));
      (* A long chain stays linear in practice. *)
      match Mixfix.resolve ~max_steps:10_000 (tokens (words @ [ "a" ])) with
      | Ok _ -> ()
      | Error _ -> fail "a long left-associative chain did not parse");
  it "should parse each hole once in chains whose operators share a part"
    (fun () ->
      (* Equational reasoning: both step forms begin with [≈⟨], so the hole
         of a step that ends with [⟨] is first tried up to a [⟩]. Without
         remembering parsed holes, [⟨] then opens [_⟨_⟩_] over the rest of
         the chain, and the attempts grow exponentially with its length. *)
      let chain =
        List.filter_map
          (fun (name, fixity) -> Mixfix.notation name fixity)
          [
            ("begin_", fixity Mixfix.Non 1.0);
            ("_≈⟨_⟩_", fixity Mixfix.Right 2.0);
            ("_≈⟨_⟨_", fixity Mixfix.Right 2.0);
            ("_∎", fixity Mixfix.Non 3.0);
            ("_⟨_⟩_", fixity Mixfix.Left 0.0);
            ("_$_", fixity Mixfix.Right (-1.0));
          ]
      in
      let token word =
        match
          List.filter
            (fun (notation : Mixfix.notation) ->
              Array.exists (String.equal word) notation.parts)
            chain
        with
        | [] -> Mixfix.Atom word
        | candidates -> Mixfix.Part (word, word, candidates)
      in
      let steps = 16 in
      let words =
        "begin" :: "x0"
        :: List.concat
             (List.init steps (fun index ->
                  let close = if index mod 3 = 0 then "⟩" else "⟨" in
                  [
                    "≈⟨"; "p"; "$"; "q"; close; "x" ^ string_of_int (index + 1);
                  ]))
        @ [ "∎" ]
      in
      let rec expected index =
        if index = steps then "[_∎ x" ^ string_of_int index ^ "]"
        else
          Printf.sprintf "[%s x%d [_$_ p q] %s]"
            (if index mod 3 = 0 then "_≈⟨_⟩_" else "_≈⟨_⟨_")
            index
            (expected (index + 1))
      in
      match
        Mixfix.resolve ~max_steps:5_000 (Array.of_list (List.map token words))
      with
      | Ok tree ->
          equal_string ~expected:("[begin_ " ^ expected 0 ^ "]") (show tree)
      | Error position -> failf "the chain stopped at token %d" position)
