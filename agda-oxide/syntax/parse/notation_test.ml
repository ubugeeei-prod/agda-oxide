let equal_int, assert_eq, fail = Test.(equal_int, assert_eq, fail)

let declarations, rejects, rejects_at =
  Parse_support_test.(declarations, rejects, rejects_at)

let register it =
  it "should leave the separator after a pattern directive for the record block"
    (fun () ->
      let check separator =
        let text =
          "record R : Set where\n  pattern" ^ separator ^ "no-eta-equality"
        in
        match declarations text with
        | [ { decl = Parse.Record { body = Some [ first; second ]; _ }; _ } ] ->
            assert_eq ~expected:(Parse.Record_directive first.token) first.decl;
            assert_eq ~expected:(Parse.Record_directive second.token)
              second.decl
        | _ -> fail "expected two record directives"
      in
      check "\n  ";
      check "; ";
      check " {- gap -}; ";
      rejects "pattern =;" "expected a name");
  it "should keep the parameters of pattern synonyms" (fun () ->
      (match declarations "pattern yes a = true because ofʸ a" with
      | [
       {
         decl =
           Parse.Pattern_synonym
             { parameters = [ (_, Parse.Explicit) ]; body; _ };
         _;
       };
      ] -> (
          match body.form with
          | Parse.Raw_app [ _; _; _; _ ] -> ()
          | _ -> fail "the right side is one expression")
      | _ -> fail "expected one pattern synonym");
      (match declarations "pattern s<s {m} {{n}} p = s≤s {m} {n} p" with
      | [
       {
         decl =
           Parse.Pattern_synonym
             {
               parameters =
                 [
                   (_, Parse.Implicit); (_, Parse.Instance); (_, Parse.Explicit);
                 ];
               _;
             };
         _;
       };
      ] ->
          ()
      | _ -> fail "hidden parameters were not kept");
      match declarations "pattern two = suc (suc zero)" with
      | [ { decl = Parse.Pattern_synonym { parameters = []; _ }; _ } ] -> ()
      | _ -> fail "a synonym without parameters");
  it "should keep the name after a pattern parameter label" (fun () ->
      match declarations "pattern p {x = {- gap -} x} = q" with
      | [ { decl = Parse.Pattern_synonym { parameters; _ }; _ } ] ->
          assert_eq ~expected:[ (11, Parse.Implicit) ] parameters
      | _ -> fail "expected one pattern synonym");
  it "should report the offending token in a hidden pattern parameter"
    (fun () ->
      let missing = "expected the name of a parameter" in
      let renamed = "a pattern synonym parameter cannot be renamed" in
      rejects_at "pattern p {} = q" 5 missing;
      rejects_at "pattern p {x = } = c x" 9 missing;
      rejects_at "pattern p {x =" 8 missing;
      rejects_at "pattern p {x =\ny = q" 9 missing;
      rejects_at "pattern p {x = y} = c y" 9 renamed;
      rejects_at "pattern p {x = {- gap -} y} = q" 11 renamed;
      rejects_at "pattern p {x = x" 10 "expected right_brace";
      rejects_at "pattern p {{x = x}} = q" 8 "expected right_brace");
  it "should keep syntax arguments apart from the notation" (fun () ->
      (match declarations "syntax Σ-syntax A (λ x → B) = Σ[ x ∈ A ] B" with
      | [ { decl = Parse.Syntax { arguments; notation; _ }; _ } ] ->
          (match arguments with
          | [ { syntax_binders = []; _ }; { syntax_binders = [ _ ]; _ } ] -> ()
          | _ -> fail "a hole and a binding were expected");
          (* Every token after the equals sign belongs to the notation. *)
          equal_int ~expected:6 (List.length notation)
      | _ -> fail "expected one syntax declaration");
      (match
         declarations "syntax step x q p = x ≡⟨ p ⟩ q\ny : Set₁\ny = Set"
       with
      | [
       { decl = Parse.Syntax { arguments = [ _; _; _ ]; notation; _ }; _ }; _; _;
      ] ->
          equal_int ~expected:5 (List.length notation)
      | _ -> fail "the notation ran into the next declaration");
      (match declarations "syntax f {A = T} ⦃ λ x → h ⦄ = go[ x ∶ T ] h" with
      | [ { decl = Parse.Syntax { arguments; _ }; _ } ] ->
          let shape (arg : Parse.syntax_argument) =
            ( arg.syntax_visibility,
              Option.is_some arg.syntax_label,
              List.length arg.syntax_binders )
          in
          assert_eq
            ~expected:[ (Parse.Implicit, true, 0); (Parse.Instance, false, 1) ]
            (List.map shape arguments)
      | _ -> fail "expected a named implicit hole and an instance binding");
      rejects "syntax f {{T}} = go[ T ]" "expected the name of a hole";
      rejects "syntax f {A = } = go[ T ]" "expected the name of a hole";
      rejects "syntax f {A = (λ x → h)} = go[ x ] h"
        "expected the name of a hole";
      rejects "syntax f (λ → b) = b" "expected a binder name";
      rejects "syntax f (λ x → (b)) = x b" "expected the name of a hole";
      rejects "syntax f x =" "expected a notation";
      rejects "syntax f 1 = x" "expected an argument of the syntax declaration")
