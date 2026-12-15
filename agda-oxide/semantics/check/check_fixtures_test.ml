let describe, require, equal_int, equal_string, fail =
  Test.(describe, require, equal_int, equal_string, fail)

let run () =
  describe "checker fixtures" @@ fun it ->
  let check = Check_support_test.check in
  let fixture name =
    In_channel.with_open_bin
      ("../../../.x/fixtures/owned/" ^ name)
      In_channel.input_all
  in

  let definitions name expected =
    match check (fixture name) with
    | Ok result -> equal_int ~expected (Check.declarations result)
    | Error error -> fail error.message
  in

  it "should ensure that owned fixtures check in process" (fun () ->
      definitions "identity.agda" 2;
      definitions "nat.agda" 6;
      definitions "recursive_nat.agda" 10;
      definitions "sort_shadow.agda" 4;
      definitions "split_order_fields.agda" 17;
      definitions "trailing_hidden_bound.agda" 5;
      definitions "builtin_modules.agda" 8;
      definitions "own_natural.agda" 7;
      definitions "index_cycles.agda" 9;
      definitions "irrelevant_definitions.agda" 12;
      definitions "abstracted_fields.agda" 43;
      definitions "scoped_helpers.agda" 13;
      definitions "solvable_metas.agda" 55;
      definitions "positivity_accepted.agda" 32;
      definitions "inductivity_declared.agda" 15;
      definitions "candidate_constructors.agda" 7;
      definitions "opened_fields.agda" 12;
      definitions "sized_recursion.agda" 60);
  it "should let a module see the builtins of the modules checked before it"
    (fun () ->
      (* As in pinned Agda, the session binds NATURAL once, and a later
         module that does not import the binding still folds its numerals. *)
      let load name =
        let path = String.map (function '.' -> '/' | c -> c) name ^ ".agda" in
        match fixture path with
        | text -> Check.Loaded (path, Source.of_string text, Check.No_library)
        | exception Sys_error _ -> Check.Missing
      in
      let siblings imports =
        Check.run ~load ~path:"Siblings.agda"
          (Source.of_string
             ("module Siblings where\n"
             ^ String.concat ""
                 (List.map (fun name -> "import " ^ name ^ "\n") imports)))
      in
      (match
         Check.run ~load ~path:"sibling_builtins.agda"
           (Source.of_string (fixture "sibling_builtins.agda"))
       with
      | Ok result -> equal_int ~expected:1 (Check.declarations result)
      | Error error -> fail error.message);
      (match siblings [ "Agda.Builtin.Nat"; "sibling_builtins.own_nat" ] with
      | Error diagnostic ->
          Test.assert_eq ~expected:(Some "sibling_builtins/own_nat.agda")
            diagnostic.file;
          equal_string ~expected:"duplicate binding for builtin NATURAL"
            diagnostic.message
      | Ok _ -> fail "a session bound NATURAL twice");
      match siblings [ "sibling_builtins.own_nat"; "Agda.Builtin.Nat" ] with
      | Error diagnostic ->
          Test.assert_eq ~expected:None diagnostic.file;
          equal_string
            ~expected:
              "duplicate binding for builtin NATURAL through the import of \
               Agda.Builtin.Nat"
            diagnostic.message
      | Ok _ -> fail "a session bound NATURAL twice");
  it "should ensure that the negative fixture fails for the oracle's reason"
    (fun () ->
      match check (fixture "wrong_type.agda") with
      | Error diagnostic ->
          require (diagnostic.kind = Check.Typing) "wrong diagnostic category";
          equal_string ~expected:"Bool !=< Nat" diagnostic.message
      | Ok _ -> fail "a boolean checked as a natural");
  it "should ensure that a clause on a record field splits it first" (fun () ->
      (* Pinned Agda leaves [h x (checked false)] stuck on [x]. *)
      match check (fixture "split_order_stuck.agda") with
      | Error diagnostic ->
          require (diagnostic.kind = Check.Typing) "wrong diagnostic category";
          equal_string
            ~expected:
              "h x (checked false) ≡ h x (checked false) !=< h x (checked \
               false) ≡ false"
            diagnostic.message
      | Ok _ -> fail "a stuck clause reduced")
