let register it =
  it "should reject a transitive self-import before requesting the root again"
    (fun () ->
      let requested = ref [] in
      let load name =
        requested := name :: !requested;
        Elab.Loaded
          ( "Child.agda",
            Source.of_string "module Child where\nimport Root\n",
            Elab.No_library )
      in
      let source = Source.of_string "module Root where\nimport Child\n" in
      let file = Parse.parse (Lex.scan source) in
      (match Elab.check (Elab.session ()) ~load ~path:"Root.agda" file with
      | _ -> Test.fail "accepted a cyclic import"
      | exception Elab.Error diagnostic ->
          Test.assert_eq ~expected:"Child.agda" diagnostic.path;
          Test.assert_eq ~expected:"cyclic module dependency through Root"
            diagnostic.message);
      Test.assert_eq ~expected:[ "Child" ] !requested)
