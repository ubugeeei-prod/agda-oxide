let describe, require, equal_string = Test.(describe, require, equal_string)

let () =
  describe "synth scope" @@ fun it ->
  it "should render only names that read back as themselves" (fun () ->
      require (Synth_scope.renderable "x") "a plain name";
      List.iter
        (fun name ->
          require (not (Synth_scope.renderable name)) ("renders " ^ name))
        [ ""; "_"; "a b"; "M.x"; "where"; "record" ]);
  it "should resolve a name only at its innermost binding" (fun () ->
      let names = [ "x"; "y"; "x" ] in
      require (Synth_scope.resolves names 0 "x") "the innermost x";
      require (not (Synth_scope.resolves names 2 "x")) "a shadowed x";
      require (Synth_scope.resolves names 1 "y") "y");
  it "should choose a binder name free in scope and context" (fun () ->
      let taken = Hashtbl.create 4 in
      Hashtbl.replace taken "y" ();
      equal_string ~expected:"a"
        (Synth_scope.fresh taken [] (Term.explicit "a"));
      equal_string ~expected:"z"
        (Synth_scope.fresh taken [ "x" ] (Term.explicit "x"));
      equal_string ~expected:"x1"
        (Synth_scope.fresh taken [ "x"; "z"; "w" ] (Term.explicit "_")))
