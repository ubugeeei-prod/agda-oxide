let assert_eq = Test.assert_eq

let register it =
  let set = Unify_fixture_test.set in
  let x = Term.explicit "x" in
  let apply = List.fold_left (fun fn argument -> Term.App (fn, argument)) in
  let complete st = st.Term.scope.completed_globals <- Term.global_count st in
  (* A datatype with parameters in [Set], and one constructor whose type
     after the parameters is [body datatype]. *)
  let family st name parameters body =
    let info =
      {
        Term.parameters;
        Term.indices = 0;
        Term.constructors = [||];
        Term.record = false;
        Term.eta = false;
        Term.projections = [||];
        Term.transport_parameters = [||];
        Term.irrelevant = [||];
        Term.positive = [||];
        Term.defined = true;
      }
    in
    let rec close count body =
      if count = 0 then body else Term.Pi (x, set, close (count - 1) body)
    in
    let add name type_ definition =
      Term.add_global st ~name ~type_
        ~type_value:(Unify_fixture_test.eval st [] type_)
        definition
    in
    let datatype = add name (close parameters set) (Term.Datatype info) in
    let constructor =
      add (name ^ "-of")
        (close parameters (body datatype))
        (Term.Constructor
           {
             Term.datatype;
             Term.ordinal = 0;
             Term.parameters;
             Term.fields = 1;
             Term.index_fields = None;
           })
    in
    info.Term.constructors <- [| constructor |];
    datatype
  in
  let unused = Unify.FamilyParameters.unused in
  it "should ignore a parameter that no constructor mentions" (fun () ->
      let st = Term.create () in
      (* The second of two parameters is the type of the field. *)
      let own id = Term.Def id in
      let holds id =
        Term.Pi (x, Term.Var 0, apply (own id) [ Term.Var 2; Term.Var 1 ])
      in
      let direct = family st "Direct" 2 holds in
      assert_eq ~expected:0 (unused st direct);
      complete st;
      assert_eq ~expected:1 (unused st direct);
      assert_eq ~expected:1 (unused st direct);
      (* Passed on to the ignored parameter, and to the used one. *)
      let nested first second id =
        Term.Pi
          ( x,
            apply (Term.Def direct) [ first; second ],
            apply (own id) [ Term.Var 2; Term.Var 1 ] )
      in
      let ignored = family st "Ignored" 2 (nested (Term.Var 1) (Term.Var 0)) in
      let swapped = family st "Swapped" 2 (nested (Term.Var 0) (Term.Var 1)) in
      complete st;
      assert_eq ~expected:1 (unused st ignored);
      assert_eq ~expected:2 (unused st swapped));
  it "should count a recursive field unless it keeps the parameter in place"
    (fun () ->
      let st = Term.create () in
      let recursive first second id =
        Term.Pi
          ( x,
            apply (Term.Def id) [ first; second ],
            apply (Term.Def id) [ Term.Var 2; Term.Var 1 ] )
      in
      let kept = family st "Kept" 2 (recursive (Term.Var 1) (Term.Var 0)) in
      let moved = family st "Moved" 2 (recursive (Term.Var 0) (Term.Var 1)) in
      complete st;
      assert_eq ~expected:3 (unused st kept);
      assert_eq ~expected:0 (unused st moved))
