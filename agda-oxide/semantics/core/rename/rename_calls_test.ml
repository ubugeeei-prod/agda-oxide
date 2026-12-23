let assert_eq = Test.assert_eq
let variable, spine = Rename_fixture_test.(variable, spine)

let register it =
  it "should keep only completed wide calls whose arguments fit the inverse"
    (fun () ->
      let check eval_mode width =
        let st = Term.create ~eval_mode () in
        st.call_inference <- Term.Unique;
        st.retain_calls <- true;
        let set = Term.Sort (Term.Universe (Term.Def Term.level_zero)) in
        let rec bind n type_ tree =
          if n = 0 then
            Term.add_global st ~name:"last" ~type_
              ~type_value:(Eval.eval st [] type_)
              (Term.Function
                 { Term.tree = Some tree; constant = None; builtin = None })
          else
            bind (n - 1)
              (Term.Pi (Term.explicit "x", set, type_))
              (Term.Bind tree)
        in
        let id = bind width set (Term.Body (Term.Var 0)) in
        let target = Term.fresh_meta st in
        let x = variable 1 in
        let rest = List.init (width - 1) (fun _ -> x) in
        let copy first =
          let value = Term.VCall (id, spine (first :: rest), x) in
          Rename.rename st target 1 2 [ (1, 0) ] value
        in
        let result = Term.Var 0 in
        assert_eq ~expected:result (copy x);
        st.scope.completed_globals <- Term.global_count st;
        let expected =
          if width = 4 || width = 33 then result
          else
            List.fold_left
              (fun f _ -> Term.App (f, result))
              (Term.Def id) (x :: rest)
        in
        assert_eq ~expected (copy x);
        assert_eq ~expected:result (copy (variable 0));
        assert_eq ~expected:result (copy (Term.VFlex (target, [])));
        st.scope.reading_endpoint <- true;
        assert_eq ~expected:result (copy x);
        assert_eq ~expected:0 st.depth
      in
      List.iter
        (fun mode -> List.iter (check mode) [ 4; 5; 32; 33 ])
        [ Term.Reference; Term.Cached; Term.Native; Term.Projection ])
