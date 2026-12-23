let equal_int, assert_eq = Test.(equal_int, assert_eq)
let set, set_value, variable = Unify_fixture_test.(set, set_value, variable)

let register it =
  it "should roll back a reflected path if either endpoint disagrees" (fun () ->
      let st = Term.create () in
      let add name definition =
        Term.add_global st ~name ~type_:set ~type_value:set_value definition
      in
      let zero = add "i0" (Term.Primitive Term.Interval_zero) in
      let one = add "i1" (Term.Primitive Term.Interval_one) in
      let endpoints = { Term.zero; Term.one; Term.min = -1; Term.max = -1 } in
      let neg = add "neg" (Term.Primitive (Term.Interval_negation endpoints)) in
      let path_elim = add "apply" (Term.Primitive Term.Path_apply) in
      st.Term.faces <-
        {
          st.faces with
          Term.endpoints;
          Term.path = add "PathP" Term.Axiom;
          Term.path_elim;
        };
      let x = variable 0 and y = variable 1 in
      let p = variable 2 and i = variable 3 in
      let family =
        Term.VLam
          ( Term.explicit "_",
            { Term.env = []; Term.body = Term.Def (add "A" Term.Axiom) } )
      in
      let at left right path point =
        [ Term.zero_level; family; left; right; path; point ]
      in
      let rhs = Eval.apply_global st path_elim (at x y p i) in
      let reversed = Eval.apply_global st neg [ i ] in
      let meta = Term.fresh_meta st in
      let hole = Term.VFlex (meta, Term.spine_of [ x; y; p ]) in
      (* Solving ?q (~ i) = p i requires ?q to start at y and end at x. *)
      let solve ?(level = 4) ?(target = rhs) left right =
        Unify.assign_path st level
          (Term.spine_of (at left right hole reversed))
          target
      in
      let reject left right =
        assert_eq ~expected:false (solve left right);
        assert_eq ~expected:false (Term.meta_solved st meta);
        equal_int ~expected:0 st.solved;
        assert_eq ~expected:[] (Term.postponed st)
      in
      reject x x;
      reject y y;
      assert_eq ~expected:false (solve ~level:6 x y);
      let escaping = Eval.apply_global st path_elim (at x y p (variable 4)) in
      assert_eq ~expected:false (solve ~level:6 ~target:escaping y x);
      assert_eq ~expected:false (Term.meta_solved st meta);
      assert_eq ~expected:Unify.Fits
        (Unify.trial ~commit:false st (fun () ->
             assert_eq ~expected:true (solve ~level:6 y x)));
      assert_eq ~expected:false (Term.meta_solved st meta);
      assert_eq ~expected:true (solve y x);
      let solution = Eval.force st hole in
      assert_eq ~expected:y (Eval.apply st solution (Term.VDef (zero, [])));
      assert_eq ~expected:x (Eval.apply st solution (Term.VDef (one, []))))
