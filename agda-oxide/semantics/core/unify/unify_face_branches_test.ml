let raises, assert_eq = Test.(raises, assert_eq)
let set, set_value, variable = Unify_fixture_test.(set, set_value, variable)

let register it =
  it "should specialize only a decisive endpoint of a saturated face operand"
    (fun () ->
      let st = Term.create ~eval_mode:Term.Native () in
      let add name primitive =
        Term.add_global st ~name ~type_:set ~type_value:set_value
          (Term.Primitive primitive)
      in
      let zero = add "i0" Term.Interval_zero
      and one = add "i1" Term.Interval_one in
      let names = { Term.zero; Term.one; Term.min = -1; Term.max = -1 } in
      let path = add "apply" Term.Path_apply
      and union = add "or" (Term.Partial_union names) in
      let i = variable 0 and j = variable 1 in
      let left =
        Term.VLam
          (Term.explicit "o", { Term.env = []; Term.body = Term.Def zero })
      in
      let right =
        Term.VLam
          (Term.explicit "o", { Term.env = []; Term.body = Term.Def one })
      in
      let point =
        Term.VDef
          (path, Term.spine_of [ set_value; set_value; left; right; j; i ])
      in
      let system =
        Term.VDef
          (union, Term.spine_of [ set_value; i; j; set_value; left; right ])
      in
      let choose v = Unify.face_branch st names 2 [ (0, v) ] in
      assert_eq ~expected:left (choose false point);
      assert_eq ~expected:right (choose true point);
      assert_eq ~expected:right (choose false system);
      assert_eq ~expected:left (choose true system);
      let neg = add "neg" (Term.Interval_negation names) in
      let inverted =
        Term.VDef
          ( union,
            Term.spine_of
              [
                set_value;
                Term.VDef (neg, [ Term.EApp { Term.operand_raw = i } ]);
                i;
                set_value;
                left;
                right;
              ] )
      in
      assert_eq ~expected:left (choose false inverted);
      assert_eq ~expected:right (choose true inverted);
      Eval.with_record_lines st (fun () ->
          Term.charge st 16_384;
          List.iter
            (fun v ->
              let map = [ (0, v) ] in
              let expected =
                Eval.eval st
                  (Unify.face_environment names 2 map)
                  (Eval.quote st 2 inverted)
              in
              let result = Unify.substitute_faces st names 2 map inverted in
              assert_eq
                ~expected:(Eval.apply st expected set_value)
                (Eval.apply st result set_value))
            [ true; false ]);
      assert_eq ~expected:system
        (Unify.face_branch st names 2 [ (1, true) ] system);
      let extra = Eval.apply st point i in
      assert_eq ~expected:extra (choose true extra);
      let blocked =
        Term.VBlocked
          ( union,
            Term.spine_of [ set_value; i; j; set_value; left; right ],
            Term.fresh_meta st )
      in
      assert_eq ~expected:blocked (choose true blocked);
      let maps = [ [ (0, false) ]; [ (0, true) ] ] in
      Unify.compare_faces st names 2 maps point system (fun map a b ->
          let generic value =
            Eval.apply st
              (Unify.substitute_faces st names 2 map value)
              (Term.VDef (Term.erased, []))
          in
          assert_eq ~expected:(generic point) a;
          assert_eq ~expected:(generic system) b);
      st.Term.fuel <- 0;
      raises ~expected:"step budget"
        ~matches:(function
          | Term.Resource_exhausted Term.Steps -> true | _ -> false)
        (fun () -> ignore (choose true point)))
