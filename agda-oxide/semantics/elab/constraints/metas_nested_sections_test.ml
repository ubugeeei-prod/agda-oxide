let register it =
  it "should infer a nested section only with evidence for both levels"
    (fun () ->
      let core = Term.create () in
      core.call_inference <- Term.Unique;
      let outer = Term.fresh_meta core in
      let inner = Term.fresh_meta core in
      let app operand_raw = Term.EApp { Term.operand_raw } in
      let var i = Term.VRigid (i, []) in
      let parent x = Term.VFlex (outer, [ app x; app (var 1); app (var 0) ]) in
      let child x y =
        Term.VFlex (inner, [ app y; app x; app (var 1); app (var 0) ])
      in
      let fn =
        Term.VLam (Term.explicit "x", { Term.env = []; body = Term.Var 0 })
      in
      let upper = Term.VLevel (0, [ (var 0, 0); (var 1, 0) ]) in
      let eq level left right =
        {
          Term.level;
          left;
          right;
          origin = 0;
          inversion = 0;
          arguments = 0;
          guarded = false;
        }
      in
      let join =
        eq 4
          (Term.VLevel
             (0, [ (var 0, 0); (child (var 2) (var 3), 0); (var 1, 0) ]))
          (parent (var 2))
      in
      let precise = eq 3 (child fn (var 2)) (var 0) in
      let total = eq 2 (parent fn) upper in
      let check expected evidence =
        core.postponed <- join :: evidence;
        Test.assert_eq ~expected
          (Metas.try_level_equation ~complete:true core 0 join);
        Test.assert_eq ~expected (Term.meta_solved core inner);
        Test.assert_eq ~expected (Term.meta_solved core outer)
      in
      check false [ precise ];
      check false [ total ];
      check false [ precise; { total with guarded = true } ];
      check false [ precise; { total with level = 3 } ];
      check false [ { precise with level = 2 }; total ];
      check false
        [
          precise;
          {
            total with
            left = Term.VFlex (outer, [ app (var 1); app fn; app (var 0) ]);
          };
        ];
      check false [ precise; { total with right = var 0 } ];
      check false [ { precise with right = var 2 }; total ];
      check false [ { precise with left = child (var 1) (var 2) }; total ];
      check true [ precise; total ])
