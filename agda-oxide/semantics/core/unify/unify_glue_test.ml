let require, equal_int, assert_eq = Test.(require, equal_int, assert_eq)

let set, set_value, variable, interval =
  Unify_fixture_test.(set, set_value, variable, interval)

let register it =
  it "should inspect Glue lambdas once and still replay evidence on a face"
    (fun () ->
      let check eval_mode =
        let st = Term.create ~eval_mode () in
        let zero, one, _, _, _ = interval st in
        let names =
          {
            Term.interval = -1;
            Term.endpoints = st.Term.faces.endpoints;
            Term.negation = -1;
          }
        in
        let kit =
          {
            Term.equiv_fun = -1;
            Term.fst = -1;
            Term.snd = -1;
            Term.proof = -1;
            centre = -1;
            uniform_paths = Some (-1);
          }
        in
        let glue =
          Term.add_global st ~name:"Glue" ~type_:set ~type_value:set_value
            (Term.Primitive (Term.Kan (Term.Glue_type kit, names)))
        in
        let proof = { (Term.explicit "o") with Term.irrelevant = true } in
        let constant value =
          Term.VLam
            ( proof,
              {
                Term.body = Term.Var 1;
                Term.env = [ { Term.operand_raw = value } ];
              } )
        in
        let argument face side equiv =
          let args =
            [ Term.zero_level; Term.zero_level; set_value; face; side; equiv ]
          in
          [
            Term.EApp
              { Term.operand_raw = Term.VDef (glue, Term.spine_of args) };
          ]
        in
        let inspect mode l r =
          let before = Term.remaining_steps st in
          require (Unify.compare_partial_spine st mode 1 l r) "Glue comparison";
          before - Term.remaining_steps st
        in
        let on_face value =
          argument one (constant set_value) (constant value)
        in
        let token () =
          on_face (Term.VDef (Sys.opaque_identity Term.erased, []))
        in
        let left = token () and right = token () in
        let once = inspect Read left right in
        equal_int ~expected:once (inspect Solve left right);
        let meta = Term.fresh_meta st in
        Term.mark_irrelevant_goal st meta;
        let x = variable 0 in
        let hole = Term.VFlex (meta, [ Term.EApp { Term.operand_raw = x } ]) in
        let witness value =
          on_face
            (Term.VDef (Term.erased, [ Term.EApp { Term.operand_raw = value } ]))
        in
        ignore (inspect Read (witness hole) (witness x));
        assert_eq ~expected:false (Term.meta_solved st meta);
        ignore (inspect Solve (witness hole) (witness x));
        assert_eq ~expected:x (Eval.force st hole);
        (* An empty face cannot determine the body of a missing function.
           Compare that argument whole in solving mode. *)
        let missing = Term.fresh_meta st in
        let side = Term.VFlex (missing, []) in
        let constant_side =
          Term.VLam (proof, { Term.env = []; Term.body = set })
        in
        let empty side = argument zero side constant_side in
        ignore (inspect Solve (empty side) (empty constant_side));
        assert_eq ~expected:true (Term.meta_solved st missing);
        assert_eq ~expected:[] (Term.postponed st)
      in
      List.iter check
        [ Term.Reference; Term.Projection; Term.Cached; Term.Native ])
