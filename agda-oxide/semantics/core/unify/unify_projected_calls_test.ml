let assert_eq, equal_int = Test.(assert_eq, equal_int)

let set, eval, variable, cells, pair, function_of =
  Unify_fixture_test.(set, eval, variable, cells, pair, function_of)

let token st =
  let add name type_ definition =
    Term.add_global st ~name ~type_ ~type_value:(eval st [] type_) definition
  in
  let info =
    {
      Term.parameters = 0;
      indices = 0;
      constructors = [||];
      record = false;
      eta = false;
      projections = [||];
      transport_parameters = [||];
      irrelevant = [||];
      positive = [||];
      defined = true;
    }
  in
  let datatype = add "Token" set (Term.Datatype info) in
  let c =
    add "token" (Term.Def datatype)
      (Term.Constructor
         {
           Term.datatype;
           ordinal = 0;
           parameters = 0;
           fields = 0;
           index_fields = None;
         })
  in
  info.constructors <- [| c |];
  (datatype, c)

let register it =
  it "should verify a forwarded first projection before committing an inverse"
    (fun () ->
      let check eval_mode =
        let st = Term.create ~eval_mode () in
        let data, constructor = token st in
        let make, first, second = pair st ~irrelevant:false in
        let record = Term.Def (Term.constructor_info st make).datatype in
        let body = Term.Body (Term.Var 0) in
        let split =
          Term.Split
            {
              slot = 0;
              data;
              branches = [: Some (0, body) :];
              index_refinements = None;
            }
        in
        let arrow d c = Term.Pi (Term.explicit "_", d, c) in
        let pass =
          function_of st "pass"
            (arrow (Term.Def data) (arrow record record))
            (Term.Bind (Term.Bind split))
        in
        let hole = Term.fresh_meta st in
        let witness = Term.VFlex (hole, []) in
        let source = Term.VCon (make, cells [ variable 1; variable 0 ]) in
        let run index field other =
          let spine =
            Term.EProj (index, field) :: Term.spine_of [ witness; source ]
          in
          Unify.use_injectivity st 2 pass spine hole other
        in
        let try_first () = run 0 first (variable 0) in
        assert_eq ~expected:false (try_first ());
        st.call_inference <- Term.Lossy;
        assert_eq ~expected:false (run 1 second (variable 1));
        assert_eq ~expected:false (run 0 second (variable 0));
        assert_eq ~expected:false (run 0 first (variable 1));
        st.inversion_depth <- st.max_inversion_depth;
        assert_eq ~expected:false (try_first ());
        st.inversion_depth <- 0;
        assert_eq ~expected:false
          (Eval.with_operand_capture st ~quotation:Term.erased ~return:None
             try_first);
        assert_eq ~expected:false (Term.meta_solved st hole);
        assert_eq ~expected:Unify.Fits
          (Unify.trial ~commit:false st (fun () ->
               assert_eq ~expected:true (try_first ())));
        assert_eq ~expected:false (Term.meta_solved st hole);
        assert_eq ~expected:true (try_first ());
        assert_eq
          ~expected:(Term.VCon (constructor, []))
          (Eval.force st witness);
        equal_int ~expected:0 st.inversion_depth;
        assert_eq ~expected:[] st.postponed
      in
      List.iter check
        [ Term.Reference; Term.Cached; Term.Native; Term.Projection ])
