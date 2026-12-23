let register it =
  it "should compare the quantities and types of every local erasure dependency"
    (fun () ->
      let core = Term.create () in
      let set = Term.VSort (Term.VUniverse Term.zero_level) in
      let bind ctx erased ty =
        let x = Term.explicit "x" in
        Context.bind core ctx "x" { x with erased } ty
      in
      let pair erased ty = bind (bind (Context.empty ()) erased ty) false set in
      let outer = pair false set in
      let matches = Metas.ErasureVisits.same_scope outer in
      Test.assert_eq ~expected:true (matches (pair false set) 0);
      Test.assert_eq ~expected:false (matches (pair true set) 0);
      Test.assert_eq ~expected:true (matches (pair true set) 1);
      Test.assert_eq ~expected:false
        (matches (pair false (Term.VSort Term.VLevel_universe)) 0);
      Test.assert_eq ~expected:false (matches (bind outer false set) max_int));
  it "should share costly erasure openings only for the same closure and level"
    (fun () ->
      let check eval_mode =
        let core = Term.create ~eval_mode ~max_steps:65536 () in
        let set = Term.Sort (Term.Universe (Term.Def Term.level_zero)) in
        let type_ = Term.Pi (Term.explicit "x", set, set) in
        let identity =
          Term.add_global core ~name:"id" ~type_
            ~type_value:(Eval.eval core [] type_)
            (Term.Function
               {
                 tree = Some (Term.Bind (Term.Body (Term.Var 0)));
                 constant = None;
                 builtin = None;
               })
        in
        let rec deep = function
          | 0 -> Term.Var 0
          | n -> Term.App (Term.Def identity, deep (n - 1))
        in
        let table = ref [||] in
        let open_at level closure =
          let before = Term.remaining_steps core in
          let value = Metas.ErasureVisits.open_body core table level closure in
          Test.assert_eq ~expected:(Term.VRigid (level, [])) value;
          before - Term.remaining_steps core
        in
        let closure () : Term.closure = { env = []; body = deep 300 } in
        let small : Term.closure = { env = []; body = deep 3 } in
        let small_table = ref [||] in
        ignore (Metas.ErasureVisits.open_body core small_table 1 small);
        Test.assert_eq ~expected:0 (Array.length !small_table);
        ignore
          (Metas.ErasureVisits.open_body ~sharing:true core small_table 1 small);
        Test.require
          (Array.length !small_table > 0)
          "did not share a short opening";
        let first = closure () in
        Test.assert_eq ~expected:true (open_at 1 first >= 256);
        Test.assert_eq ~expected:1 (open_at 1 first);
        Test.assert_eq ~expected:true (open_at 257 first >= 256);
        Test.assert_eq ~expected:true (open_at 1 (closure ()) >= 256);
        Test.assert_eq ~expected:1 (open_at 1 first)
      in
      List.iter check
        [ Term.Reference; Term.Cached; Term.Native; Term.Projection ]);
  it "should distinguish the captured variables of reopened erasure bodies"
    (fun () ->
      let check eval_mode =
        let core = Term.create ~eval_mode () in
        let table = ref [||] in
        let set = Term.Sort (Term.Universe (Term.Def Term.level_zero)) in
        let type_ = Term.Pi (Term.explicit "x", set, set) in
        let identity =
          Term.add_global core ~name:"id" ~type_
            ~type_value:(Eval.eval core [] type_)
            (Term.Function
               {
                 tree = Some (Term.Bind (Term.Body (Term.Var 0)));
                 constant = None;
                 builtin = None;
               })
        in
        let body = Term.App (Term.Def identity, Term.Var 1) in
        let[@inline never] read level slot =
          let env = [ { Term.operand_raw = Term.VRigid (slot, []) } ] in
          let closure : Term.closure = { env; body } in
          let result =
            Metas.ErasureVisits.open_body ~sharing:true core table level closure
          in
          Test.assert_eq ~expected:(Term.VRigid (slot, [])) result;
          result
        in
        let first = read 2 0 in
        Test.require (first == read 2 0) "lost a shared opening";
        ignore (read 2 1);
        Test.require (first != read 3 0) "shared at another depth";
        Test.equal_int ~expected:0 (Term.depth core)
      in
      List.iter check
        [ Term.Reference; Term.Cached; Term.Native; Term.Projection ])
