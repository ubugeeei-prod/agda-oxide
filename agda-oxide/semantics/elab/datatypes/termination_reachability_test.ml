let run () =
  Test.describe "termination reachability" @@ fun it ->
  it "should inspect a projected value's arguments before skipping its body"
    (fun () ->
      let check eval_mode keep =
        let core = Term.create ~eval_mode ~max_steps:2048 () in
        core.call_inference <- Term.Lossy;
        let axiom name =
          Term.add_global core ~name ~type_:(Term.Sort (Term.Omega 1))
            ~type_value:(Term.VSort (Term.VOmega 1)) Term.Axiom
        in
        let member = axiom "member" in
        let field = axiom "field" in
        let arg operand_raw = Term.EApp { Term.operand_raw } in
        let receiver =
          if keep then Term.VDef (member, []) else Term.VRigid (0, [])
        in
        let meta = Term.fresh_meta core in
        core.metas.(meta).solution <- Some (Term.VDef (field, [ arg receiver ]));
        let visited = ref false in
        let projection id =
          if id = field then (
            visited := true;
            true)
          else false
        in
        Test.assert_eq
          ~expected:(if keep then [ member ] else [])
          (Termination.clause_members ~projection ~bounded:true core member
             [ (member, (), (), ()) ]
             1 [] (Term.Meta meta));
        Test.require !visited "inspect the field inside the solved value"
      in
      List.iter
        (fun mode ->
          check mode false;
          check mode true)
        [ Term.Reference; Term.Cached; Term.Native; Term.Projection ]);
  it "should restart a spent value scan without losing a later call" (fun () ->
      let core = Term.create ~max_steps:2048 () in
      core.call_inference <- Term.Lossy;
      let identity =
        Term.add_global core ~name:"identity" ~type_:(Term.Sort (Term.Omega 1))
          ~type_value:(Term.VSort (Term.VOmega 1))
          (Term.Function
             {
               tree = Some (Term.Bind (Term.Body (Term.Var 0)));
               constant = None;
               builtin = None;
             })
      in
      let member =
        Term.add_global core ~name:"member" ~type_:(Term.Sort (Term.Omega 1))
          ~type_value:(Term.VSort (Term.VOmega 1)) Term.Axiom
      in
      let binder = Term.explicit "x" in
      let rec tree n =
        if n = 0 then Term.App (Term.Def identity, Term.Var 0)
        else
          let half = tree (n - 1) in
          Term.Pi (binder, half, half)
      in
      let cell value = { Term.operand_raw = value } in
      let wide = Term.VLam (binder, { env = []; body = tree 14 }) in
      let late = Term.VDef (member, []) in
      let members value =
        let m = Term.fresh_meta core in
        (* The outer closure captures an unused group member. Only
         the selected value contributes calls to this application. *)
        let env = [ cell late; cell value ] in
        core.metas.(m).solution <-
          Some (Term.VLam (binder, { env; body = Term.Var 2 }));
        Termination.clause_members ~bounded:true core member
          [ (member, (), (), ()) ]
          1 []
          (Term.App (Term.Meta m, Term.Var 0))
      in
      Test.assert_eq ~expected:[] (members wide);
      Test.assert_eq ~expected:[ member ]
        (members
           (Term.VRigid (0, [ Term.EApp (cell wide); Term.EApp (cell late) ]))));
  it "should find a late call after both retained scans run out" (fun () ->
      let check eval_mode =
        let core = Term.create ~eval_mode ~max_steps:32768 () in
        core.call_inference <- Term.Lossy;
        let member =
          Term.add_global core ~name:"member" ~type_:(Term.Sort (Term.Omega 1))
            ~type_value:(Term.VSort (Term.VOmega 1)) Term.Axiom
        in
        let binder = Term.explicit "x" in
        let rec tree n =
          if n = 0 then Term.Var 0
          else
            let child = tree (n - 1) in
            Term.Pi (binder, child, child)
        in
        let proof = Term.VLam (binder, { env = []; body = tree 17 }) in
        let cell operand_raw = { Term.operand_raw } in
        let members result =
          let m = Term.fresh_meta core in
          let env = [ cell result ] in
          core.metas.(m).solution <-
            Some (Term.VLam (binder, { env; body = Term.Var 1 }));
          Termination.clause_members ~bounded:true core member
            [ (member, (), (), ()) ]
            1 []
            (Term.App (Term.Meta m, Term.Def member))
        in
        Test.assert_eq ~expected:[] (members proof);
        Test.assert_eq ~expected:[ member ]
          (members
             (Term.VRigid (0, Term.spine_of [ proof; Term.VDef (member, []) ])));
        Test.assert_eq ~expected:0 (Term.depth core)
      in
      List.iter check
        [ Term.Reference; Term.Cached; Term.Native; Term.Projection ]);
  it "should inspect the selected proof after a large instance capture"
    (fun () ->
      let check eval_mode keep =
        let core = Term.create ~eval_mode ~max_steps:65_536 () in
        core.call_inference <- Term.Unique;
        let member =
          Term.add_global core ~name:"member" ~type_:(Term.Sort (Term.Omega 1))
            ~type_value:(Term.VSort (Term.VOmega 1)) Term.Axiom
        in
        let binder = Term.explicit "x" in
        let rec evidence depth =
          if depth = 0 then Term.Var 0
          else
            let half = evidence (depth - 1) in
            Term.Pi (binder, half, half)
        in
        let captured = Term.VLam (binder, { env = []; body = evidence 23 }) in
        let cell operand_raw = { Term.operand_raw } in
        let rec shared depth =
          if depth = 0 then Term.VRigid (0, [])
          else
            let child = Term.EApp (cell (shared (depth - 1))) in
            Term.VRigid (0, [ child; child ])
        in
        let late =
          if keep then Term.VDef (member, []) else Term.VRigid (0, [])
        in
        let selected =
          Term.VRigid
            (0, [ Term.EApp (cell (shared 16)); Term.EApp (cell late) ])
        in
        let env = [ cell captured; cell selected ] in
        let m = Term.fresh_meta core in
        core.metas.(m).solution <-
          Some (Term.VLam (binder, { env; body = Term.Var 2 }));
        let call = Term.App (Term.Meta m, Term.Def member) in
        Test.assert_eq
          ~expected:(if keep then [ member ] else [])
          (Termination.clause_members ~bounded:true core member
             [ (member, (), (), ()) ]
             1 [] call);
        Test.assert_eq ~expected:0 core.depth
      in
      List.iter
        (fun mode ->
          check mode false;
          check mode true)
        [ Term.Reference; Term.Cached; Term.Native; Term.Projection ])
