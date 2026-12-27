let run () =
  Test.describe "members of a termination group" @@ fun it ->
  it "should check a local forwarder and its inputs after the instance scan"
    (fun () ->
      let check eval_mode =
        let core = Term.create ~eval_mode ~max_depth:16 () in
        core.call_inference <- Term.Unique;
        let add name definition =
          Term.add_global core ~name ~type_:(Term.Sort (Term.Omega 1))
            ~type_value:(Term.VSort (Term.VOmega 1)) definition
        in
        let earlier = add "earlier" Term.Axiom in
        let boundary = Term.global_count core in
        core.scope.completed_globals <- boundary;
        let forward target =
          let body = Term.App (Term.Def target, Term.Var 0) in
          let tree = Some (Term.Bind (Term.Body body)) in
          Term.Function { tree; constant = None; builtin = None }
        in
        let copy = add "copy" (forward earlier) in
        let later = add "later" Term.Axiom in
        let member = add "member" Term.Axiom in
        (Term.global core later).definition <- forward member;
        let binder = Term.explicit "x" in
        let cell operand_raw = { Term.operand_raw } in
        let rec evidence n =
          if n = 0 then Term.Var 0
          else
            let half = evidence (n - 1) in
            Term.Pi (binder, half, half)
        in
        let field body = cell (Term.VLam (binder, { env = []; body })) in
        let captured = field (evidence 23) in
        let simple = field (Term.Var 0) in
        let rec nest n value =
          if n = 0 then value
          else nest (n - 1) (cell (Term.VCon (0, [ value ])))
        in
        let members depth id argument =
          let last = field (Term.App (Term.Def id, argument)) in
          let record =
            Term.VCon (0, [ simple; simple; simple; simple; nest depth last ])
          in
          let env = [ captured; cell record ] in
          let m = Term.fresh_meta core in
          core.metas.(m).solution <-
            Some (Term.VLam (binder, { env; body = Term.Var 2 }));
          Termination.clause_members ~bounded:true core boundary
            [ (member, (), (), ()) ]
            1 []
            (Term.App (Term.Meta m, Term.Var 0))
        in
        Test.assert_eq ~expected:[ member ] (members 0 copy (Term.Def member));
        Test.assert_eq ~expected:[ member ] (members 0 later (Term.Var 0));
        Test.assert_eq ~expected:[] (members 32 copy (Term.Var 0));
        Test.assert_eq ~expected:0 core.depth
      in
      List.iter check
        [ Term.Reference; Term.Cached; Term.Native; Term.Projection ]);
  it
    "should inspect the last field of an instance after spending the clause \
     scan" (fun () ->
      let check eval_mode =
        let core = Term.create ~eval_mode () in
        core.call_inference <- Term.Unique;
        let member =
          Term.add_global core ~name:"member" ~type_:(Term.Sort (Term.Omega 1))
            ~type_value:(Term.VSort (Term.VOmega 1)) Term.Axiom
        in
        let binder = Term.explicit "x" in
        let cell operand_raw = { Term.operand_raw } in
        let rec evidence n =
          if n = 0 then Term.Var 0
          else
            let half = evidence (n - 1) in
            Term.Pi (binder, half, half)
        in
        let field body = cell (Term.VLam (binder, { env = []; body })) in
        let captured = field (evidence 23) in
        let earlier = field (Term.Var 0) in
        let hole = Term.fresh_meta core in
        let members last =
          let record =
            Term.VCon (0, [ earlier; earlier; earlier; earlier; last ])
          in
          (* Discard both the oversized capture and the recursive argument.
             Only the selected record should contribute group members. *)
          let env = [ captured; cell record ] in
          let m = Term.fresh_meta core in
          core.metas.(m).solution <-
            Some (Term.VLam (binder, { env; body = Term.Var 2 }));
          Termination.clause_members ~bounded:true core member
            [ (member, (), (), ()) ]
            0 []
            (Term.App (Term.Meta m, Term.Def member))
        in
        Test.assert_eq ~expected:[] (members earlier);
        Test.assert_eq ~expected:[ member ] (members (field (Term.Def member)));
        let argument = Term.EApp (cell (Term.VDef (member, []))) in
        Test.assert_eq ~expected:[ member ]
          (members (cell (Term.VFlex (hole, [ argument ]))));
        Test.assert_eq ~expected:0 core.depth
      in
      List.iter check
        [ Term.Reference; Term.Cached; Term.Native; Term.Projection ]);
  it "should read a completed solution again on a nonvariable argument"
    (fun () ->
      let core = Term.create () in
      core.faces <- { core.faces with path = Term.erased };
      let member =
        Term.add_global core ~name:"member" ~type_:(Term.Sort (Term.Omega 1))
          ~type_value:(Term.VSort (Term.VOmega 1)) Term.Axiom
      in
      let solve body =
        let m = Term.fresh_meta core in
        core.metas.(m).solution <-
          Some (Term.VLam (Term.explicit "x", { env = []; body }));
        m
      in
      let call m x = Term.App (Term.Meta m, x) in
      let members m other =
        let earlier = call m (Term.Var 0) in
        Termination.clause_members core member
          [ (member, (), (), ()) ]
          1 []
          (Term.App (earlier, other))
      in
      let constant = solve (Term.Def Term.erased) in
      let identity = solve (Term.Var 0) in
      let later = solve (Term.Def member) in
      Test.assert_eq ~expected:[]
        (members constant (call constant (Term.Def member)));
      Test.assert_eq ~expected:[ member ]
        (members identity (call identity (Term.Def member)));
      Test.assert_eq ~expected:[ member ]
        (members constant (call later (Term.Var 0))));
  it "should retain complete solved calls when a shared probe runs out"
    (fun () ->
      let core = Term.create () in
      core.call_inference <- Term.Lossy;
      let member =
        Term.add_global core ~name:"member" ~type_:(Term.Sort (Term.Omega 1))
          ~type_value:(Term.VSort (Term.VOmega 1)) Term.Axiom
      in
      let rec tree depth =
        if depth = 0 then Term.Var 0
        else
          let half = tree (depth - 1) in
          Term.App (half, half)
      in
      let prefix = tree 15 in
      let m = Term.fresh_meta core in
      let call = Term.App (Term.Meta m, Term.Def member) in
      let members body =
        core.metas.(m).solution <-
          Some (Term.VLam (Term.explicit "arg", { env = []; body }));
        Termination.clause_members ~bounded:true core member
          [ (member, (), (), ()) ]
          1 []
          (Term.App (prefix, call))
      in
      let fresh = Term.meta_count core in
      Test.assert_eq ~expected:[] (members (Term.Def Term.erased));
      Test.assert_eq ~expected:[ member ] (members (Term.Var 0));
      Test.assert_eq ~expected:[ member ] (members (Term.Def member));
      core.call_inference <- Term.Unique;
      Test.assert_eq ~expected:[] (members (Term.Def Term.erased));
      Test.assert_eq ~expected:[ member ] (members (Term.Var 0));
      Test.assert_eq ~expected:[ member ] (members (Term.Def member));
      Test.assert_eq ~expected:fresh (Term.meta_count core));
  it "should inspect a solved function after the retained syntax scan runs out"
    (fun () ->
      let core = Term.create ~max_steps:256 () in
      core.call_inference <- Term.Lossy;
      let member =
        Term.add_global core ~name:"member" ~type_:(Term.Sort (Term.Omega 1))
          ~type_value:(Term.VSort (Term.VOmega 1)) Term.Axiom
      in
      let rec tree n =
        if n = 0 then Term.Var 0
        else
          let child = tree (n - 1) in
          Term.App (child, child)
      in
      let binder = Term.explicit "x" in
      let m = Term.fresh_meta core in
      let body = Term.Lam (binder, tree 12) in
      core.metas.(m).solution <- Some (Term.VLam (binder, { env = []; body }));
      let ignored = Term.App (Term.Meta m, Term.Def member) in
      let clause = Term.App (tree 15, ignored) in
      let members t =
        Termination.clause_members ~bounded:true core member
          [ (member, (), (), ()) ]
          1 [] t
      in
      Test.assert_eq ~expected:[] (members clause);
      Test.assert_eq ~expected:[ member ]
        (members (Term.App (clause, Term.Def member))));
  it "should find a member behind a solution that is too large to read back"
    (fun () ->
      let core = Term.create () in
      core.call_inference <- Term.Unique;
      let add name =
        Term.add_global core ~name ~type_:(Term.Sort (Term.Omega 1))
          ~type_value:(Term.VSort (Term.VOmega 1)) Term.Axiom
      in
      let member = add "member" in
      let later = add "later" in
      (* Its [2 ^ depth] leaves share [depth] nodes. *)
      let rec proof depth =
        if depth = 0 then Term.VRigid (0, [])
        else
          let half = { Term.operand_raw = proof (depth - 1) } in
          Term.VCon (0, [ half; half ])
      in
      let env =
        List.map
          (fun operand_raw -> { Term.operand_raw })
          [ Term.VRigid (0, []); proof 60 ]
      in
      let m = Term.fresh_meta core in
      let members leaf =
        let body = Term.App (Term.App (Term.Var 1, leaf), Term.Var 2) in
        core.metas.(m).solution <-
          Some (Term.VLam (Term.explicit "x", { env; body }));
        Termination.clause_members ~bounded:true core member
          [ (member, (), (), ()) ]
          1 []
          (Term.App (Term.Meta m, Term.Var 0))
      in
      Test.assert_eq ~expected:[ member ] (members (Term.Def member));
      Test.assert_eq ~expected:[] (members (Term.Def later));
      (* A later definition can call the member. *)
      (Term.global core later).definition <-
        Term.Function
          {
            tree = Some (Term.Body (Term.Def member));
            constant = None;
            builtin = None;
          };
      Test.assert_eq ~expected:[ member ] (members (Term.Def later));
      Test.assert_eq ~expected:0 core.depth);
  it "should inspect an instance solution after a large captured environment"
    (fun () ->
      let core = Term.create ~max_steps:70_000 () in
      core.call_inference <- Term.Unique;
      let member =
        Term.add_global core ~name:"member" ~type_:(Term.Sort (Term.Omega 1))
          ~type_value:(Term.VSort (Term.VOmega 1)) Term.Axiom
      in
      let binder = Term.explicit "x" in
      let rec evidence depth =
        if depth = 0 then Term.Def Term.level_type
        else
          let half = evidence (depth - 1) in
          Term.Pi (binder, half, half)
      in
      let captured = Term.VLam (binder, { env = []; body = evidence 23 }) in
      let env = [ { Term.operand_raw = captured } ] in
      let m = Term.fresh_meta core in
      core.metas.(m).solution <-
        Some (Term.VLam (binder, { env; body = Term.Var 0 }));
      let call = Term.App (Term.Meta m, Term.Def member) in
      Test.assert_eq ~expected:[ member ]
        (Termination.clause_members ~bounded:true core member
           [ (member, (), (), ()) ]
           0 [] call));
  it "should inspect later instance arguments after an oversized capture"
    (fun () ->
      let check eval_mode =
        let core = Term.create ~eval_mode ~max_depth:16 ~max_steps:70_000 () in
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
        let solved value =
          let id = Term.fresh_meta core in
          core.metas.(id).solution <- Some value;
          Term.Meta id
        in
        let env =
          [
            {
              Term.operand_raw =
                Term.VLam (binder, { env = []; body = evidence 23 });
            };
          ]
        in
        let first = solved (Term.VLam (binder, { env; body = Term.Var 0 })) in
        let rec nest depth =
          if depth = 0 then Term.VRigid (0, [])
          else Term.VCon (0, [ { Term.operand_raw = nest (depth - 1) } ])
        in
        let second = solved (nest 32) in
        let last = solved (Term.VDef (member, [])) in
        let body = Term.App (Term.App (Term.Var 0, first), second) in
        Test.assert_eq ~expected:[ member ]
          (Termination.clause_members ~bounded:true core member
             [ (member, (), (), ()) ]
             1 []
             (Term.App (body, last)));
        Test.assert_eq ~expected:0 core.depth
      in
      List.iter check
        [ Term.Reference; Term.Cached; Term.Native; Term.Projection ]);
  it "should keep the reserve for the arguments after an interrupted one"
    (fun () ->
      let core = Term.create ~max_depth:16 ~max_steps:200_000 () in
      core.call_inference <- Term.Lossy;
      let member =
        Term.add_global core ~name:"member" ~type_:(Term.Sort (Term.Omega 1))
          ~type_value:(Term.VSort (Term.VOmega 1)) Term.Axiom
      in
      let binder = Term.explicit "x" in
      let solved value =
        let id = Term.fresh_meta core in
        core.metas.(id).solution <- Some value;
        Term.Meta id
      in
      let rec evidence depth =
        if depth = 0 then Term.Var 0
        else
          let half = evidence (depth - 1) in
          Term.Pi (binder, half, half)
      in
      let captured =
        solved (Term.VLam (binder, { env = []; body = evidence 23 }))
      in
      let ignore_both =
        solved
          (Term.VLam
             ( binder,
               {
                 env = [];
                 body =
                   Term.Lam (binder, Term.Lam (binder, Term.Def Term.level_type));
               } ))
      in
      (* The member stops the scan of the syntax before it is spent. The value
         keeps a capture that no scan can finish and that quotation drops. *)
      let interrupted =
        Term.App (Term.App (ignore_both, Term.Def member), captured)
      in
      (* The reserve covers this value. Its quotation exceeds the depth. *)
      let rec nest depth =
        if depth = 0 then Term.VRigid (0, [])
        else Term.VCon (0, [ { Term.operand_raw = nest (depth - 1) } ])
      in
      let later = solved (nest 32) in
      let last = solved (Term.VDef (member, [])) in
      let members term =
        Termination.clause_members ~bounded:true core member
          [ (member, (), (), ()) ]
          1 [] term
      in
      let body = Term.App (Term.App (Term.Var 0, interrupted), later) in
      Test.assert_eq ~expected:[] (members body);
      Test.assert_eq ~expected:[ member ] (members (Term.App (body, last)));
      Test.assert_eq ~expected:0 core.depth)
