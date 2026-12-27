let register it =
  let modes = [ Term.Reference; Term.Cached; Term.Projection; Term.Native ] in
  it "should recheck local solutions before skipping a nested record scan"
    (fun () ->
      let check eval_mode =
        let st = Term.create ~eval_mode () in
        st.call_inference <- Term.Unique;
        st.retain_calls <- true;
        let kept = Term.fresh_meta st in
        Term.freeze_meta st kept;
        st.scope.completed_metas <- Term.meta_count st;
        let id =
          Term.add_global st ~name:"builder"
            ~type_:(Term.Sort Term.Level_universe) ~type_value:Term.set_zero
            Term.Axiom
        in
        st.scope.completed_globals <- Term.global_count st;
        let cell operand_raw = { Term.operand_raw } in
        let arg = Term.VFlex (kept, []) in
        let record =
          Term.VCon
            ( 0,
              [
                cell (Term.VCon (0, [ cell arg ]));
                cell (Term.VCall (id, Term.spine_of [ arg ], arg));
              ] )
        in
        let closed ?(block = -1) ?(keep = true) () =
          Metas.Dependencies.closed_record st ~block
            (fun m -> (not keep) || m <> kept)
            record
        in
        Test.assert_eq ~expected:true (closed ());
        Test.assert_eq ~expected:false (closed ~keep:false ());
        Test.assert_eq ~expected:false (closed ~block:0 ());
        let first = Term.fresh_meta st in
        let last = Term.fresh_meta st in
        Unify.set_solution st last Term.set_zero;
        Test.assert_eq ~expected:false (closed ());
        Unify.set_solution st first Term.set_zero;
        Test.assert_eq ~expected:true (closed ());
        st.solution_trail <- Some [];
        Test.assert_eq ~expected:false (closed ());
        st.solution_trail <- None;
        Term.retract st [ (first, None) ] ~count:(Term.meta_count st);
        Test.assert_eq ~expected:false (closed ());
        Unify.set_solution st first Term.set_zero;
        Test.assert_eq ~expected:true (closed ());
        ignore (Term.fresh_meta st);
        Test.assert_eq ~expected:false (closed ())
      in
      List.iter check modes);
  it "should not visit the settled metavariables again" (fun () ->
      let st = Term.create () in
      let count = 6400 in
      for _ = 1 to count do
        Unify.set_solution st (Term.fresh_meta st) Term.set_zero
      done;
      st.scope.completed_metas <- count;
      let steps () =
        let before = st.fuel in
        Test.assert_eq ~expected:true (Instances.Witness.stable_prefix st);
        before - st.fuel
      in
      Test.assert_eq ~expected:100 (steps ());
      Test.assert_eq ~expected:0 (steps ());
      (* Taking back a solution reopens the prefix from there. *)
      let last = count - 1 in
      Term.retract st [ (last, None) ] ~count;
      Test.assert_eq ~expected:false (Instances.Witness.stable_prefix st);
      Unify.set_solution st last Term.set_zero;
      Test.assert_eq ~expected:0 (steps ()));
  it "should check the store before opening methods over a shared structure"
    (fun () ->
      let check eval_mode =
        let st = Term.create ~eval_mode () in
        st.call_inference <- Term.Unique;
        st.retain_calls <- true;
        let id =
          Term.add_global st ~name:"structure"
            ~type_:(Term.Sort Term.Level_universe) ~type_value:Term.set_zero
            Term.Axiom
        in
        let hole = Term.fresh_meta st in
        let cell operand_raw = { Term.operand_raw } in
        let fn =
          cell
            (Term.VLam (Term.explicit "x", { body = Term.Meta hole; env = [] }))
        in
        let parameter = Term.VRigid (0, []) in
        let call =
          cell (Term.VCall (id, Term.spine_of [ parameter ], parameter))
        in
        let fields = List.init 8 (fun _ -> fn) @ [ cell parameter; call ] in
        let closed () =
          Metas.Dependencies.closed_record st ~block:(-1) (( = ) hole)
            (Term.VCon (0, fields))
        in
        st.scope.completed_globals <- Term.global_count st;
        Test.assert_eq ~expected:false (closed ());
        Unify.set_solution st hole Term.set_zero;
        Test.assert_eq ~expected:true (closed ());
        st.scope.completed_globals <- id;
        Test.assert_eq ~expected:false (closed ());
        st.scope.completed_globals <- Term.global_count st;
        st.scope.reading_endpoint <- true;
        Test.assert_eq ~expected:false (closed ());
        st.scope.reading_endpoint <- false;
        Term.retract st [ (hole, None) ] ~count:(Term.meta_count st);
        Test.assert_eq ~expected:false (closed ())
      in
      List.iter check modes);
  it "should separate pending structure arguments from unrelated local holes"
    (fun () ->
      let check eval_mode =
        let st = Term.create ~eval_mode () in
        st.call_inference <- Term.Unique;
        st.retain_calls <- true;
        let id =
          Term.add_global st ~name:"family"
            ~type_:(Term.Sort Term.Level_universe) ~type_value:Term.set_zero
            Term.Axiom
        in
        st.scope.completed_globals <- Term.global_count st;
        let hole = Term.fresh_meta st in
        let pending = Term.VFlex (hole, []) in
        let cell operand_raw = { Term.operand_raw } in
        let parameter = Term.VRigid (0, []) in
        let closed ?(keep = false) argument capture =
          let body = Term.Var 1 and env = [ cell capture ] in
          let fn = cell (Term.VLam (Term.explicit "x", { body; env })) in
          let call =
            cell (Term.VCall (id, Term.spine_of [ argument ], parameter))
          in
          let fields = [ fn; fn; fn; fn; cell parameter; call ] in
          Metas.Dependencies.closed_record st ~block:(-1)
            (fun id -> id = hole && not keep)
            (Term.VCon (0, fields))
        in
        Test.assert_eq ~expected:true (closed parameter parameter);
        Test.assert_eq ~expected:false (closed pending parameter);
        Test.assert_eq ~expected:false (closed parameter pending);
        Term.freeze_meta st hole;
        Test.assert_eq ~expected:true (closed ~keep:true pending pending);
        Test.assert_eq ~expected:false (closed pending pending);
        Test.assert_eq ~expected:true (closed ~keep:true pending pending);
        Test.assert_eq ~expected:false (Term.meta_solved st hole);
        Test.assert_eq ~expected:[] st.postponed
      in
      List.iter check modes);
  it "should finish a large record scan only with enough fuel for every field"
    (fun () ->
      let check eval_mode =
        let st = Term.create ~eval_mode () in
        st.call_inference <- Term.Unique;
        let hole = Term.fresh_meta st in
        let binder = Term.explicit "x" in
        let field body =
          { Term.operand_raw = Term.VLam (binder, { body; env = [] }) }
        in
        let rec duplicate n =
          if n = 0 then Term.Var 0
          else
            let child = duplicate (n - 1) in
            Term.App (child, child)
        in
        let large = field (duplicate 19) in
        let first = [ large; large; large ] in
        let closed fields =
          Metas.Dependencies.closed_record st ~block:(-1) (( = ) hole)
            (Term.VCon (0, fields))
        in
        let all = first @ [ large ] in
        Test.assert_eq ~expected:false (closed first);
        let before = st.fuel in
        Test.assert_eq ~expected:true (closed all);
        let cost = before - st.fuel in
        Test.assert_eq ~expected:true (cost > 32768 && cost <= 524288);
        Test.assert_eq ~expected:false
          (closed (first @ [ field (Term.Meta hole) ]));
        st.fuel <- 1 lsl 20;
        Test.assert_eq ~expected:false (closed all);
        Test.assert_eq ~expected:32768 ((1 lsl 20) - st.fuel)
      in
      List.iter check modes);
  it "should check the scope and captures of each field sharing a body"
    (fun () ->
      let check eval_mode =
        let st = Term.create ~eval_mode () in
        st.call_inference <- Term.Unique;
        let hole = Term.fresh_meta st in
        let cell operand_raw = { Term.operand_raw } in
        let binder = Term.explicit "x" in
        let rec duplicate n =
          if n = 0 then Term.Var 1
          else
            let child = duplicate (n - 1) in
            Term.App (child, child)
        in
        let body = duplicate 14 in
        let field env = cell (Term.VLam (binder, { Term.body; env })) in
        let good = field [ cell (Term.VRigid (0, [])) ] in
        let pending = field [ cell (Term.VFlex (hole, [])) ] in
        let check_last last =
          let record = Term.VCon (0, [ good; good; last ]) in
          Metas.Dependencies.closed_record st ~block:(-1) (( = ) hole) record
        in
        Test.assert_eq ~expected:true (check_last good);
        Test.assert_eq ~expected:false (check_last (field []));
        Test.assert_eq ~expected:false (check_last pending);
        Unify.set_solution st hole Term.set_zero;
        Test.assert_eq ~expected:true (check_last pending);
        Term.retract st [ (hole, None) ] ~count:(Term.meta_count st);
        Test.assert_eq ~expected:false (check_last pending)
      in
      List.iter check modes);
  it "should certify only complete dependency trees of local record fields"
    (fun () ->
      let check eval_mode =
        let st = Term.create ~eval_mode () in
        st.call_inference <- Term.Unique;
        let hole = Term.fresh_meta st in
        let binder = Term.explicit "x" in
        let lambda env body = Term.VLam (binder, { env; body }) in
        let cell operand_raw = { Term.operand_raw } in
        let variable = cell (Term.VRigid (0, [])) in
        let field body = cell (lambda [ variable ] body) in
        let record body = Term.VCon (0, [ field body; field body ]) in
        let closed ?(block = -1) v =
          Metas.Dependencies.closed_record st ~block (( = ) hole) v
        in
        let global body =
          Term.add_global st ~name:"helper"
            ~type_:(Term.Sort Term.Level_universe) ~type_value:Term.set_zero
            (Term.Function
               { tree = Some (Term.Body body); constant = None; builtin = None })
        in
        let helper = global (Term.Meta hole) in
        let dependent = record (Term.Def helper) in
        Test.assert_eq ~expected:true (closed (record (Term.Var 1)));
        Test.assert_eq ~expected:false (closed dependent);
        let captured =
          Term.VCon
            ( 0,
              [
                field (Term.Var 0);
                cell (lambda [ cell (Term.VFlex (hole, [])) ] (Term.Var 1));
              ] )
        in
        Test.assert_eq ~expected:false (closed captured);
        st.scope.completed_metas <- Term.meta_count st;
        Test.assert_eq ~expected:false (closed (record (Term.Var 0)));
        st.scope.completed_metas <- 0;
        st.metas.(hole).solution <- Some (lambda [] (Term.Var 0));
        Test.assert_eq ~expected:true (closed dependent);
        Test.assert_eq ~expected:false (closed ~block:1 dependent);
        st.solution_trail <- Some [];
        Test.assert_eq ~expected:false (closed dependent);
        st.solution_trail <- None;
        (Term.global st helper).sealed <- true;
        Test.assert_eq ~expected:false (closed dependent);
        (Term.global st helper).sealed <- false;
        st.faces <- { Term.no_faces with path = 0 };
        Test.assert_eq ~expected:false (closed dependent);
        st.faces <- Term.no_faces;
        let recursive = Term.global_count st in
        let cycle = global (Term.Def recursive) in
        Test.assert_eq ~expected:false (closed (record (Term.Def cycle)));
        let deep =
          List.fold_left
            (fun t _ -> Term.App (Term.Var 0, t))
            (Term.Var 0) (List.init 257 Fun.id)
        in
        Test.assert_eq ~expected:false (closed (record deep));
        Term.retract st [ (hole, None) ] ~count:(Term.meta_count st);
        Test.assert_eq ~expected:false (closed dependent);
        Test.assert_eq ~expected:0 (Term.depth st);
        let st = Term.create ~eval_mode () in
        st.call_inference <- Term.Unique;
        let older = Term.fresh_meta st in
        Term.keep_meta st older;
        st.scope.completed_metas <- Term.meta_count st;
        let fresh = Term.fresh_meta st in
        let check_alias () =
          Metas.Dependencies.closed_record st ~block:(-1) (( = ) fresh)
            (record (Term.Meta older))
        in
        Test.assert_eq ~expected:false (check_alias ());
        Term.freeze_meta st older;
        Test.assert_eq ~expected:true (check_alias ());
        st.metas.(older).solution <- Some (Term.VFlex (fresh, []));
        Test.assert_eq ~expected:false (check_alias ())
      in
      List.iter check modes)
