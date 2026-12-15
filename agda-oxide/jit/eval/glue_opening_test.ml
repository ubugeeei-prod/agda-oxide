let describe, assert_eq, fail = Test.(describe, assert_eq, fail)

module Opening = Eval_jit.Glue_opening

let cell, lam, measure, fixture = Glue_fixture_test.(cell, lam, measure, opening)

let prepare st left right =
  match Opening.observe st ~left ~opened:right ~right with
  | This plan -> plan
  | Null -> fail "expected a Glue opening"

let compare st p left right fresh fuel depth =
  let expected =
    measure st fuel depth (fun () -> Eval.instantiate st left fresh)
  in
  let actual =
    measure st fuel depth (fun () ->
        match Opening.run p st ~left ~right ~fresh with
        | This x -> x
        | Null -> fail "unexpected exit")
  in
  assert_eq ~expected actual

let () =
  describe "Glue path openings" @@ fun it ->
  it "should open the live path with the two projections in order" (fun () ->
      List.iter
        (fun result ->
          let st, left, right, _, _, _ = fixture ~result () in
          let plan = prepare st left right in
          compare st plan left right (Term.VRigid (15, [])) 100 0;
          let env =
            match left.env with
            | fn :: _ :: tail -> fn :: cell (Term.VRigid (7, [])) :: tail
            | _ -> assert false
          in
          compare st plan { left with env } right (Term.VRigid (8, [])) 100 0)
        [ 0; 1; 2 ]);
  it "should project the current image after the path changes" (fun () ->
      let st, left, right, fresh, _, _ = fixture () in
      let plan = prepare st left right in
      let fn = Eval.eval st [] (lam (Term.Proj (Term.Var 0, 0, 0))) in
      let value = Term.VCon (0, [ cell (Term.VRigid (42, [])) ]) in
      let path = Eval.eval st [ cell value ] (lam (Term.Var 1)) in
      let left = { left with env = [ cell fn; cell path; cell fn ] } in
      compare st plan left right fresh 100 0;
      match Opening.run plan st ~left ~right ~fresh with
      | This (Term.VRigid (42, [])) -> ()
      | _ -> fail "reused the observed image");
  it "should preserve resource failures at each depth and step" (fun () ->
      let st, left, right, fresh, _, _ = fixture () in
      let plan = prepare st left right in
      let stuck =
        match left.env with
        | fn :: _ :: tail ->
            { left with env = fn :: cell (Term.VRigid (7, [])) :: tail }
        | _ -> assert false
      in
      for fuel = 0 to 12 do
        for free = 0 to 9 do
          compare st plan left right fresh fuel (st.max_depth - free);
          compare st plan stuck right fresh fuel (st.max_depth - free)
        done
      done);
  it "should reject changed evidence without charging the caller" (fun () ->
      let st, left, right, fresh, m, f = fixture () in
      let plan = prepare st left right in
      let decline st left right fresh =
        let expected = (st.Term.fuel, st.depth) in
        (match Opening.run plan st ~left ~right ~fresh with
        | Null -> ()
        | This _ -> fail "accepted a changed guard");
        assert_eq ~expected (st.fuel, st.depth)
      in
      decline st left fresh fresh;
      decline st left right (Term.VDef (Term.erased, []));
      decline st { left with env = [] } right fresh;
      decline st { left with body = Term.Var 0 } right fresh;
      decline st
        {
          left with
          env = cell (Eval.eval st [] (lam (Term.Var 1))) :: List.tl left.env;
        }
        right fresh;
      decline { st with evaluation = Term.Uncached } left right fresh;
      decline { st with demand_depth = 1 } left right fresh;
      decline
        { st with faces = { st.faces with path_elim = -1 } }
        left right fresh;
      decline { st with solved = st.solved + 1 } left right fresh;
      decline { st with meta_count = m } left right fresh;
      let solution = st.metas.(m).solution in
      st.metas.(m).solution <- None;
      decline st left right fresh;
      st.metas.(m).solution <-
        Some (Eval.eval st [] (lam (lam (lam (lam (Term.Var 1))))));
      decline st left right fresh;
      st.metas.(m).solution <- solution;
      f.tree <- Some (Term.Bind (Term.Body (Term.Var 0)));
      decline st left right fresh;
      f.tree <- None;
      decline st left right fresh);
  it "should bound telescope recognition on both sides" (fun () ->
      let st, left, right, fresh, _, _ = fixture ~n:Opening.max_slots () in
      compare st (prepare st left right) left right fresh 100 0;
      let st, left, right, _, _, _ = fixture ~n:(Opening.max_slots + 1) () in
      match Opening.observe st ~left ~opened:right ~right with
      | Null -> ()
      | This _ -> fail "accepted an oversized telescope")
