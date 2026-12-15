module Fixture = Glue_fixture_test

let describe, assert_eq, fail = Test.(describe, assert_eq, fail)

module Opening = Eval_jit.Glue_opening

let cell, lam, measure, fixture = Fixture.(cell, lam, measure, opening)
let direct_right = Fixture.direct_right

let prepare st left right =
  match Opening.observe st ~left ~opened:right ~right with
  | This plan -> plan
  | Null -> fail "expected a Glue opening"

let compare ?(paths = Null) st p left right fresh fuel depth =
  let expected =
    measure st fuel depth (fun () -> Eval.instantiate st left fresh)
  in
  let actual =
    measure st fuel depth (fun () ->
        match Opening.run_with_paths paths p st ~left ~right ~fresh with
        | This x -> x
        | Null -> fail "unexpected exit")
  in
  assert_eq ~expected actual

let compare_right st p right fresh fuel depth =
  let expected =
    measure st fuel depth (fun () -> Eval.instantiate st right fresh)
  in
  let actual =
    measure st fuel depth (fun () ->
        match Opening.open_right p st ~fresh ~right with
        | This y -> y
        | Null -> fail "unexpected right exit")
  in
  assert_eq ~expected actual

let applied_path st field =
  let add name body =
    let f = { Term.tree = Some body; builtin = None; constant = None } in
    let id =
      Term.add_global st ~name ~type_:(Term.Def Term.level_type)
        ~type_value:Term.set_zero (Term.Function f)
    in
    (id, f)
  in
  let id, _ = add "tick" (Term.Bind (Term.Body (Term.Var 0))) in
  let fetch i = Term.App (Term.Def id, Term.Var i) in
  let pair =
    Array.find_index (fun (g : Term.global) -> g.name = "pair") st.globals
    |> Option.get
  in
  let image =
    if field then Term.App (Term.App (Term.Con pair, fetch 1), fetch 0)
    else fetch 1
  in
  add "path-with-argument" (Term.Bind (Term.Bind (Term.Body image)))

let () =
  describe "Glue path openings" @@ fun it ->
  it "should route without certifying the primitive or reading captures"
    (fun () ->
      let st, left, opened, fresh, _, _ = fixture () in
      let plan = prepare st left opened in
      let right, _, _ = direct_right st opened () in
      assert_eq ~expected:true (Opening.candidate ~left ~right);
      assert_eq ~expected:false (Opening.candidate ~left:right ~right:left);
      let projected =
        {
          Term.body = Term.App (Term.App (Term.Var 1, Term.Var 0), Term.Var 2);
          env = [];
        }
      in
      assert_eq ~expected:false (Opening.candidate ~left:projected ~right);
      assert_eq ~expected:false (Opening.candidate ~left ~right:projected);
      let right =
        { Term.body = Term.App (Term.Var 1, lam (Term.Var 0)); env = [] }
      in
      assert_eq ~expected:true (Opening.candidate ~left ~right);
      match Opening.open_right plan st ~fresh ~right with
      | Null -> ()
      | This _ -> fail "trusted a dispatch hint");
  it "should rebuild both sides with the current point and environment"
    (fun () ->
      let st, left, opened, _, _, _ = fixture () in
      let plan = prepare st left opened in
      let right, _, _ = direct_right st opened ~slot:Opening.max_slots () in
      let fresh = Term.VRigid (55, []) in
      compare_right st plan right fresh 32 0;
      let right = { right with env = List.rev right.env } in
      compare_right st plan right (Term.VRigid (72, [])) 32 0;
      match Opening.open_right plan st ~fresh ~right with
      | Null -> fail "missed right"
      | This y ->
          compare st plan left y fresh 128 0;
          let before = st.fuel in
          let left = { left with body = Term.Var 0 } in
          (match Opening.run plan st ~fresh ~left ~right:y with
          | This _ -> fail "trusted a stale left body"
          | Null -> assert_eq ~expected:fresh (Eval.instantiate st left fresh));
          assert_eq ~expected:before st.fuel);
  it "should charge the face before entering the live base" (fun () ->
      let st, left, opened, fresh, _, _ = fixture () in
      let plan = prepare st left opened in
      let _, _, names = direct_right st opened () in
      let base =
        Term.App
          (lam (Term.App (Term.Def names.negation, Term.Var 0)), Term.Var 0)
      in
      let right, _, _ = direct_right st opened ~base () in
      for fuel = 0 to 4 do
        for free = 0 to 3 do
          compare_right st plan right fresh fuel (st.max_depth - free)
        done
      done);
  it "should reject stale face operations before entering the right" (fun () ->
      let st, left, opened, fresh, _, _ = fixture () in
      let plan = prepare st left opened in
      let right, glue, names = direct_right st opened () in
      let decline (st : Term.t) right fresh =
        let expected = (st.fuel, st.depth) in
        (match Opening.open_right plan st ~fresh ~right with
        | Null -> ()
        | This _ -> fail "unexpected right hit");
        assert_eq ~expected (st.fuel, st.depth)
      in
      decline st { right with env = [] } fresh;
      decline st right (Term.VDef (names.endpoints.one, []));
      decline { st with demand_depth = 1 } right fresh;
      decline { st with evaluation = Term.Uncached } right fresh;
      let large, _, _ =
        direct_right st opened ~slot:(Opening.max_slots + 1) ()
      in
      decline st large fresh;
      List.iter
        (fun id ->
          let g = st.globals.(id) in
          g.sealed <- true;
          decline st right fresh;
          g.sealed <- false;
          let definition = g.definition in
          g.definition <- Term.Axiom;
          decline st right fresh;
          g.definition <- definition)
        [ glue; names.endpoints.max; names.negation ]);
  it "should reject both underapplied and overapplied openings" (fun () ->
      let st, left, opened, fresh, _, _ = fixture () in
      let plan = prepare st left opened in
      let right, _, _ = direct_right st opened () in
      let wrong_arities term =
        match term with
        | Term.App (prefix, _) -> [ prefix; Term.App (term, Term.Var 0) ]
        | _ -> fail "expected an applied term"
      in
      let snapshot () = (st.fuel, st.depth, st.solved) in
      let expected = snapshot () in
      (match left.body with
      | Term.App (consumer, Term.App (prefix, point)) ->
          List.iter
            (fun prefix ->
              let left =
                {
                  left with
                  body = Term.App (consumer, Term.App (prefix, point));
                }
              in
              (match Opening.observe st ~left ~opened ~right:opened with
              | Null -> ()
              | This _ -> fail "accepted the wrong path arity");
              assert_eq ~expected (snapshot ()))
            (wrong_arities prefix)
      | _ -> fail "expected a path opening");
      match right.body with
      | Term.App (Term.App (prefix, side), equiv) ->
          List.iter
            (fun prefix ->
              let right =
                { right with body = Term.App (Term.App (prefix, side), equiv) }
              in
              (match Opening.open_right plan st ~fresh ~right with
              | Null -> ()
              | This _ -> fail "accepted the wrong Glue arity");
              assert_eq ~expected (snapshot ()))
            (wrong_arities prefix)
      | _ -> fail "expected a Glue opening");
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
  it "should bind the actual path prefix and consume its current image"
    (fun () ->
      List.iter
        (fun field ->
          let st, left, right, fresh, _, _ = fixture () in
          let id, f = applied_path st field in
          let compare = compare ~paths:(This (Opening.paths ())) in
          let plan = prepare st left right in
          let change index value =
            let body =
              if field then Term.Proj (Term.Var 0, index, 0) else Term.Var 0
            in
            let fn = cell (Eval.eval st [] (lam body)) in
            let path = Term.VDef (id, [ Term.EApp (cell value) ]) in
            { left with env = [ fn; cell path; fn ] }
          in
          compare st plan (change 0 right) right fresh 100 0;
          let other = Term.VRigid (23, []) in
          let changed = change 0 other in
          for fuel = 0 to 7 do
            for free = 0 to 7 do
              compare st plan changed right fresh fuel (st.max_depth - free)
            done
          done;
          compare st plan (change 1 other) right fresh 100 0;
          st.globals.(id).demand_sites <- Term.Sites_present;
          compare st plan changed right fresh 100 0;
          f.tree <- Some (Term.Bind (Term.Bind (Term.Body (Term.Var 0))));
          compare st plan changed right fresh 100 0)
        [ false; true ]);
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
      let decline (st : Term.t) left right fresh =
        let expected = (st.fuel, st.depth) in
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
