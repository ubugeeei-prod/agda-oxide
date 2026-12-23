let fail, assert_eq = Test.(fail, assert_eq)

let cells, set, set_value, variable =
  Unify_fixture_test.(cells, set, set_value, variable)

let register it =
  it "should distinguish an escaping endpoint from a dependent result"
    (fun () ->
      let st = Term.create () in
      let path =
        Term.add_global st ~name:"PathP" ~type_:set ~type_value:set_value
          Term.Axiom
      in
      st.faces <- { st.faces with path };
      let outer = Term.Var 1 and fresh = Term.Var 0 in
      let hole = Term.Meta (Term.fresh_meta st) in
      let pi body =
        Unify_fixture_test.eval st
          [ variable 1; variable 0 ]
          (Term.Pi (Term.explicit "z", Term.Var 1, body))
      in
      let line x y =
        let domain =
          List.fold_left
            (fun f a -> Term.App (f, a))
            (Term.Def path)
            [
              Term.Def Term.level_zero;
              Term.Lam (Term.explicit "i", Term.Var 3);
              x;
              y;
            ]
        in
        pi (Term.Pi (Term.explicit "p", domain, Term.Var 3))
      in
      let check expected left right =
        Unify.postpone st Unify.Solve 2 left right;
        assert_eq ~expected
          (Unify.escaping_path_domain st (List.hd st.postponed))
      in
      check true (line fresh outer) (pi hole);
      check true (pi hole) (line outer fresh);
      check false (line outer outer) (pi hole);
      check false (line fresh outer) (pi (Term.App (hole, fresh)));
      st.faces <- { st.faces with path = -1 };
      check false (line fresh outer) (pi hole));
  it "should solve a sealed path argument only after checking both faces"
    (fun () ->
      let st = Term.create () in
      let add name definition =
        Term.add_global st ~name ~type_:set ~type_value:set_value definition
      in
      let path = add "PathP" Term.Axiom in
      let apply = add "apply" (Term.Primitive Term.Path_apply) in
      st.faces <- { st.faces with path; path_elim = apply };
      let x = Term.VDef (add "X" Term.Axiom, []) in
      let y = Term.VDef (add "Y" Term.Axiom, []) in
      let family = Term.Lam (Term.explicit "i", set) in
      let type_ =
        Term.Pi
          ( Term.explicit "a",
            set,
            List.fold_left
              (fun f a -> Term.App (f, a))
              (Term.Def path)
              [ Term.Def Term.level_zero; family; Term.Var 0; Term.Var 0 ] )
      in
      let fn =
        Term.add_global st ~name:"line" ~type_
          ~type_value:(Unify_fixture_test.eval st [] type_)
          (Term.Function { tree = None; builtin = None; constant = None })
      in
      (Term.global st fn).sealed <- true;
      let reason = Term.undefined fn and i = variable 0 in
      let meta = Term.fresh_meta st in
      let hole = Term.VFlex (meta, []) in
      let line = Term.VBlocked (fn, Term.spine_of [ hole ], reason) in
      let expanded = Term.VBlocked (fn, Term.spine_of [ x; i ], reason) in
      let at left right =
        let base = Unify_fixture_test.eval st [] family in
        Term.VBlocked
          ( apply,
            Term.spine_of [ Term.zero_level; base; left; right; line; i ],
            reason )
      in
      assert_eq ~expected:false (Unify.convertible st 1 expanded (at x x));
      assert_eq ~expected:false (Unify.try_equate st 1 (at y x) expanded);
      assert_eq ~expected:false (Unify.try_equate st 1 expanded (at x y));
      assert_eq ~expected:false (Term.meta_solved st meta);
      assert_eq ~expected:true (Unify.try_equate st 1 expanded (at x x));
      assert_eq ~expected:x (Eval.force st hole));
  let setup st =
    let add name prim =
      Term.add_global st ~name ~type_:set ~type_value:set_value
        (Term.Primitive prim)
    in
    let zero = add "i0" Term.Interval_zero
    and one = add "i1" Term.Interval_one in
    let names = { Term.zero; one; min = -1; max = -1 } in
    let type_ = Term.Pi (Term.explicit "x", set, set) in
    let identity =
      Term.add_global st ~name:"id" ~type_ ~type_value:(Eval.eval st [] type_)
        (Term.Function
           {
             tree = Some (Term.Bind (Term.Body (Term.Var 0)));
             constant = None;
             builtin = None;
           })
    in
    let wall n value =
      let rec wrap = function
        | 0 -> Term.Var 1
        | n -> Term.App (Term.Def identity, wrap (n - 1))
      in
      Term.VLam
        (Term.explicit "o", { Term.env = cells [ value ]; body = wrap n })
    in
    (names, wall)
  in
  it "should read an open Glue argument once and instantiate both endpoints"
    (fun () ->
      let check eval_mode =
        let st = Term.create ~eval_mode () in
        let names, wall = setup st in
        let operand = wall 8 (variable 0) in
        let at = Unify.glue_operand st names 1 operand in
        let before = st.fuel in
        assert_eq
          ~expected:(Term.VDef (names.zero, []))
          (at ~more:true [ (0, false) ]);
        Test.equal_int ~expected:8 (before - st.fuel);
        let before = st.fuel in
        assert_eq
          ~expected:(Term.VDef (names.one, []))
          (at ~more:false [ (0, true) ]);
        Test.equal_int ~expected:1 (before - st.fuel);
        Test.equal_int ~expected:0 (Term.depth st)
      in
      List.iter check
        [ Term.Reference; Term.Cached; Term.Projection; Term.Native ]);
  it
    "should invalidate a Glue read after a solve or a rollback to the same \
     count" (fun () ->
      let st = Term.create () in
      let names, wall = setup st in
      let m = Term.fresh_meta st in
      let hole = Term.VFlex (m, []) in
      let at = Unify.glue_operand st names 1 (wall 3 hole) in
      let read () = at ~more:true [ (0, false) ] in
      assert_eq ~expected:hole (read ());
      let check point =
        let expected = Term.VDef (point, []) in
        let trial () =
          Unify.set_solution st m expected;
          assert_eq ~expected (read ());
          let fuel = st.fuel in
          assert_eq ~expected (read ());
          Test.equal_int ~expected:1 (fuel - st.fuel)
        in
        assert_eq ~expected:Unify.Fits (Unify.trial ~commit:false st trial);
        Test.equal_int ~expected:0 st.solved
      in
      check names.zero;
      check names.one;
      assert_eq ~expected:hole (at ~more:false [ (0, true) ]));
  it
    "should charge hits, discard unfinished reads and bypass active \
     observations" (fun () ->
      let st = Term.create () in
      let names, wall = setup st in
      let at = Unify.glue_operand st names 1 (wall 2 (variable 0)) in
      let read () =
        assert_eq
          ~expected:(Term.VDef (names.one, []))
          (at ~more:true [ (0, true) ])
      in
      let exhausted fuel =
        st.fuel <- fuel;
        (match Unify.trial ~commit:false st read with
        | exception Term.Resource_exhausted Term.Steps -> ()
        | _ -> fail "expected the read to run out of steps");
        Test.equal_int ~expected:0 (Term.depth st)
      in
      exhausted 1;
      let fresh () =
        st.fuel <- 2;
        read ();
        Test.equal_int ~expected:0 st.fuel
      in
      fresh ();
      exhausted 0;
      st.fuel <- 1;
      read ();
      Test.equal_int ~expected:0 st.fuel;
      Eval.with_operand_capture st ~quotation:Term.erased ~return:None fresh;
      st.rewriting <-
        { Term.no_rewriting with heads = [: names.zero :]; rules = [: [] :] };
      fresh () [@nontail]);
  it "should keep zero-cost reads free and drop a quotation at the last face"
    (fun () ->
      let st = Term.create () in
      let names, wall = setup st in
      let check cost =
        let at = Unify.glue_operand st names 1 (wall cost (variable 0)) in
        let read more expected =
          let fuel = st.fuel in
          ignore (at ~more [ (0, true) ]);
          Test.equal_int ~expected (fuel - st.fuel)
        in
        read true cost;
        read false (min cost 1);
        read false cost [@nontail]
      in
      List.iter check [ 0; 1; 2 ]);
  it "should quote each selected branch of a Glue argument separately"
    (fun () ->
      let st = Term.create () in
      let names, wall = setup st in
      let path =
        Term.add_global st ~name:"apply" ~type_:set ~type_value:set_value
          (Term.Primitive Term.Path_apply)
      in
      let branch point =
        match wall 3 (Term.VDef (point, [])) with
        | Term.VLam (p, c) ->
            (* A wide environment declines direct restriction. *)
            Term.VLam
              ( p,
                {
                  c with
                  env = c.env @ cells (List.init 48 (fun _ -> variable 1));
                } )
        | _ -> assert false
      in
      let subject =
        Term.VDef
          ( path,
            Term.spine_of
              [
                set_value;
                set_value;
                branch names.zero;
                branch names.one;
                variable 1;
                variable 0;
              ] )
      in
      Eval.with_record_lines st (fun () ->
          Term.charge st 12_288;
          let at = Unify.glue_operand st names 2 subject in
          assert_eq
            ~expected:(Term.VDef (names.zero, []))
            (at ~more:true [ (0, false) ]);
          assert_eq
            ~expected:(Term.VDef (names.one, []))
            (at ~more:false [ (0, true) ])));
  it "should compare both Glue arguments again at the opposite endpoint"
    (fun () ->
      let st = Term.create () in
      let names, wall = setup st in
      let add name prim =
        Term.add_global st ~name ~type_:set ~type_value:set_value
          (Term.Primitive prim)
      in
      let neg = add "neg" (Term.Interval_negation names)
      and join = add "max" Term.Interval_max in
      let i = variable 0 in
      let face =
        Eval.apply_global st join [ Eval.apply_global st neg [ i ]; i ]
      in
      assert_eq
        ~expected:(Some [ [ (0, false) ]; [ (0, true) ] ])
        (Unify.face_maps st face);
      let spine a b =
        Term.spine_of
          [
            Term.zero_level;
            Term.zero_level;
            set_value;
            face;
            wall 3 a;
            wall 3 b;
          ]
      in
      let zero = Term.VDef (names.zero, []) in
      let compare a b =
        Unify.unify_glue st Unify.Read 1 names (spine i i) (spine a b)
      in
      compare i i;
      Unify_fixture_test.mismatch (fun () -> compare zero i);
      Unify_fixture_test.mismatch (fun () -> compare i zero))
