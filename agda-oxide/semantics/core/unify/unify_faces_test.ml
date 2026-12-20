let require, raises, fail, assert_eq = Test.(require, raises, fail, assert_eq)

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
      Unify_fixture_test.mismatch (fun () -> compare i zero));

  it "should restrict only direct captures of a single face variable" (fun () ->
      let st = Term.create ~max_steps:100_000 () in
      let names =
        { Term.zero = 7; Term.one = 8; Term.min = 9; Term.max = 10 }
      in
      let binder = Term.explicit "o" in
      let close values =
        let env = cells values in
        Term.VLam (binder, { Term.env; Term.body = Term.Var 1 })
      in
      let i = variable 1 and j = variable 2 in
      let restrict map v =
        Unify.restrict_face_operand st ~nested:false names 3 map v
      in
      let rec shared n =
        if n = 0 then variable 0
        else
          let v = shared (n - 1) in
          Term.VRigid
            ( 0,
              [
                Term.EApp { Term.operand_raw = v };
                Term.EApp { Term.operand_raw = v };
              ] )
      in
      let graph = shared 20 in
      let before = Term.remaining_steps st in
      let term = close [ i; graph; j; i ] in
      List.iter
        (fun p ->
          let map = [ (1, p) ] in
          match restrict map term with
          | Some (Term.VLam (_, { Term.env = [ a; x; y; b ]; _ }) as restricted)
            ->
              let a = Eval.force_operand st a in
              let x = Eval.force_operand st x in
              let y = Eval.force_operand st y in
              let b = Eval.force_operand st b in
              let endpoint =
                Term.VDef ((if p then names.Term.one else names.zero), [])
              in
              assert_eq ~expected:endpoint a;
              assert_eq ~expected:endpoint b;
              require (x == graph && y == j) "copied an independent capture";
              assert_eq ~expected:endpoint (Eval.apply st restricted set_value)
          | _ -> fail "lost the restricted closure")
        [ true; false ];
      require
        (before - Term.remaining_steps st < 4096)
        "expanded a shared graph";
      let meta = Term.fresh_meta st in
      List.iter
        (fun nested ->
          assert_eq ~expected:None (restrict [ (1, true) ] (close [ nested ])))
        [
          close [ i ];
          Term.VFlex (meta, [ Term.EApp { Term.operand_raw = i } ]);
          Term.VBlocked (42, [ Term.EApp { Term.operand_raw = i } ], meta);
          Term.VLevel (0, [ (i, 1) ]);
          Term.VSort (Term.VUniverse i);
          Term.VPi (binder, i, { Term.env = []; Term.body = set });
          Term.VCon (9, [ { Term.operand_raw = i } ]);
          Term.VRigid (1, [ Term.EApp { Term.operand_raw = j } ]);
          shared 270;
        ];
      assert_eq ~expected:None (restrict [ (1, true); (2, false) ] term);
      assert_eq ~expected:None
        (restrict [ (1, true) ] (close (List.init 49 variable)));
      assert_eq ~expected:None (restrict [ (3, true) ] term);
      Term.charge st (Term.remaining_steps st);
      raises ~expected:"step limit"
        ~matches:(function
          | Term.Resource_exhausted Term.Steps -> true | _ -> false)
        (fun () -> ignore (restrict [ (1, true) ] term)));
  it
    "should restrict nested captures without opening or duplicating a shared \
     term" (fun () ->
      let st = Term.create ~max_steps:100_000 () in
      let names =
        { Term.zero = 7; Term.one = 8; Term.min = 9; Term.max = 10 }
      in
      let b = Term.explicit "o" in
      let close values =
        let env = cells values in
        Term.VLam (b, { Term.env; Term.body = Term.Var 1 })
      in
      let i = variable 1 and j = variable 0 in
      let meta = Term.fresh_meta st in
      let nested =
        Term.VPi
          ( b,
            i,
            {
              Term.env =
                [
                  {
                    Term.operand_raw =
                      Term.VFlex (meta, [ Term.EApp { Term.operand_raw = i } ]);
                  };
                  { Term.operand_raw = j };
                ];
              Term.body = Term.Var 1;
            } )
      in
      let rec share n =
        if n = 0 then close [ nested ]
        else
          let x = share (n - 1) in
          Term.VRigid
            ( 0,
              [
                Term.EApp { Term.operand_raw = x };
                Term.EApp { Term.operand_raw = x };
              ] )
      in
      let dag = share 22 in
      let restrict v =
        Unify.restrict_face_operand st ~nested:true names 2 [ (1, true) ] v
      in
      let before = Term.remaining_steps st in
      (match restrict (close [ dag; dag; j ]) with
      | Some (Term.VLam (_, { Term.env = [ x; y; z ]; _ })) ->
          let x = Eval.force_operand st x in
          let y = Eval.force_operand st y in
          let z = Eval.force_operand st z in
          require (x != dag && y != dag && z == j) "copied the wrong captures";
          let rec leaf = function
            | Term.VRigid (0, [ Term.EApp first; Term.EApp _ ]) ->
                let first = Eval.force_operand st first in
                leaf first
            | v -> v
          in
          let one = Term.VDef (names.Term.one, []) in
          assert_eq
            ~expected:
              (close
                 [
                   Term.VPi
                     ( b,
                       one,
                       {
                         Term.env =
                           [
                             {
                               Term.operand_raw =
                                 Term.VFlex
                                   ( meta,
                                     [ Term.EApp { Term.operand_raw = one } ] );
                             };
                             { Term.operand_raw = j };
                           ];
                         Term.body = Term.Var 1;
                       } );
                 ])
            (leaf x);
          assert_eq ~expected:(leaf x) (leaf y)
      | _ -> fail "lost the restricted graph");
      require
        (before - Term.remaining_steps st < 4096)
        "expanded a shared subterm";
      assert_eq ~expected:false (Term.meta_solved st meta);
      List.iter
        (fun v -> assert_eq ~expected:None (restrict (close [ v ])))
        [
          Term.VRigid (1, [ Term.EApp { Term.operand_raw = j } ]);
          Term.VBlocked (42, [ Term.EApp { Term.operand_raw = i } ], meta);
          Term.VLevel (0, [ (i, 1) ]);
          Term.VSort (Term.VUniverse i);
          share 270;
        ];
      st.Term.call_inference <- Term.Lossy;
      assert_eq ~expected:None (restrict (close [ dag ])));
  it "should replay only changed cubical heads under a single face" (fun () ->
      let st = Term.create () in
      let add name primitive =
        Term.add_global st ~name ~type_:set ~type_value:set_value
          (Term.Primitive primitive)
      in
      let zero = add "i0" Term.Interval_zero
      and one = add "i1" Term.Interval_one in
      let names =
        {
          Term.zero;
          Term.one;
          Term.min = add "min" Term.Interval_min;
          Term.max = add "max" Term.Interval_max;
        }
      in
      let neg = add "neg" (Term.Interval_negation names)
      and union = add "or" (Term.Partial_union names)
      and path = add "apply" Term.Path_apply in
      let i = variable 0 and j = variable 1 in
      let complement x = Eval.apply_global st neg [ x ] in
      let wall x =
        Term.VLam
          ( Term.explicit "o",
            { Term.env = [ { Term.operand_raw = x } ]; Term.body = Term.Var 1 }
          )
      in
      let point =
        Eval.apply_global st path
          [
            set_value;
            set_value;
            Term.VDef (zero, []);
            Term.VDef (one, []);
            j;
            i;
          ]
      in
      let join x y = Eval.apply_global st names.Term.max [ x; y ] in
      let sides a b =
        Eval.apply_global st union
          [ set_value; a; b; set_value; wall (complement i); wall point ]
      in
      let fn =
        let tree = Term.Bind (Term.Bind (Term.Body (Term.Var 1))) in
        Term.add_global st ~name:"first" ~type_:set ~type_value:set_value
          (Term.Function { tree = Some tree; builtin = None; constant = None })
      in
      let partial = Eval.apply_global st fn [ i ] in
      let retained = Term.VCall (fn, Term.spine_of [ i; j ], i) in
      let kan = { Term.interval = -1; endpoints = names; negation = neg } in
      let comp = add "hcomp" (Term.Kan (Term.Homogeneous_composition, kan)) in
      let box =
        Term.VDef
          ( comp,
            Term.spine_of [ Term.zero_level; set_value; i; wall (wall j); j ] )
      in
      let system = sides (join (complement i) j) i in
      let overlap = sides i (complement j) in
      let open_interval =
        Eval.apply_global st union
          [
            set_value;
            join j (complement j);
            j;
            set_value;
            wall j;
            wall (complement j);
          ]
      in
      let restrict map v =
        match Unify.restrict_face_operand st ~nested:true names 2 map v with
        | Some x -> x
        | None -> fail "expected a restricted wall"
      in
      let observe v =
        Eval.quote st 2 (Eval.apply st v (Term.VDef (Term.erased, [])))
      in
      List.iter
        (fun map ->
          List.iter
            (fun v ->
              let expected =
                Eval.eval st
                  (Unify.face_environment names 2 map)
                  (Eval.quote st 2 v)
              in
              assert_eq ~expected:(observe expected) (observe (restrict map v)))
            [
              wall point;
              system;
              overlap;
              open_interval;
              wall partial;
              wall retained;
              wall box;
            ])
        [ [ (0, true) ]; [ (0, false) ]; [ (1, true) ]; [ (1, false) ] ];
      require
        (restrict [ (0, true) ] open_interval == open_interval)
        "treated a free interval variable as an endpoint";
      assert_eq ~expected:None
        (Unify.restrict_face_operand st ~nested:true names 2
           [ (0, true); (1, false) ]
           system));
  it "should specialize only a decisive endpoint of a saturated face operand"
    (fun () ->
      let st = Term.create ~eval_mode:Term.Native () in
      let add name primitive =
        Term.add_global st ~name ~type_:set ~type_value:set_value
          (Term.Primitive primitive)
      in
      let zero = add "i0" Term.Interval_zero
      and one = add "i1" Term.Interval_one in
      let names = { Term.zero; Term.one; Term.min = -1; Term.max = -1 } in
      let path = add "apply" Term.Path_apply
      and union = add "or" (Term.Partial_union names) in
      let i = variable 0 and j = variable 1 in
      let left =
        Term.VLam
          (Term.explicit "o", { Term.env = []; Term.body = Term.Def zero })
      in
      let right =
        Term.VLam
          (Term.explicit "o", { Term.env = []; Term.body = Term.Def one })
      in
      let point =
        Term.VDef
          (path, Term.spine_of [ set_value; set_value; left; right; j; i ])
      in
      let system =
        Term.VDef
          (union, Term.spine_of [ set_value; i; j; set_value; left; right ])
      in
      let choose v = Unify.face_branch st names 2 [ (0, v) ] in
      assert_eq ~expected:left (choose false point);
      assert_eq ~expected:right (choose true point);
      assert_eq ~expected:right (choose false system);
      assert_eq ~expected:left (choose true system);
      let neg = add "neg" (Term.Interval_negation names) in
      let inverted =
        Term.VDef
          ( union,
            Term.spine_of
              [
                set_value;
                Term.VDef (neg, [ Term.EApp { Term.operand_raw = i } ]);
                i;
                set_value;
                left;
                right;
              ] )
      in
      assert_eq ~expected:left (choose false inverted);
      assert_eq ~expected:right (choose true inverted);
      Eval.with_record_lines st (fun () ->
          Term.charge st 16_384;
          List.iter
            (fun v ->
              let map = [ (0, v) ] in
              let expected =
                Eval.eval st
                  (Unify.face_environment names 2 map)
                  (Eval.quote st 2 inverted)
              in
              let result = Unify.substitute_faces st names 2 map inverted in
              assert_eq
                ~expected:(Eval.apply st expected set_value)
                (Eval.apply st result set_value))
            [ true; false ]);
      assert_eq ~expected:system
        (Unify.face_branch st names 2 [ (1, true) ] system);
      let extra = Eval.apply st point i in
      assert_eq ~expected:extra (choose true extra);
      let blocked =
        Term.VBlocked
          ( union,
            Term.spine_of [ set_value; i; j; set_value; left; right ],
            Term.fresh_meta st )
      in
      assert_eq ~expected:blocked (choose true blocked);
      let maps = [ [ (0, false) ]; [ (0, true) ] ] in
      Unify.compare_faces st names 2 maps point system (fun map a b ->
          let generic value =
            Eval.apply st
              (Unify.substitute_faces st names 2 map value)
              (Term.VDef (Term.erased, []))
          in
          assert_eq ~expected:(generic point) a;
          assert_eq ~expected:(generic system) b);
      st.Term.fuel <- 0;
      raises ~expected:"step budget"
        ~matches:(function
          | Term.Resource_exhausted Term.Steps -> true | _ -> false)
        (fun () -> ignore (choose true point)))
