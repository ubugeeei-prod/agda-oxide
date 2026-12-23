let require, raises, fail, assert_eq = Test.(require, raises, fail, assert_eq)

let cells, set, set_value, variable =
  Unify_fixture_test.(cells, set, set_value, variable)

let register it =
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
           system))
