let equal_int, raises, assert_eq = Test.(equal_int, raises, assert_eq)

let cells, set, set_value, variable =
  Unify_fixture_test.(cells, set, set_value, variable)

let pair = Unify_fixture_test.pair
let function_of = Unify_fixture_test.function_of

let register it =
  (* The lifted relation selects the same two fields as the direct one.
     Its getter supplies the field parameters before receiving the record. *)
  let relations st =
    let field name index =
      let p =
        Term.add_global st ~name ~type_:set ~type_value:set_value Term.Axiom
      in
      let tree =
        Term.Bind (Term.Bind (Term.Body (Term.Proj (Term.Var 0, index, p))))
      in
      let id = function_of st name set tree in
      (Term.global st id).call_plan <- Term.compile_call tree;
      (id, p)
    in
    let inner, p = field "structure" 1 and outer, q = field "relation" 0 in
    let param id = Term.App (Term.Def id, Term.Var 0) in
    let getter =
      function_of st "get" set (Term.Bind (Term.Body (param inner)))
    in
    let image = Term.App (param outer, Term.App (param getter, Term.Var 1)) in
    let alias =
      function_of st "rel" set (Term.Bind (Term.Bind (Term.Body image)))
    in
    let body fn = Term.App (Term.App (fn, Term.Var 0), Term.Var 1) in
    let direct ?(slot = 3) ?(field = 1) () =
      let fn = Term.Proj (Term.Proj (Term.Var slot, field, p), 0, q) in
      {
        Term.env =
          cells (variable 1 :: List.init (slot - 1) (fun _ -> variable 0));
        body = body fn;
      }
    in
    let lifted ?(receiver = variable 0) ?(argument = variable 1) ?(slot = 2) ()
        =
      let fn =
        Term.App (Term.App (Term.Def alias, Term.Var slot), Term.Var 1)
      in
      {
        Term.env =
          [ { Term.operand_raw = argument }; { Term.operand_raw = receiver } ];
        body = body fn;
      }
    in
    (direct, lifted, inner, getter)
  in
  let inspect_relations st left right =
    let argument c =
      [ Term.EApp { Term.operand_raw = Term.VLam (Term.explicit "x", c) } ]
    in
    Eval.with_record_lines st (fun () ->
        Unify.compare_partial_spine st Solve 3 (argument left) (argument right))
  in
  it "should inspect projected relations without opening either lambda"
    (fun () ->
      let check eval_mode =
        let st = Term.create ~eval_mode ~max_steps:3 () in
        let direct, lifted, _, _ = relations st in
        assert_eq ~expected:true
          (inspect_relations st (direct ()) (direct ~slot:2 ()));
        assert_eq ~expected:true
          (inspect_relations st (direct ~slot:32 ()) (lifted ()));
        assert_eq ~expected:true (inspect_relations st (lifted ()) (direct ()));
        equal_int ~expected:0 (Term.remaining_steps st);
        equal_int ~expected:0 (Term.depth st);
        raises ~expected:"step budget"
          ~matches:(function
            | Term.Resource_exhausted Term.Steps -> true | _ -> false)
          (fun () -> ignore (inspect_relations st (direct ()) (lifted ())))
      in
      List.iter check
        [ Term.Reference; Term.Cached; Term.Projection; Term.Native ]);
  let inspect_family st data l r xs ys =
    let args c prefix =
      let spine =
        Term.EApp { Term.operand_raw = Term.VLam (Term.explicit "x", c) }
        :: prefix
      in
      [ Term.EApp { Term.operand_raw = Term.VDef (data, spine) } ]
    in
    Eval.with_record_lines st (fun () ->
        Unify.compare_partial_spine st Solve 3 (args l xs) (args r ys))
  in
  it
    "should inspect a projected family with up to eight rigid parameters in \
     one step" (fun () ->
      let check eval_mode =
        let st = Term.create ~eval_mode ~max_steps:2 () in
        let direct, lifted, _, _ = relations st in
        let mk, field, _ = pair st ~irrelevant:false in
        let data = (Term.constructor_info st mk).Term.datatype in
        let prefix n =
          List.init n (fun i ->
              Term.EApp
                {
                  Term.operand_raw =
                    (if i mod 2 = 0 then variable 2
                     else Term.VRigid (0, [ Term.EProj (0, field) ]));
                })
        in
        let compare n =
          inspect_family st data (direct ()) (lifted ()) (prefix n) (prefix n)
        in
        assert_eq ~expected:true (compare 8);
        equal_int ~expected:1 (Term.remaining_steps st);
        equal_int ~expected:0 (Term.depth st);
        raises ~expected:"ordinary comparison of a longer prefix"
          ~matches:(function
            | Term.Resource_exhausted Term.Steps -> true | _ -> false)
          (fun () -> ignore (compare 9))
      in
      List.iter check
        [ Term.Reference; Term.Cached; Term.Projection; Term.Native ]);
  it
    "should check changed indices and replay evidence inside a projected family"
    (fun () ->
      let st = Term.create () in
      let direct, lifted, _, _ = relations st in
      let mk, field, other = pair st ~irrelevant:false in
      let data = (Term.constructor_info st mk).Term.datatype in
      let compare x y =
        inspect_family st data (direct ()) (lifted ())
          [ Term.EApp { Term.operand_raw = x } ]
          [ Term.EApp { Term.operand_raw = y } ]
      in
      let at i k name = Term.VRigid (i, [ Term.EProj (k, name) ]) in
      let x = at 0 0 field in
      assert_eq ~expected:false (compare (variable 1) (variable 2));
      assert_eq ~expected:false (compare x (at 1 0 field));
      assert_eq ~expected:false (compare x (at 0 1 other));
      assert_eq ~expected:false
        (Unify.same_rigid_parameters 8
           [ Term.EApp { Term.operand_raw = x } ]
           [ Term.EApp { Term.operand_raw = at 0 0 other } ]);
      let m = Term.fresh_meta st in
      let hole = Term.VFlex (m, []) and value = Term.VLit (Term.Nat 4) in
      assert_eq ~expected:false (compare hole value);
      assert_eq ~expected:false (Term.meta_solved st m);
      Term.mark_irrelevant_goal st m;
      let erased v =
        Term.VDef (Term.erased, [ Term.EApp { Term.operand_raw = v } ])
      in
      assert_eq ~expected:true (compare (erased hole) (erased value));
      assert_eq ~expected:value (Eval.force st hole);
      assert_eq ~expected:[] (Term.postponed st);
      equal_int ~expected:0 (Term.depth st));
  it "should check the receiver, field and trailing argument of a relation"
    (fun () ->
      let st = Term.create () in
      let direct, lifted, _, _ = relations st in
      let different left right =
        assert_eq ~expected:false (inspect_relations st left right);
        equal_int ~expected:0 (Term.depth st)
      in
      different (direct ()) (lifted ~receiver:(variable 2) ());
      different (lifted ~argument:(variable 2) ()) (direct ());
      different (direct ~field:0 ()) (lifted ());
      different (direct ()) (lifted ~slot:1 ());
      different (direct ~slot:2 ()) (direct ~field:0 ());
      let m = Term.fresh_meta st in
      different (direct ()) (lifted ~argument:(Term.VFlex (m, [])) ());
      assert_eq ~expected:false (Term.meta_solved st m));
  it "should read the same relation captures before binding the point"
    (fun () ->
      let st = Term.create () in
      let direct, lifted, _, _ = relations st in
      Eval.with_record_lines st @@ fun () ->
      let fresh = variable 0 in
      let tail = cells (List.init 32 (fun i -> variable (i + 1))) in
      let env = { Term.operand_raw = fresh } :: tail in
      let check body slot (live : Term.closure) expected =
        let receiver =
          #(slot, Eval.peek_operand (Term.lookup env (slot - 1)))
        in
        let ordinary = { Term.body; env } in
        let open_ = #(body, tail, This fresh) in
        let closed = #(live.body, live.env, Null) in
        assert_eq ~expected (Unify.same_projected_relation st ordinary live);
        assert_eq ~expected
          (Unify.same_projected_relation_in st open_ closed ~receiver);
        assert_eq ~expected
          (Unify.same_projected_relation_in st closed open_ ~receiver)
      in
      for v = 1 to 33 do
        let head =
          match (direct ~slot:v ()).body with
          | Term.App (fn, _) -> fn
          | _ -> assert false
        in
        for x = 1 to 33 do
          let body = Term.App (head, Term.Var x) in
          let other receiver argument =
            lifted ~receiver:(variable receiver) ~argument:(variable argument)
              ()
          in
          let slot = max 2 (min v 32) in
          let allowed = v <= 32 && x <= 32 in
          check body slot (other (v - 1) (x - 1)) allowed;
          check body 2 (other (v - 1) (x - 1)) allowed;
          check body slot (other v (x - 1)) false;
          check body slot (other (v - 1) x) false
        done;
        check (Term.App (head, Term.Var 0)) 2 (lifted ()) false
      done);
  it "should recheck a deferred projection alias and reject non-rigid points"
    (fun () ->
      let st = Term.create () in
      let direct, lifted, _, getter = relations st in
      Eval.with_record_lines st @@ fun () ->
      let d = direct () and l = lifted () in
      let matches point =
        Unify.same_projected_relation_in st
          #(l.body, cells [ variable 0 ], This point)
          #(d.body, d.env, Null)
          ~receiver:#(2, This (variable 0))
      in
      assert_eq ~expected:true (matches (variable 1));
      assert_eq ~expected:false (matches (variable 0));
      assert_eq ~expected:false
        (matches (Term.VRigid (1, [ Term.EProj (0, 0) ])));
      (Term.global st getter).sealed <- true;
      assert_eq ~expected:false (matches (variable 1)));
  it "should decline stale or hidden relation plans and long captures"
    (fun () ->
      let st = Term.create () in
      let direct, lifted, inner, getter = relations st in
      let matches ?(slot = 3) () =
        Eval.with_record_lines st (fun () ->
            Unify.same_projected_relation st (direct ~slot ()) (lifted ()))
      in
      assert_eq ~expected:true (matches ());
      assert_eq ~expected:false (matches ~slot:33 ());
      assert_eq ~expected:false
        (Eval.with_operand_capture st ~quotation:Term.erased ~return:None
           (fun () -> matches ()));
      let helper = Term.global st getter in
      helper.sealed <- true;
      assert_eq ~expected:false (matches ());
      helper.sealed <- false;
      let field = Term.global st inner in
      let replacement = Term.Bind (Term.Bind (Term.Body (Term.Var 0))) in
      field.definition <-
        Term.Function
          { tree = Some replacement; builtin = None; constant = None };
      assert_eq ~expected:false (matches ());
      assert_eq ~expected:false (inspect_relations st (direct ()) (lifted ())));
  it "should replay an earlier solving request before a projected relation"
    (fun () ->
      let st = Term.create () in
      let direct, lifted, _, _ = relations st in
      let m = Term.fresh_meta st in
      Term.mark_irrelevant_goal st m;
      let hole = Term.VFlex (m, []) and value = Term.VLit (Term.Nat 4) in
      let args c v =
        [
          Term.EApp { Term.operand_raw = Term.VLam (Term.explicit "x", c) };
          Term.EApp
            {
              Term.operand_raw =
                Term.VDef (Term.erased, [ Term.EApp { Term.operand_raw = v } ]);
            };
        ]
      in
      let compared =
        Eval.with_record_lines st (fun () ->
            Unify.compare_partial_spine st Solve 3
              (args (direct ()) hole)
              (args (lifted ()) value))
      in
      assert_eq ~expected:true compared;
      assert_eq ~expected:value (Eval.force st hole);
      assert_eq ~expected:[] (Term.postponed st))
