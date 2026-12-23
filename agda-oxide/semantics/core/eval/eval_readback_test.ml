let require, equal_int, raises, fail, assert_eq =
  Test.(require, equal_int, raises, fail, assert_eq)

let cells, set, add, install, function_ =
  Eval_fixture_test.(cells, set, add, install, function_)

let normal = Eval_fixture_test.normal

let register it =
  it "should preserve the order and scope of alternating application operands"
    (fun () ->
      let check eval_mode =
        let st = Term.create ~eval_mode () in
        let fn = Term.Def (add st "f" set Term.Axiom) in
        let a = Term.App (fn, Term.Var 0) in
        let b = Term.App (fn, Term.Var 1) in
        let run ?(suffix = [ Term.Var 0 ]) n args =
          let env = cells [ Term.VLit (Term.Nat n); Term.VLit (Term.Nat 5) ] in
          let args = args @ suffix in
          let call = List.fold_left (fun h x -> Term.App (h, x)) fn args in
          match Eval.eval st env call with
          | Term.VDef (_, spine) ->
              let values =
                List.rev_map
                  (function
                    | Term.EApp cell -> Eval.force_operand st cell
                    | _ -> fail "unexpected projection")
                  spine
              in
              assert_eq ~expected:(List.map (Eval.eval st env) args) values;
              values
          | _ -> fail "lost application"
        in
        let pair n shared =
          (match run ~suffix:[] n [ Term.Var 0; a; b; a; b ] with
          | [ _; w; x; y; z ] ->
              assert_eq ~expected:shared (w == y);
              assert_eq ~expected:shared (x == z)
          | _ -> fail "lost outer arguments");
          match run n [ a; b; a; b ] with
          | [ w; x; y; z; _ ] ->
              assert_eq ~expected:shared (w == y);
              assert_eq ~expected:shared (x == z)
          | _ -> fail "lost alternating arguments"
        in
        pair 2 true;
        pair 9 true;
        let faces = st.faces in
        st.faces <- { faces with path = 0 };
        (match run ~suffix:[] 3 [ Term.Var 0; a; b; a; b ] with
        | [ _; _; x; _; y ] -> require (x != y) "bypassed the path dispatcher"
        | _ -> fail "lost path arguments");
        st.faces <- faces;
        (match run 2 [ a; b; a ] with
        | [ x; _; y; _ ] -> require (x == y) "duplicated the outer operands"
        | _ -> fail "lost argument");
        (match run 2 [ a; b; Term.App (fn, Term.Lit (Term.Nat 2)) ] with
        | [ x; _; y; _ ] -> require (x != y) "merged independent operands"
        | _ -> fail "lost argument");
        Eval.with_operand_capture st ~quotation:Term.erased ~return:None
          (fun () -> pair 4 false);
        st.demand_depth <- 1;
        pair 4 false;
        st.demand_depth <- 0;
        let _, source, target = Eval_fixture_test.booleans st in
        let rule =
          Term.add_rewrite_rule st
            {
              Term.proof = Term.erased;
              head = source;
              uninvertible = true;
              patterns = [];
              arity = 0;
              variables = 0;
              rhs = Term.Con target;
            }
        in
        Term.activate_rewrite_rules st [ rule ];
        pair 4 false;
        equal_int ~expected:0 (Term.depth st)
      in
      List.iter check
        [ Term.Reference; Term.Cached; Term.Native; Term.Projection ]);
  it "should give values that differ below their heads different keys"
    (fun () ->
      let cell operand_raw = { Term.operand_raw } in
      let key = Eval.Readback.Key.of_value in
      let distinct values =
        let keys = List.sort_uniq Int.compare (List.map key values) in
        equal_int ~expected:(List.length values) (List.length keys)
      in
      let numbers f = List.init 512 (fun n -> f (Term.VLit (Term.Nat n))) in
      distinct (numbers Fun.id);
      distinct (numbers (fun v -> Term.VDef (7, [ Term.EApp (cell v) ])));
      distinct (numbers (fun v -> Term.VCon (7, [ cell v; cell v ])));
      let rec wrap n v =
        if n = 0 then v else wrap (n - 1) (Term.VCon (7, [ cell v ]))
      in
      distinct (List.init 8 (fun n -> wrap n (Term.VRigid (0, []))));
      distinct (numbers (wrap 6));
      let binder = Term.explicit "x" in
      let close env = Term.VLam (binder, { env; body = Term.Var 1 }) in
      distinct (numbers (fun v -> close [ cell v ]));
      (* Rebuilt prefixes of bare levels are the same value to a table. *)
      let env () = [ cell (Term.VRigid (3, [])) ] in
      equal_int ~expected:(key (close (env ()))) (key (close (env ()))));
  it "should share a nested operation in a pair and check the entire image"
    (fun () ->
      let check eval_mode =
        let st = Term.create ~eval_mode () in
        let meta = Term.fresh_meta st in
        let x = Term.VRigid (0, []) in
        let rec proof n =
          if n = 0 then x
          else
            let child = proof (n - 1) in
            Term.VRigid (0, Term.spine_of [ child; child ])
        in
        let shared = proof 16 in
        let call head left image =
          Term.VCall (head, Term.spine_of [ left; x ], image)
        in
        let prefix = call 7 x shared in
        let read first left last =
          let image = Term.VRigid (0, Term.spine_of [ shared; shared; last ]) in
          let pair = Term.VCon (12, cells [ call 7 left image; first ]) in
          Eval.quote_full_solution st meta 1 pair
        in
        (match read x prefix x with
        | This
            (Term.App
              ( Term.App (Term.Con 12, Term.Var 0),
                Term.App (Term.App (Term.App (Term.Var 0, a), b), Term.Var 0) ))
          ->
            require (a == b) "duplicated the proof in the second field"
        | _ -> fail "missing proof field");
        let refused = function
          | Null -> ()
          | This _ -> fail "unexpected pair solution"
        in
        refused (read x prefix (Term.VFlex (meta, [])));
        refused (read x prefix (Term.VRigid (1, [])));
        refused (read (Term.VRigid (1, [])) prefix x);
        refused (read x (call 8 x shared) x);
        refused (read x x x);
        st.call_inference <- Term.Lossy;
        refused (read x prefix x);
        equal_int ~expected:0 (Term.depth st)
      in
      List.iter check
        [ Term.Reference; Term.Cached; Term.Native; Term.Projection ]);
  it "should share long blocked applications while checking the whole solution"
    (fun () ->
      let check eval_mode =
        let st = Term.create ~eval_mode () in
        let meta = Term.fresh_meta st in
        let x = Term.VRigid (0, []) in
        let blocked args =
          Term.VBlocked (Term.erased, Term.spine_of args, Term.rigid)
        in
        let rec tree = function
          | 0 -> x
          | n ->
              let child = tree (n - 1) in
              blocked [ child; child ]
        in
        let shared = tree 14 in
        let read args = Eval.quote_full_solution st meta 1 (blocked args) in
        let long last = read [ x; x; x; x; x; shared; shared; last ] in
        (match long x with
        | This (Term.App (Term.App (Term.App (_, left), right), Term.Var 0)) ->
            require (left == right) "duplicated a shared argument"
        | _ -> fail "missing argument");
        let refused = function
          | Null -> ()
          | This _ -> fail "unexpected full solution"
        in
        refused (long (Term.VFlex (meta, [])));
        refused (long (Term.VRigid (1, [])));
        refused (read [ x; x; x; x; x; x; x ]);
        let child = tree 1 in
        let paired prefix arg =
          read [ prefix; x; x; x; arg; shared; arg; shared ]
        in
        (match paired x x with
        | This
            (Term.App
              (Term.App (Term.App (Term.App (_, Term.Var 0), a), Term.Var 0), b))
          ->
            require (a == b) "duplicated an alternating proof"
        | _ -> fail "lost a proof parameter");
        refused (paired (Term.VRigid (1, [])) x);
        refused (paired x (Term.VFlex (meta, [])));
        refused (read [ x; x; x; x; x; child; Term.VLit (Term.Nat 0); child ]);
        refused (read [ x; child; x; child; x; x; x; x; x ]);
        refused (read [ x; x; x; x; child; x; child ]);
        refused (read [ child; child; x; x; x; x; x ]);
        refused (read [ child; child; x; x; x; x; x; x; x ]);
        (match read [ child; child; x; x; x; x; x; x ] with
        | This _ -> ()
        | Null -> fail "missed the last pair in the inspected prefix");
        let head = add st "f" set Term.Axiom in
        let pending = Term.fresh_meta st in
        let read_stuck blocker =
          let spine =
            Term.spine_of [ x; x; x; x; x; x; x; Term.VFlex (pending, []) ]
          in
          Eval.quote_full_solution st meta 1
            (Term.VBlocked (head, spine, blocker))
        in
        refused (read_stuck Term.rigid);
        refused (read_stuck (Term.undefined head));
        (match read_stuck pending with
        | This (Term.App (Term.App (_, Term.Var 0), Term.Meta id)) ->
            equal_int ~expected:pending id
        | _ -> fail "lost the blocking meta");
        st.call_inference <- Term.Lossy;
        refused (paired x x);
        refused (long x);
        equal_int ~expected:0 (Term.depth st)
      in
      List.iter check
        [ Term.Reference; Term.Cached; Term.Native; Term.Projection ]);
  it "should find the transport parent exactly where readback would" (fun () ->
      let check eval_mode =
        let st = Term.create ~eval_mode () in
        let b = Term.explicit "x" in
        let parent = Term.VRigid (1, []) and other = Term.VRigid (0, []) in
        let meta = Term.fresh_meta st in
        let head = add st "neutral" set Term.Axiom in
        let pending = Term.VFlex (meta, []) in
        let env =
          [ { Term.operand_raw = parent }; { Term.operand_raw = other } ]
        in
        let run expected value =
          assert_eq ~expected (Term.free_in 0 (Eval.quote st 2 value));
          assert_eq ~expected (Eval.mentions_parent st 1 value);
          equal_int ~expected:0 (Term.depth st)
        in
        let arg =
          [ Term.EProj (0, head); Term.EApp { Term.operand_raw = parent } ]
        in
        run true (Term.VRigid (0, arg));
        run true (Term.VDef (head, arg));
        run true (Term.VFlex (meta, arg));
        run true (Term.VBlocked (head, arg, meta));
        run false
          (Term.VCon
             ( head,
               [
                 { Term.operand_raw = other };
                 { Term.operand_raw = Term.VLit (Term.Nat 0) };
               ] ));
        run true
          (Term.VCon
             ( head,
               [ { Term.operand_raw = other }; { Term.operand_raw = parent } ]
             ));
        run false (Term.VLam (b, { Term.env; Term.body = Term.Var 0 }));
        run true
          (Term.VLam (b, { Term.env; Term.body = Term.Lam (b, Term.Var 2) }));
        run false (Term.VPi (b, other, { Term.env; Term.body = Term.Var 2 }));
        run true (Term.VPi (b, parent, { Term.env; Term.body = Term.Var 0 }));
        run true (Term.VPi (b, other, { Term.env; Term.body = Term.Var 1 }));
        let tactic = { b with Term.tactic = Some (Term.Var 0) } in
        run true
          (Term.VPi (tactic, other, { Term.env; Term.body = Term.Var 0 }));
        let levels =
          {
            b with
            Term.transport_levels = Term.Open_levels (Term.Var 0, Term.Var 0);
          }
        in
        run true
          (Term.VPi (levels, other, { Term.env; Term.body = Term.Var 0 }));
        run false (Term.VLam (tactic, { Term.env; Term.body = Term.Var 0 }));
        let universe =
          Term.VSort (Term.VUniverse (Term.VLevel (1, [ (pending, 2) ])))
        in
        run false universe;
        st.Term.metas.(meta).Term.solution <- Some parent;
        run true universe;
        run true (Term.VSort (Term.VStrict pending));
        run true (Term.VSort (Term.VProposition pending));
        st.metas.(meta).Term.solution <- None;
        run false universe
      in
      List.iter check
        [ Term.Reference; Term.Projection; Term.Cached; Term.Native ]);
  it "should observe pending solution metas without retaining a previous answer"
    (fun () ->
      let st = Term.create ~eval_mode:Term.Native () in
      let kept = Term.fresh_meta st and hole = Term.fresh_meta st in
      let pending id = id <> kept in
      let query v = Eval.readback_has_meta st 1 pending v in
      let b =
        { (Term.explicit "x") with Term.tactic = Some (Term.Meta hole) }
      in
      let head = add st "opaque" set Term.Axiom in
      let arg = Term.VFlex (hole, []) and general = Term.VFlex (kept, []) in
      let body =
        { Term.env = [ { Term.operand_raw = arg } ]; Term.body = Term.Var 0 }
      in
      assert_eq ~expected:false (query (Term.VPi (b, general, body)));
      assert_eq ~expected:true (query (Term.VPi (b, arg, body)));
      assert_eq ~expected:true
        (query (Term.VLam (b, { body with Term.body = Term.Var 1 })));
      assert_eq ~expected:false (query (Term.VBlocked (head, [], hole)));
      let sort = Term.VSort (Term.VStrict (Term.VLevel (0, [ (arg, 1) ]))) in
      let solution =
        Term.VCon
          ( head,
            [
              { Term.operand_raw = general };
              {
                Term.operand_raw =
                  Term.VDef
                    ( head,
                      [
                        Term.EProj (0, head);
                        Term.EApp { Term.operand_raw = sort };
                      ] );
              };
            ] )
      in
      assert_eq ~expected:true (query solution);
      st.Term.metas.(hole).Term.solution <- Some general;
      assert_eq ~expected:false (query solution);
      st.metas.(hole).Term.solution <- None;
      assert_eq ~expected:true (query solution);
      equal_int ~expected:0 (Term.depth st));
  it "should find possible calls before reading back a solved argument"
    (fun () ->
      let st = Term.create () in
      let f = add st "f" set Term.Axiom and g = add st "g" set Term.Axiom in
      let hole = Term.fresh_meta st in
      let query = Eval.readback_may_call st 1 (fun id -> id = f) in
      let call = Term.VDef (f, []) and other = Term.VDef (g, []) in
      assert_eq ~expected:true (query call);
      assert_eq ~expected:false (query other);
      assert_eq ~expected:true (query (Term.VBlocked (f, [], hole)));
      assert_eq ~expected:true
        (query (Term.VDef (g, [ Term.EApp { Term.operand_raw = call } ])));
      assert_eq ~expected:false (query (Term.VRigid (0, [ Term.EProj (0, f) ])));
      let b = { (Term.explicit "x") with Term.tactic = Some (Term.Def f) } in
      let under value =
        Term.VLam
          ( b,
            {
              Term.env = [ { Term.operand_raw = value } ];
              Term.body = Term.Var 1;
            } )
      in
      assert_eq ~expected:true (query (under call));
      assert_eq ~expected:false (query (under other));
      let pending = Term.VFlex (hole, []) in
      assert_eq ~expected:true (query pending);
      st.Term.metas.(hole).Term.solution <- Some other;
      assert_eq ~expected:false (query pending);
      st.metas.(hole).Term.solution <- Some call;
      assert_eq ~expected:true (query pending);
      equal_int ~expected:0 (Term.depth st));
  it "should share completed negative meta queries within one traversal"
    (fun () ->
      let st = Term.create ~eval_mode:Term.Cached () in
      let id = Term.fresh_meta st in
      let calls = ref 0 in
      let pending _ =
        incr calls;
        false
      in
      let arg = Term.VFlex (id, []) in
      let fields =
        List.init (Eval.Quoted.threshold + 40) (fun _ ->
            { Term.operand_raw = arg })
      in
      let solution = Term.VCon (0, fields) in
      assert_eq ~expected:false (Eval.readback_has_meta st 0 pending solution);
      equal_int ~expected:Eval.Quoted.threshold !calls;
      assert_eq ~expected:true
        (Eval.readback_has_meta st 0 (fun _ -> true) solution);
      equal_int ~expected:0 (Term.depth st));
  it "should respect readback depth when checking a transport parent" (fun () ->
      let st = Term.create ~eval_mode:Term.Native ~max_depth:1 () in
      raises ~expected:"nested parent query"
        ~matches:(function
          | Term.Resource_exhausted Term.Depth -> true | _ -> false)
        (fun () ->
          ignore
            (Eval.mentions_parent st 1
               (Term.VSort (Term.VUniverse (Term.VRigid (1, [])))))));
  it "should quote neutral applications in their original argument order"
    (fun () ->
      let st = Term.create () in
      let binder = Term.explicit "_" in
      let head =
        add st "opaque"
          (Term.Pi (binder, set, Term.Pi (binder, set, set)))
          Term.Axiom
      in
      let term =
        Term.App
          ( Term.App (Term.Def head, Term.Lit (Term.Nat 17)),
            Term.Lit (Term.Nat 25) )
      in
      assert_eq ~expected:term (normal st term));
  it "should reuse every environment suffix across variable gaps" (fun () ->
      let reject env n =
        raises ~expected:"unbound variable"
          ~matches:(function
            | Term.Internal "unbound variable" -> true | _ -> false)
          (fun () -> ignore (Eval.drop_variables env n))
      in
      for length = 0 to 17 do
        let env = cells (List.init length (fun i -> Term.VLit (Term.Nat i))) in
        let rec check n suffix =
          let actual = Eval.drop_variables env n in
          require (actual == suffix) "copied an environment suffix";
          match suffix with [] -> () | _ :: tail -> check (n + 1) tail
        in
        check 0 env;
        List.iter (reject env) [ min_int; -1; length + 1; length + 4; max_int ]
      done);
  it "should read variable runs with gaps, repetitions and nested arguments"
    (fun () ->
      let st = Term.create ~max_steps:0 ~max_depth:0 () in
      let env = List.init 80 (fun index -> Term.VLit (Term.Nat (index + 10))) in
      let head = add st "f" set Term.Axiom in
      let apply arguments =
        List.fold_left
          (fun fn argument -> Term.App (fn, argument))
          (Term.Def head) arguments
      in
      let check arguments =
        let expected =
          Term.VDef
            ( head,
              List.rev_map
                (fun term ->
                  Term.EApp { Term.operand_raw = Eval.eval st (cells env) term })
                arguments )
        in
        assert_eq ~expected (Eval.eval st (cells env) (apply arguments))
      in
      check (List.init 80 (fun i -> Term.Var (79 - i)));
      check
        [
          Term.Var 4;
          Term.Var 0;
          Term.Var 79;
          Term.Var 79;
          Term.Var 55;
          apply [ Term.Var 1; Term.Var 0 ];
          Term.Var 20;
          Term.Var 19;
          Term.Var 0;
          Term.Lit (Term.Nat 5);
        ];
      equal_int ~expected:0 (Term.depth st);
      List.iter
        (fun index ->
          raises ~expected:"unbound variable"
            ~matches:(function
              | Term.Internal "unbound variable" -> true | _ -> false)
            (fun () ->
              ignore
                (Eval.eval st (cells env)
                   (apply [ Term.Var index; Term.Var 79; Term.Var 0 ]))))
        [ 80; 100; -1 ]);
  it "should keep captured operand syntax scoped to its original binding"
    (fun () ->
      let st = Term.create () in
      let binder = Term.explicit "_" in
      let id = add st "capture" set (function_ ()) in
      install st id (Term.Bind (Term.Body (Term.Lam (binder, Term.Var 1))));
      let fn =
        Eval.eval st [] (Term.Lam (binder, Term.Lam (binder, Term.Var 1)))
      in
      let operand = { Term.env = []; Term.body = Term.Lit (Term.Nat 7) } in
      Eval.with_operand_capture st ~quotation:id ~return:None (fun () ->
          match
            Eval.apply_with_operand st fn (Term.VLit (Term.Nat 7)) operand
          with
          | Term.VLam (_, caller) -> (
              assert_eq ~expected:(Some operand)
                (Eval.captured_binding st caller.Term.env);
              match
                Eval.apply_global st id
                  (List.map (fun c -> Eval.force_operand st c) caller.env)
              with
              | Term.VLam (_, callee) ->
                  assert_eq ~expected:None
                    (Eval.captured_binding st callee.Term.env)
              | _ -> fail "expected the global to return a closure")
          | _ -> fail "expected the continuation to return a closure"))
