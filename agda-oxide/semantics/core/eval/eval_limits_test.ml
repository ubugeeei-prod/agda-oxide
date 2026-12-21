let require, equal_int, raises, assert_eq =
  Test.(require, equal_int, raises, assert_eq)

let set, add, naturals, numeral, normal =
  Eval_fixture_test.(set, add, naturals, numeral, normal)

let text_primitive, strict_call, exhausts_steps =
  Eval_fixture_test.(text_primitive, strict_call, exhausts_steps)

let register_depth it =
  it "should measure independent reads from the current depth block" (fun () ->
      let st = Term.create ~max_depth:1024 () in
      for _ = 1 to 257 do
        Term.enter st
      done;
      st.scope.depth_bound <- 900;
      Eval.with_record_lines st (fun () ->
          equal_int ~expected:511 st.scope.depth_bound;
          st.scope.depth_bound <- 760;
          Eval.with_record_lines st (fun () ->
              equal_int ~expected:760 st.scope.depth_bound));
      equal_int ~expected:900 st.scope.depth_bound;
      Term.restore_depth st 0;
      Eval.with_record_lines st (fun () ->
          equal_int ~expected:255 st.scope.depth_bound;
          st.scope.depth_bound <- 920);
      equal_int ~expected:920 st.scope.depth_bound);
  it "should propagate the depth peak even when a read is interrupted"
    (fun () ->
      let st = Term.create ~max_depth:300 () in
      raises ~expected:"depth budget"
        ~matches:(function
          | Term.Resource_exhausted Term.Depth -> true | _ -> false)
        (fun () ->
          Eval.with_record_lines st (fun () ->
              for _ = 1 to 301 do
                Term.enter st
              done));
      equal_int ~expected:511 st.scope.depth_bound;
      equal_int ~expected:(-1) st.scope.opening_at;
      Term.restore_depth st 0;
      Eval.with_record_lines st (fun () ->
          equal_int ~expected:255 st.scope.depth_bound);
      equal_int ~expected:511 st.scope.depth_bound);
  it "should ensure that evaluation is bounded" (fun () ->
      let st = Term.create ~max_steps:3 () in
      let _, zero, suc, plus = naturals st in
      raises ~expected:"step budget"
        ~matches:(function
          | Term.Resource_exhausted Term.Steps -> true | _ -> false)
        (fun () ->
          ignore
            (Eval.eval st []
               (Term.App
                  (Term.App (Term.Def plus, numeral zero suc 50), Term.Con zero))));
      let st = Term.create ~max_depth:8 () in
      let _, zero, suc, plus = naturals st in
      raises ~expected:"depth budget"
        ~matches:(function
          | Term.Resource_exhausted Term.Depth -> true | _ -> false)
        (fun () ->
          ignore
            (Eval.eval st []
               (Term.App
                  (Term.App (Term.Def plus, numeral zero suc 50), Term.Con zero)))));
  it "should count nested quotation against the depth budget" (fun () ->
      let identity = Term.Lam (Term.explicit "x", Term.Var 0) in
      let run limit =
        let st = Term.create ~max_depth:limit () in
        let quoted = normal st identity in
        assert_eq ~expected:identity quoted;
        equal_int ~expected:0 (Term.depth st)
      in
      raises ~expected:"depth budget"
        ~matches:(function
          | Term.Resource_exhausted Term.Depth -> true | _ -> false)
        (fun () -> run 1);
      run 2)

let register it =
  it "should keep the argument on an unknown or observed transport dependency"
    (fun () ->
      let st = Term.create () in
      let names, _ = Eval_fixture_test.transport_fixture st in
      let observe = add st "observe" set Term.Axiom in
      let zero = Term.VDef (names.endpoints.zero, []) in
      let binder = Term.explicit "x" in
      let env = Eval.Identity_environment.make 4 in
      let base = Eval.eval st [] (Term.Lam (binder, Term.Var 0)) in
      let line body =
        let codomain = { Term.env; body } in
        match
          Eval.transport_function st observe names 3 Term.zero_level
            (Term.Closed_levels (0, 1))
            zero base
            (`Fibrant (Term.VRigid (0, [])))
            codomain zero
        with
        | Term.VDef
            (_, [ _; _; Term.EApp { operand_raw = Term.VLam (_, c) }; _ ]) ->
            c
        | _ -> Test.fail "lost the result line"
      in
      let separate body =
        match (line body).Term.env with
        | [ { Term.operand_raw = Term.VLam (_, filler) }; _ ] ->
            equal_int ~expected:4 (List.length filler.Term.env)
        | _ -> Test.fail "dropped a possibly live argument"
      in
      let direct body =
        let c = line body in
        require
          (c.Term.env == Eval.Identity_environment.make 3)
          "copied the outer variables"
      in
      let rec nested n =
        if n = 0 then Term.Var 1 else Term.Lam (binder, nested (n - 1))
      in
      direct (Term.Var 1);
      direct (nested 63);
      separate (nested 64);
      separate (Term.Var 0);
      Eval.with_operand_capture st ~quotation:Term.erased ~return:None
        (fun () -> separate (Term.Var 1));
      let head = add st "head" set Term.Axiom in
      let rule =
        Term.add_rewrite_rule st
          {
            Term.proof = observe;
            head;
            uninvertible = false;
            patterns = [];
            arity = 0;
            variables = 0;
            rhs = Term.Def names.endpoints.one;
          }
      in
      Term.activate_rewrite_rules st [ rule ];
      separate (Term.Var 1);
      equal_int ~expected:0 (Term.depth st));
  it "should bound an identity environment at its first live slot" (fun () ->
      let check eval_mode =
        let st = Term.create ~eval_mode () in
        let binder = Term.explicit "i" in
        let env = Eval.Identity_environment.make 6 in
        let branch env body = Term.VLam (binder, { Term.env; body }) in
        let body = Term.App (Term.Var 3, Term.Var 5) in
        let read bound value level cost =
          let before = st.fuel in
          equal_int ~expected:level (bound st value);
          equal_int ~expected:cost (before - st.fuel);
          equal_int ~expected:0 st.depth
        in
        let live = Eval.transport_bound in
        read live (branch env (Term.Var 0)) 0 1;
        read live (branch env body) 4 2;
        read Eval.rigid_bound (branch env body) 6 2;
        (* An ordinary prefix can contribute more than the shared tail. *)
        let extra = { Term.operand_raw = Term.VRigid (11, []) } in
        read Eval.rigid_bound (branch (extra :: env) body) 12 3;
        (* The first variable alone cannot certify a copied list. *)
        let altered = [ List.hd env; extra ] in
        read live (branch altered (Term.App (Term.Var 1, Term.Var 2))) 12 3;
        read Eval.rigid_bound (branch (List.map Fun.id env) body) 6 7;
        (* The full-mask fallback must continue past all 63 mask bits. *)
        let large = Eval.Identity_environment.make 65 in
        let late = Term.Var 65 in
        read live (branch (large @ [ extra ]) late) 65 67;
        let high = { Term.operand_raw = Term.VRigid (80, []) } in
        read live (branch (large @ [ high ]) late) 81 67;
        Eval.with_record_lines st (fun () ->
            read live (branch env body) 4 2;
            read Eval.rigid_bound (branch env body) 6 2)
      in
      List.iter check
        [ Term.Reference; Term.Cached; Term.Projection; Term.Native ]);
  it "should charge the first read of a shared identity environment" (fun () ->
      let binder = Term.explicit "i" in
      let make size =
        let env = Eval.Identity_environment.make size in
        Term.VLam (binder, { Term.env; body = Term.Var 1 })
      in
      let check size =
        let st = Term.create ~max_steps:2 () in
        let value = make size in
        equal_int ~expected:size (Eval.rigid_bound st value);
        equal_int ~expected:0 st.fuel;
        let short = Term.create ~max_steps:1 () in
        exhausts_steps (fun () -> ignore (Eval.rigid_bound short value))
      in
      List.iter check [ 1; 2; 8; 16; 32; 64 ]);
  it "should charge a bare variable once at the caller's depth" (fun () ->
      let check eval_mode =
        let st = Term.create ~eval_mode ~max_steps:4 ~max_depth:256 () in
        let value = Term.VRigid (6, []) in
        for _ = 1 to 255 do
          Term.enter st
        done;
        Eval.with_record_lines st (fun () ->
            let fits size = Eval.component_fits Eval.engine st size value in
            assert_eq ~expected:false (fits 6);
            equal_int ~expected:511 st.scope.depth_bound;
            assert_eq ~expected:true (fits 7);
            equal_int ~expected:7 (Eval.rigid_bound st value);
            equal_int ~expected:7 (Eval.transport_bound st value);
            equal_int ~expected:255 (Term.depth st);
            equal_int ~expected:0 (Term.remaining_steps st);
            require (Option.is_none st.scope.bounds) "allocated a bounds table";
            exhausts_steps (fun () -> ignore (fits 7)));
        Term.restore_depth st 0
      in
      List.iter check
        [ Term.Reference; Term.Cached; Term.Projection; Term.Native ]);
  it "should check depth even for a bare variable" (fun () ->
      let st = Term.create ~max_steps:1 ~max_depth:0 () in
      raises ~expected:"depth budget"
        ~matches:(function
          | Term.Resource_exhausted Term.Depth -> true | _ -> false)
        (fun () ->
          ignore (Eval.component_fits Eval.engine st 1 (Term.VRigid (0, []))));
      equal_int ~expected:0 (Term.remaining_steps st);
      equal_int ~expected:0 (Term.depth st));
  it "should keep scratch local across a short bound walk" (fun () ->
      let st = Term.create () in
      let cell value = { Term.operand_raw = value } in
      let variable level = Term.VRigid (level, []) in
      let spine =
        [ Term.EProj (0, Term.erased); Term.EApp (cell (variable 6)) ]
      in
      let level =
        Term.VLevel (0, [ (variable 3, 0); (Term.VRigid (1, spine), 0) ])
      in
      let binder = Term.explicit "x" in
      let env = [ cell (variable 10); cell (variable 4) ] in
      let closure = Term.VLam (binder, { Term.env; body = Term.Var 2 }) in
      let value = Term.VCon (Term.erased, [ cell level; cell closure ]) in
      let iterations = 10_000 in
      let before = Term.remaining_steps st in
      Test.measure_allocation "short bound walks" ~iterations
        ~expected:(iterations * (11 + 7))
        (fun () ->
          let total = ref 0 in
          for _ = 1 to iterations do
            let exact = Eval.rigid_bound st value in
            let live = Eval.transport_bound st value in
            total := !total + exact + live
          done;
          !total);
      equal_int
        ~expected:(iterations * (8 + 7))
        (before - Term.remaining_steps st);
      equal_int ~expected:0 (Term.depth st));
  it "should match rebuilt natural arguments only for a live retained call"
    (fun () ->
      let module Retained = Eval.Limits.Retained in
      let check eval_mode =
        let st = Term.create ~eval_mode () in
        st.call_inference <- Term.Lossy;
        let nat i = Term.VLit (Term.Nat (Sys.opaque_identity i)) in
        let args a b = [ nat a; nat b ] in
        let result = nat 12 in
        let save () =
          Retained.save st ~epoch:st.retractions 1 (args 3 4) result
        in
        let hit xs =
          match Retained.find st 1 xs with
          | This value -> value == result
          | Null -> false
        in
        save ();
        let before = Term.remaining_steps st in
        assert_eq ~expected:true (hit (args 3 4));
        equal_int ~expected:6 (before - Term.remaining_steps st);
        assert_eq ~expected:false (hit (args 4 3));
        assert_eq ~expected:false (hit (args 3 5));
        assert_eq ~expected:false (hit [ nat 3 ]);
        assert_eq ~expected:false (hit [ nat 3; Term.VLit (Term.Float 4.) ]);
        st.depth <- st.max_depth - 256;
        assert_eq ~expected:false (hit (args 3 4));
        st.depth <- 0;
        let count = Term.meta_count st in
        ignore (Term.fresh_meta st);
        Term.retract st [] ~count;
        assert_eq ~expected:false (hit (args 3 4));
        save ();
        st.fuel <- 5;
        exhausts_steps (fun () -> ignore (hit (args 3 4)))
      in
      List.iter check
        [ Term.Reference; Term.Cached; Term.Projection; Term.Native ]);
  it "should bound a live retained call by its arguments" (fun () ->
      let check eval_mode =
        let st = Term.create ~eval_mode () in
        st.call_inference <- Term.Lossy;
        let tree level =
          Term.VCon
            ( Term.erased,
              List.init 256 (fun _ ->
                  { Term.operand_raw = Term.VRigid (level, []) }) )
        in
        let at level =
          Term.EApp { Term.operand_raw = Term.VRigid (level, []) }
        in
        let read bound value level cost =
          let before = Term.remaining_steps st in
          equal_int ~expected:level (bound st value);
          equal_int ~expected:cost (before - Term.remaining_steps st)
        in
        let live = Eval.transport_bound in
        Eval.with_record_lines st (fun () ->
            read live (tree 0) 1 257;
            (* The arguments bound the image of a closed definition. The
               fixture's image is wider only to show it stays unread. *)
            read live (Term.VCall (1, [ at 4 ], tree 6)) 5 2;
            read live (Term.VCall (1, [], tree 6)) 0 1;
            read live (Term.VCall (2, [ at 1; at 3 ], tree 6)) 4 3;
            (* A bare suspended field exposes its arguments. A retained
               call must still try to force this incomplete field. *)
            let arg = { Term.operand_raw = Term.VRigid (4, []) } in
            let field = Term.VField_transport (0, [ Term.EApp arg ]) in
            read live field 5 2;
            read live field 5 1;
            raises ~expected:"incomplete transported field"
              ~matches:(function Term.Internal _ -> true | _ -> false)
              (fun () -> ignore (live st (Term.VCall (1, [], field)))));
        (* Exact bounds still read the image, as independence tests need. *)
        read Eval.rigid_bound (Term.VCall (1, [ at 4 ], tree 6)) 7 257
      in
      List.iter check
        [ Term.Reference; Term.Cached; Term.Projection; Term.Native ]);
  it "should charge list conversion only for the visible text suffix" (fun () ->
      let run steps =
        let st = Term.create ~max_steps:steps () in
        let nil = add st "nil" set Term.Axiom
        and cons = add st "cons" set Term.Axiom in
        let to_list =
          text_primitive st "primStringToList"
            (Term.String_to_list { Term.nil; Term.cons })
        in
        let expected =
          Term.App
            ( Term.App (Term.Con cons, Term.Lit (Term.Character 0x732b)),
              Term.Con nil )
        in
        assert_eq ~expected
          (normal st (Term.App (to_list, Term.Lit (Term.Text ("xx猫", 2)))))
      in
      exhausts_steps (fun () -> run 19);
      run 20);
  it "should charge for a compacted string suffix" (fun () ->
      let run steps =
        let st = Term.create ~max_steps:steps () in
        let nothing = add st "nothing" set Term.Axiom in
        let just = add st "just" set Term.Axiom
        and pair = add st "pair" set Term.Axiom in
        let split =
          text_primitive st "primStringUncons"
            (Term.String_uncons { Term.nothing; Term.just; Term.pair })
        in
        let expected =
          Term.App
            ( Term.Con just,
              Term.App
                ( Term.App (Term.Con pair, Term.Lit (Term.Character 0x62)),
                  Term.Lit (Term.text "cd") ) )
        in
        assert_eq ~expected
          (normal st (Term.App (split, Term.Lit (Term.Text ("abcd", 1)))))
      in
      exhausts_steps (fun () -> run 2);
      run 3);
  it "should retry a binary text operation with either argument blocked"
    (fun () ->
      let st = Term.create () in
      let append = text_primitive st "primStringAppend" Term.String_append in
      let left = Term.fresh_meta st and right = Term.fresh_meta st in
      let input =
        Term.App (Term.App (append, Term.Meta left), Term.Meta right)
      in
      let blocker = function
        | Term.VBlocked (_, _, meta) -> meta
        | _ -> Term.rigid
      in
      let delayed = Eval.eval st [] input in
      equal_int ~expected:left (blocker delayed);
      st.Term.metas.(left).Term.solution <- Some (Term.VLit (Term.text "左"));
      let delayed = Eval.force st delayed in
      equal_int ~expected:right (blocker delayed);
      st.metas.(right).Term.solution <- Some (Term.VLit (Term.text "右"));
      assert_eq ~expected:(Term.VLit (Term.text "左右")) (Eval.force st delayed));
  it "should release the depth budget after a strict primitive returns"
    (fun () ->
      let st = Term.create ~max_depth:1 () in
      let nat, zero, _, _ = naturals st in
      let lemma =
        add st "primForceLemma" set
          (Term.Primitive (Term.Strict (Term.Force_lemma zero)))
      in
      let call =
        strict_call lemma (Term.Con zero)
          (Term.Lam (Term.explicit "n", Term.Def nat))
      in
      let run () =
        assert_eq ~expected:(Term.VCon (zero, [])) (Eval.eval st [] call)
      in
      run ();
      run ();
      equal_int ~expected:0 (Term.depth st));
  it "should charge a maximum for comparing unlike universe atoms" (fun () ->
      let run steps =
        let st = Term.create ~max_steps:steps () in
        let rigid = Term.VRigid (0, [])
        and flex = Term.VFlex (Term.fresh_meta st, []) in
        assert_eq
          ~expected:(Term.VLevel (0, [ (rigid, 0); (flex, 0) ]))
          (Eval.level_maximum st rigid flex)
      in
      exhausts_steps (fun () -> run 0);
      run 1);
  it "should quote the control characters using their canonical escapes"
    (fun () ->
      let st = Term.create () in
      let show = text_primitive st "primShowChar" Term.Show_char in
      List.iter
        (fun (scalar, spelling) ->
          assert_eq
            ~expected:(Term.Lit (Term.text spelling))
            (normal st (Term.App (show, Term.Lit (Term.Character scalar)))))
        [
          (7, "'\\a'"); (8, "'\\b'"); (11, "'\\v'"); (12, "'\\f'"); (13, "'\\r'");
        ]);
  it "should preserve propositions and reuse checked constant definitions"
    (fun () ->
      let st = Term.create () in
      let proposition =
        Term.Sort
          (Term.Proposition
             (Term.App (Term.Def Term.level_suc, Term.Def Term.level_zero)))
      in
      assert_eq ~expected:proposition (normal st proposition);
      let constant = Term.VLit (Term.Nat 42) in
      let id =
        add st "constant" set
          (Term.Function
             {
               Term.tree = None;
               Term.constant = Some constant;
               Term.builtin = None;
             })
      in
      assert_eq ~expected:constant (Eval.eval st [] (Term.Def id)));
  it "should preserve partial primitive calls as neutral applications"
    (fun () ->
      let st = Term.create () in
      let suffix =
        Term.App (Term.Def Term.level_max, Term.Def Term.level_zero)
      in
      assert_eq ~expected:suffix (normal st suffix);
      let equality = text_primitive st "primStringEquality" Term.String_equal in
      let partial = Term.App (equality, Term.Lit (Term.text "x")) in
      assert_eq ~expected:partial (normal st partial));
  it "should fail explicitly when invalid eliminations reach the kernel"
    (fun () ->
      let st = Term.create () in
      let literal = Term.VLit (Term.Nat 0) in
      let rejects expected action =
        raises ~expected
          ~matches:(function
            | Term.Internal actual -> actual = expected | _ -> false)
          action
      in
      rejects "applied a value that is not a function" (fun () ->
          ignore (Eval.apply st literal literal));
      rejects "projected a value that is not a record" (fun () ->
          ignore (Eval.project st literal 0 Term.erased));
      rejects "projection in an argument spine" (fun () ->
          ignore
            (Eval.apply st
               (Term.VDef (Term.level_suc, [ Term.EProj (0, Term.erased) ]))
               literal));
      let _, zero, _, _ = naturals st in
      rejects "constructor used as a definition" (fun () ->
          ignore
            (Eval.eval st [] (Term.App (Term.Def zero, Term.Lit (Term.Nat 0))))));
  it "should compare level atoms of any shape by their normal forms" (fun () ->
      let st = Term.create () in
      let _, zero, _, _ = naturals st in
      let binder = Term.explicit "x" in
      (* Without --level-universe, LevelUniv is Set; with it, the two
         differ. *)
      require
        (Eval.same_atom st (Term.VSort Term.VLevel_universe) Term.set_zero)
        "LevelUniv is Set by default";
      st.Term.level_universe <- true;
      (* Each value is built twice so that only normal forms can agree. *)
      let shapes =
        [
          (fun () -> Term.VSort (Term.VUniverse (Term.VLevel (0, []))));
          (fun () -> Term.VSort (Term.VProposition (Term.VLevel (1, []))));
          (fun () -> Term.VSort (Term.VOmega 2));
          (fun () -> Term.VSort (Term.VStrict (Term.VLevel (0, []))));
          (fun () -> Term.VSort (Term.VStrict_omega 1));
          (fun () -> Term.VSort (Term.VProposition_omega 0));
          (fun () -> Term.VSort Term.VInterval_universe);
          (fun () -> Term.VSort Term.VLevel_universe);
          (fun () -> Term.VLit (Term.Nat 3));
          (fun () -> Term.VCon (zero, []));
          (fun () ->
            Term.VPi
              ( binder,
                Term.VSort (Term.VUniverse (Term.VLevel (0, []))),
                { Term.env = []; Term.body = Term.Var 0 } ));
          (fun () ->
            Term.VLam (binder, { Term.env = []; Term.body = Term.Var 0 }));
        ]
      in
      List.iteri
        (fun index make ->
          List.iteri
            (fun other make_other ->
              assert_eq ~expected:(index = other)
                (Eval.same_atom st (make ()) (make_other ())))
            shapes)
        shapes;
      (* Quoting a sort value gives back the sort it stands for. *)
      List.iter
        (fun (value, term) ->
          assert_eq ~expected:term (Eval.quote st 0 value);
          let meta = Term.fresh_meta st in
          let pending = Term.VFlex (meta, []) in
          assert_eq ~expected:(Term.Meta meta) (Eval.quote st 0 pending);
          st.metas.(meta).Term.solution <- Some value;
          assert_eq ~expected:term (Eval.quote st 0 pending))
        [
          (Term.VSort (Term.VOmega 2), Term.Sort (Term.Omega 2));
          (Term.VSort (Term.VStrict_omega 1), Term.Sort (Term.Strict_omega 1));
          ( Term.VSort (Term.VProposition_omega 0),
            Term.Sort (Term.Proposition_omega 0) );
          (Term.VSort Term.VInterval_universe, Term.Sort Term.Interval_universe);
          (Term.VSort Term.VLevel_universe, Term.Sort Term.Level_universe);
          (Term.VSort Term.VSize_universe, Term.Sort Term.Size_universe);
        ])
