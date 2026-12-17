let require, equal_int, raises, fail, assert_eq =
  Test.(require, equal_int, raises, fail, assert_eq)

let cells, set, add, datatype, complete =
  Eval_fixture_test.(cells, set, add, datatype, complete)

let install, function_, naturals, normal, booleans =
  Eval_fixture_test.(install, function_, naturals, normal, booleans)

let register it =
  it
    "should keep outer variables and the fresh point separate from the \
     transported argument" (fun () ->
      let check eval_mode =
        let st = Term.create ~eval_mode () in
        let names, _ = Eval_fixture_test.transport_fixture st in
        let observe = add st "observe" set Term.Axiom in
        let identity =
          Eval.eval st [] (Term.Lam (Term.explicit "f", Term.Var 0))
        in
        let zero = Term.VDef (names.endpoints.zero, []) in
        let rigid i = Term.VRigid (i, []) in
        let constant value =
          Term.VLam
            ( Term.explicit "j",
              { Term.env = cells [ value ]; body = Term.Var 1 } )
        in
        let check size mode =
          st.call_inference <- mode;
          let outer = List.init size (fun i -> rigid (size - i - 1)) in
          let point = rigid size and arg = rigid (size + 1) in
          let read = Eval.quote st (size + 2) in
          let test domain body =
            let family i = { Term.env = cells (i :: outer); body } in
            let fill i =
              match domain with
              | `Interval -> arg
              | `Fibrant a ->
                  Eval.apply_global st observe
                    [ constant Term.zero_level; constant a; i; arg ]
            in
            match
              Eval.transport_function st observe names size Term.zero_level
                (Term.Closed_levels (0, 1))
                zero identity domain (family point) arg
            with
            | Term.VDef (_, [ Term.EApp base; _; Term.EApp line; _ ]) ->
                assert_eq
                  ~expected:(read (fill zero))
                  (read (Eval.force_operand st base));
                let line = Eval.force_operand st line in
                List.iter
                  (fun i ->
                    let expected = Eval.instantiate st (family i) (fill i) in
                    assert_eq ~expected:(read expected)
                      (read (Eval.apply st line i)))
                  [ zero; point ];
                line
            | _ -> fail "missing transport result"
          in
          let f = Term.Def observe in
          let pair x y = Term.App (Term.App (f, x), y) in
          let nested =
            Term.Lam
              ( Term.explicit "z",
                pair
                  (pair (Term.Var 1) (Term.Var 2))
                  (pair (Term.Var 3) (Term.Var (size + 2))) )
          in
          let domain = `Fibrant (rigid 0) in
          ignore (test `Interval nested);
          ignore (test domain nested);
          let p =
            {
              (Term.explicit "p") with
              Term.transport_levels = Term.Open_levels (Term.Var 0, Term.Var 2);
            }
          in
          ignore (test domain (Term.Pi (p, Term.Var 1, Term.Var 0)));
          ignore (test domain (Term.Var (size + 1)));
          equal_int ~expected:0 (Term.depth st)
        in
        List.iter
          (fun mode ->
            check 3 mode;
            check 65 mode)
          [ Term.Unique; Term.Lossy; Term.Marked Term.Inference_ids.empty ]
      in
      List.iter check
        [ Term.Reference; Term.Cached; Term.Projection; Term.Native ]);
  it "should close dependent transport lines without expanding fixed evidence"
    (fun () ->
      let check eval_mode =
        let st = Term.create ~eval_mode () in
        let names, _ = Eval_fixture_test.transport_fixture st in
        let observe = add st "observe" set Term.Axiom in
        let _, join, _ = Eval_fixture_test.glue_fixture st in
        let tree = Eval_fixture_test.shared_tree st join in
        let binder = Term.explicit "x" in
        let outer = Term.VRigid (0, []) and point = Term.VRigid (1, []) in
        let endpoint n = Term.VDef (n, []) in
        let zero = endpoint names.endpoints.zero
        and one = endpoint names.endpoints.one in
        let body =
          Term.App
            ( Term.App (Term.App (Term.Def observe, Term.Var 3), Term.Var 1),
              Term.Var 0 )
        in
        let closure =
          {
            Term.env =
              cells
                [
                  point;
                  outer;
                  Term.VLam
                    (binder, { Term.env = cells [ outer ]; body = tree 8 });
                ];
            body;
          }
        in
        let identity = Eval.eval st [] (Term.Lam (binder, Term.Var 0)) in
        let result () =
          Eval.transport_function st observe names 1 Term.zero_level
            Term.Unknown_levels zero identity `Interval closure one
        in
        let second () =
          Eval.transport_second st observe names 1 zero Term.zero_level point
            Term.zero_level
            (Term.VLam (binder, closure))
            outer one
        in
        let move mode run =
          st.call_inference <- mode;
          let before = Term.remaining_steps st in
          match run () with
          | Term.VDef (_, [ _; _; Term.EApp line; _ ]) ->
              (before - Term.remaining_steps st, Eval.force_operand st line)
          | _ -> fail "missing result line"
        in
        let compare run =
          let slow, ordinary =
            move (Term.Marked Term.Inference_ids.empty) run
          in
          let fast, closed = move Term.Lossy run in
          require (fast < slow) "expanded the independent evidence";
          List.iter
            (fun at ->
              let read line = Eval.quote st 2 (Eval.apply st line at) in
              assert_eq ~expected:(read ordinary) (read closed))
            [ zero; one; point ];
          equal_int ~expected:0 (Term.depth st)
        in
        compare result;
        compare second
      in
      List.iter check
        [ Term.Reference; Term.Cached; Term.Projection; Term.Native ]);
  it
    "should keep a shared family in a transported path, record or record domain"
    (fun () ->
      let check eval_mode =
        let st = Term.create ~eval_mode () in
        let names, transp = Eval_fixture_test.transport_fixture st in
        let path = add st "PathP" set Term.Axiom in
        st.faces <- { st.faces with path };
        let pair = add st "Pair" set (datatype ~record:true ~parameters:4 ()) in
        complete st pair [||] [||];
        let _, join, _ = Eval_fixture_test.glue_fixture st in
        let tree = Eval_fixture_test.shared_tree st join in
        let base = Term.VRigid (0, []) and extent = Term.VRigid (1, []) in
        let point = Term.VRigid (2, []) in
        let binder = Term.explicit "x" in
        let field id height =
          let family =
            Term.VLam (binder, { Term.env = cells [ base ]; body = tree height })
          in
          Eval.apply_global st id [ Term.zero_level; family; base; point ]
        in
        let arrow height =
          let env = cells (List.init 63 (fun _ -> point)) in
          let family = Term.VLam (binder, { Term.env; body = Term.Var 1 }) in
          let domain =
            Eval.apply_global st pair
              [ Term.zero_level; family; field pair height; point ]
          in
          Term.VPi (binder, domain, { Term.env; body = Term.Var 1 })
        in
        let move arg =
          let start = Term.remaining_steps st in
          let value =
            Eval.transport_field st transp 2 extent Term.zero_level arg
              { Term.operand_raw = base }
          in
          let cost = start - Term.remaining_steps st in
          equal_int ~expected:0 (Term.depth st);
          match value with
          | Term.VDef
              (id, [ Term.EApp _; Term.EApp _; Term.EApp line; Term.EApp _ ]) ->
              equal_int ~expected:transp id;
              (cost, Eval.force_operand st line)
          | _ -> fail "expected a neutral field transport"
        in
        let compare head make =
          let arg = make 9 in
          let cost, line = move arg in
          let small, _ = move (make 0) in
          equal_int ~expected:small cost;
          (Term.global st head).sealed <- true;
          let ordinary, expected = move arg in
          (Term.global st head).sealed <- false;
          require (cost < ordinary) "expanded the independent family";
          List.iter
            (fun at ->
              let read line = Eval.quote st 3 (Eval.apply st line at) in
              assert_eq ~expected:(read expected) (read line))
            [
              Term.VDef (names.endpoints.zero, []);
              Term.VDef (names.endpoints.one, []);
              point;
            ]
        in
        compare path (field path);
        compare pair (field pair);
        compare pair arrow;
        let partial = Eval.apply_global st pair [ point ] in
        let _, ordinary = move partial in
        assert_eq ~expected:(Eval.abstract_line st 2 partial) ordinary
      in
      List.iter check
        [ Term.Reference; Term.Projection; Term.Cached; Term.Native ]);
  it
    "should project a solved meta from consecutive variables without allocating"
    (fun () ->
      let st = Term.create ~max_depth:1 ~max_steps:0 () in
      let id = Term.fresh_meta st in
      let b = Term.explicit "_" in
      st.Term.metas.(id).Term.solution <-
        Some
          (Eval.eval st []
             (Term.Lam (b, Term.Lam (b, Term.Lam (b, Term.Var 1)))));
      let env =
        Sys.opaque_identity
          [
            Term.VRigid (0, []);
            Term.VRigid (1, []);
            Term.VRigid (2, []);
            Term.VRigid (3, []);
          ]
      in
      let call =
        Term.App
          ( Term.App (Term.App (Term.Meta id, Term.Var 3), Term.Var 2),
            Term.Var 1 )
      in
      let expected = List.nth env 2 in
      let env = cells env in
      let iterations = 100_000 in
      Test.measure_allocation "meta_argument_run" ~iterations
        ~expected:iterations (fun () ->
          let hits = ref 0 in
          for _ = 1 to iterations do
            if Eval.eval st env call == expected then incr hits
          done;
          !hits));
  it "should project a supplied or captured record in a solved meta" (fun () ->
      let st = Term.create ~max_depth:1 ~max_steps:0 () in
      let id = Term.fresh_meta st and pending = Term.fresh_meta st in
      let b = Term.explicit "_" in
      let first = Term.VRigid (12, []) and second = Term.VRigid (15, []) in
      let pair =
        Term.VCon
          (0, [ { Term.operand_raw = second }; { Term.operand_raw = first } ])
      in
      let env =
        [
          { Term.operand_raw = Term.VLit (Term.Nat 0) };
          { Term.operand_raw = pair };
          { Term.operand_raw = Term.VFlex (pending, []) };
          { Term.operand_raw = Term.VLit (Term.Nat 9) };
        ]
      in
      let captured =
        [
          Term.VCon
            (0, [ { Term.operand_raw = first }; { Term.operand_raw = second } ]);
        ]
      in
      let call = Term.App (Term.App (Term.Meta id, Term.Var 2), Term.Var 1) in
      let solve index =
        st.Term.metas.(id).Term.solution <-
          Some
            (Eval.eval st (cells captured)
               (Term.Lam (b, Term.Lam (b, Term.Proj (Term.Var index, 0, id)))))
      in
      solve 0;
      require (Eval.eval st env call == first) "lost the supplied field";
      let iterations = 100_000 in
      Test.measure_allocation "meta_record_field" ~iterations
        ~expected:iterations (fun () ->
          let hits = ref 0 in
          for _ = 1 to iterations do
            if Eval.eval st env call == first then incr hits
          done;
          !hits);
      solve 2;
      require (Eval.eval st env call == second) "lost the captured field";
      solve 1;
      let blocked = Eval.eval st env call in
      assert_eq ~expected:(Term.VFlex (pending, [ Term.EProj (0, id) ])) blocked;
      st.metas.(pending).Term.solution <- Some pair;
      require (Eval.force st blocked == first) "lost the projected blocker";
      equal_int ~expected:0 (Term.remaining_steps st);
      equal_int ~expected:0 (Term.depth st);
      solve 3;
      raises ~expected:"unbound captured record"
        ~matches:(function
          | Term.Internal "unbound variable" -> true | _ -> false)
        (fun () -> ignore (Eval.eval st env call)));
  it "should select a record directly from a saturated variable run" (fun () ->
      let iterations = 100_000 in
      let st =
        Term.create ~eval_mode:Term.Native ~max_steps:(iterations + 3)
          ~max_depth:1 ()
      in
      let id = add st "first" set (function_ ()) in
      let tree =
        Term.Bind
          (Term.Bind (Term.Bind (Term.Body (Term.Proj (Term.Var 0, 0, id)))))
      in
      install st id tree;
      (Term.global st id).Term.call_plan <- Term.compile_call tree;
      let field = Term.VRigid (7, []) in
      let env =
        [
          { Term.operand_raw = Term.VLit (Term.Nat 11) };
          { Term.operand_raw = Term.VCon (0, [ { Term.operand_raw = field } ]) };
          { Term.operand_raw = Term.VLit (Term.Nat 2) };
          { Term.operand_raw = Term.VLit (Term.Nat 3) };
          { Term.operand_raw = Term.VLit (Term.Nat 4) };
        ]
      in
      let call =
        Term.App
          (Term.App (Term.App (Term.Def id, Term.Var 3), Term.Var 2), Term.Var 1)
      in
      Test.measure_allocation "saturated_field_run" ~iterations
        ~expected:iterations (fun () ->
          let hits = ref 0 in
          for _ = 1 to iterations do
            if Eval.eval st env call == field then incr hits
          done;
          !hits);
      equal_int ~expected:3 (Term.remaining_steps st);
      install st id (Term.Bind (Term.Bind (Term.Bind (Term.Body (Term.Var 1)))));
      assert_eq ~expected:(Term.VLit (Term.Nat 2)) (Eval.eval st env call);
      install st id tree;
      require (Eval.eval st env call == field) "lost the restored projection";
      equal_int ~expected:0 (Term.depth st));
  it "should evaluate a selected constructor alias with the original surplus"
    (fun () ->
      let trial mode =
        let store = Term.create ~eval_mode:mode () in
        let n, z, successor, _ = naturals store in
        let head = add store "observe" set (function_ ()) in
        let marker = Term.VRigid (9, []) in
        let identity =
          Eval.eval store [] (Term.Lam (Term.explicit "x", Term.Var 0))
        in
        let check fields body surplus fuel =
          let constructor = if fields = [] then z else successor in
          let env =
            [
              { Term.operand_raw = Term.VCon (constructor, fields) };
              { Term.operand_raw = marker };
            ]
          in
          let subtree = Term.Bound (Term.Var 0, Term.Body body) in
          let split =
            Term.Split
              {
                slot = 1;
                data = n;
                branches = [: Some (0, subtree); Some (1, subtree) :];
                index_refinements = None;
              }
          in
          let observe tree env size =
            let state = Term.fork store ~fuel in
            let result =
              try Ok (Eval.run state head tree env size surplus surplus)
              with (Term.Internal _ | Term.Resource_exhausted _) as exn ->
                Error exn
            in
            (result, Term.remaining_steps state, Term.depth state)
          in
          let expected =
            observe subtree
              (Eval.push_fields fields env)
              (2 + List.length fields)
          in
          let actual = observe split env 2 in
          assert_eq ~expected actual;
          let result, _, _ = actual in
          (match (body, result) with
          | Term.Lam _, Ok (Term.VLam (_, closure)) ->
              require
                (Eval.drop_variables closure.Term.env (1 + List.length fields)
                == env)
                "lost the branch environment suffix";
              require (closure.env != env)
                "reused the outer binding as the alias"
          | _ -> ());
          result
        in
        List.iter
          (fun body ->
            ignore (check [ { Term.operand_raw = marker } ] body [] 1);
            ignore (check [] body [] 1);
            ignore (check [ { Term.operand_raw = marker } ] body [] 0))
          [
            Term.Var 0;
            Term.Var 1;
            Term.Var 2;
            Term.Var 7;
            Term.Con z;
            Term.Lit (Term.Nat 5);
            Term.Def Term.erased;
            Term.Lam (Term.explicit "x", Term.Var 2);
          ];
        assert_eq ~expected:(Ok marker)
          (check [ { Term.operand_raw = identity } ] (Term.Var 0) [ marker ] 1);
        ignore
          (check
             [
               { Term.operand_raw = marker };
               { Term.operand_raw = Term.VLit (Term.Nat 2) };
             ]
             (Term.Var 3) [] 1)
      in
      List.iter trial
        [ Term.Reference; Term.Cached; Term.Native; Term.Projection ]);
  it "should return the selected constructor field without a branch environment"
    (fun () ->
      let iterations = 100_000 in
      let st = Term.create ~max_steps:iterations () in
      let nat, _, suc, id = naturals st in
      let value = Term.VRigid (3, []) in
      let env =
        [
          {
            Term.operand_raw = Term.VCon (suc, [ { Term.operand_raw = value } ]);
          };
        ]
      in
      let tree =
        Term.Split
          {
            slot = 0;
            data = nat;
            branches =
              [:
                None; Some (1, Term.Bound (Term.Var 0, Term.Body (Term.Var 0)));
              :];
            index_refinements = None;
          }
      in
      Test.measure_allocation "constructor_alias" ~iterations
        ~expected:iterations (fun () ->
          let hits = ref 0 in
          for _ = 1 to iterations do
            if Eval.run st id tree env 1 [] [] == value then incr hits
          done;
          !hits);
      equal_int ~expected:0 (Term.remaining_steps st));
  it "should dispatch only current Boolean family trees" (fun () ->
      let st = Term.create ~eval_mode:Term.Cached ~max_depth:2 () in
      let bool, first, second = booleans st in
      Term.bind_boolean st ~value:true first;
      Term.bind_boolean st ~value:false second;
      let left = add st "Left" set Term.Axiom in
      let right = add st "Right" set Term.Axiom in
      let type_ = Term.Pi (Term.explicit "b", Term.Def bool, set) in
      let id = add st "F" type_ (function_ ()) in
      let fn = Term.global st id in
      let family a b =
        Term.Bind
          (Term.Split
             {
               slot = 0;
               data = bool;
               index_refinements = None;
               branches =
                 [:
                   Some (0, Term.Body (Term.Def a));
                   Some (0, Term.Body (Term.Def b));
                 :];
             })
      in
      let tree = family left right in
      install st id tree;
      let hits state =
        match state.Term.evaluation with
        | Term.Families c -> c.Term.hits
        | _ -> assert false
      in
      let check state constructor target count =
        let before = Term.remaining_steps state in
        assert_eq
          ~expected:(Term.VDef (target, []))
          (Eval.eval state [] (Term.App (Term.Def id, Term.Con constructor)));
        equal_int ~expected:count (hits state);
        equal_int ~expected:(before - 1) (Term.remaining_steps state);
        equal_int ~expected:0 (Term.depth state)
      in
      check st first left 0;
      fn.Term.call_plan <- Term.compile_call tree;
      check st first left 1;
      check st second right 2;
      check (Term.fork st ~fuel:1) second right 1;
      fn.type_ <- set;
      check st second right 2;
      fn.type_ <- type_;
      install st id (family right left);
      check st second left 2;
      install st id tree;
      fn.call_plan <- Term.compile_call tree;
      check st first left 3;
      let rule =
        Term.add_rewrite_rule st
          {
            Term.proof = id;
            Term.head = first;
            Term.uninvertible = false;
            Term.patterns = [];
            Term.arity = 0;
            Term.variables = 0;
            Term.rhs = Term.Con second;
          }
      in
      Term.activate_rewrite_rules st [ rule ];
      let shallow = Term.fork st ~fuel:2 in
      Term.enter shallow;
      raises ~expected:"rewrite depth"
        ~matches:(function
          | Term.Resource_exhausted Term.Depth -> true | _ -> false)
        (fun () ->
          ignore (Eval.apply_global shallow id [ Term.VCon (first, []) ]));
      assert_eq
        ~expected:(Term.VDef (right, []))
        (Eval.apply_global st id [ Term.VCon (first, []) ]);
      equal_int ~expected:3 (hits st))

let register_eta it =
  it "should ensure that an eta record split never blocks" (fun () ->
      let st = Term.create () in
      let pair = add st "Pair" set (datatype ~record:true ~eta:true ()) in
      let field_type = set in
      let mk =
        add st "_,_"
          (Term.Pi
             ( Term.explicit "a",
               field_type,
               Term.Pi (Term.explicit "b", field_type, Term.Def pair) ))
          (Term.Constructor
             {
               Term.datatype = pair;
               Term.ordinal = 0;
               Term.parameters = 0;
               Term.fields = 2;
               Term.index_fields = None;
             })
      in
      let fst =
        add st "fst"
          (Term.Pi (Term.explicit "p", Term.Def pair, field_type))
          (function_ ())
      in
      let snd =
        add st "snd"
          (Term.Pi (Term.explicit "p", Term.Def pair, field_type))
          (function_ ())
      in
      install st fst (Term.Bind (Term.Body (Term.Proj (Term.Var 0, 0, fst))));
      install st snd (Term.Bind (Term.Body (Term.Proj (Term.Var 0, 1, snd))));
      complete st pair [| mk |] [| fst; snd |];
      let values =
        Term.App
          (Term.App (Term.Con mk, Term.Def pair), Term.Def Term.level_type)
      in
      assert_eq ~expected:(Term.Def pair)
        (normal st (Term.App (Term.Def fst, values)));
      assert_eq ~expected:(Term.Def Term.level_type)
        (normal st (Term.App (Term.Def snd, values)));
      let swap =
        add st "swap"
          (Term.Pi (Term.explicit "p", Term.Def pair, Term.Def pair))
          (function_ ())
      in
      (* swap (a , b) = b , a *)
      install st swap
        (Term.Bind
           (Term.Split
              {
                slot = 0;
                data = pair;
                index_refinements = None;
                branches =
                  [:
                    Some
                      ( 2,
                        Term.Body
                          (Term.App
                             (Term.App (Term.Con mk, Term.Var 0), Term.Var 1))
                      );
                  :];
              }));
      let variable = Term.VRigid (0, []) in
      (match
         Eval.eval st (cells [ variable ])
           (Term.App (Term.Def swap, Term.Var 0))
       with
      | Term.VCon
          ( constructor,
            [
              { Term.operand_raw = Term.VRigid (0, [ Term.EProj (0, _) ]) };
              { Term.operand_raw = Term.VRigid (0, [ Term.EProj (1, _) ]) };
            ] ) ->
          equal_int ~expected:mk constructor
      | _ -> fail "a split on a variable of an eta record did not project");
      (* An irrelevant field holds the one erased value, so nothing is projected
     for it. *)
      (match (Term.global st pair).Term.definition with
      | Term.Datatype info -> info.Term.irrelevant <- [| false; true |]
      | _ -> fail "not a datatype");
      match
        Eval.eval st (cells [ variable ]) (Term.App (Term.Def swap, Term.Var 0))
      with
      | Term.VCon
          ( _,
            [
              { Term.operand_raw = Term.VRigid (0, [ Term.EProj (0, _) ]) };
              { Term.operand_raw = Term.VDef (value, []) };
            ] ) ->
          equal_int ~expected:Term.erased value
      | _ -> fail "an irrelevant field was projected")
