let describe, require, equal_int = Test.(describe, require, equal_int)
let raises, fail, assert_eq = Test.(raises, fail, assert_eq)
let cells values = List.map (fun value -> { Term.operand_raw = value }) values

let () =
  describe "eval" @@ fun it ->
  let set = Term.Sort (Term.Universe (Term.Def Term.level_zero)) in

  let add st name type_ definition =
    Term.add_global st ~name ~type_ ~type_value:(Eval.eval st [] type_)
      definition
  in

  let datatype ?(record = false) ?(eta = false) ?(parameters = 0) () =
    Term.Datatype
      {
        Term.parameters;
        Term.indices = 0;
        Term.constructors = [||];
        Term.record;
        Term.eta;
        Term.projections = [||];
        Term.transport_parameters = [||];
        Term.irrelevant = [||];
        Term.positive = [||];
        Term.defined = false;
      }
  in

  let complete st data constructors projections =
    match (Term.global st data).Term.definition with
    | Term.Datatype info ->
        info.Term.constructors <- constructors;
        info.projections <- projections;
        info.defined <- true
    | _ -> fail "not a datatype"
  in

  let install st id tree =
    match (Term.global st id).Term.definition with
    | Term.Function fn -> fn.Term.tree <- Some tree
    | _ -> fail "not a function"
  in

  let function_ () =
    Term.Function
      { Term.tree = None; Term.constant = None; Term.builtin = None }
  in

  (* ℕ with zero and suc, and addition by cases on its first argument. *)
  let naturals st =
    let nat = add st "ℕ" set (datatype ()) in
    let zero =
      add st "zero" (Term.Def nat)
        (Term.Constructor
           {
             Term.datatype = nat;
             Term.ordinal = 0;
             Term.parameters = 0;
             Term.fields = 0;
             Term.index_fields = None;
           })
    in
    let suc =
      add st "suc"
        (Term.Pi (Term.explicit "n", Term.Def nat, Term.Def nat))
        (Term.Constructor
           {
             Term.datatype = nat;
             Term.ordinal = 1;
             Term.parameters = 0;
             Term.fields = 1;
             Term.index_fields = None;
           })
    in
    complete st nat [| zero; suc |] [||];
    let plus =
      add st "_+_"
        (Term.Pi
           ( Term.explicit "m",
             Term.Def nat,
             Term.Pi (Term.explicit "n", Term.Def nat, Term.Def nat) ))
        (function_ ())
    in
    install st plus
      (Term.Bind
         (Term.Bind
            (Term.Split
               {
                 slot = 0;
                 data = nat;
                 index_refinements = None;
                 branches =
                   [:
                     Some (0, Term.Body (Term.Var 0));
                     Some
                       ( 1,
                         Term.Body
                           (Term.App
                              ( Term.Con suc,
                                Term.App
                                  ( Term.App (Term.Def plus, Term.Var 0),
                                    Term.Var 1 ) )) );
                   :];
               })));
    (nat, zero, suc, plus)
  in

  let rec numeral zero suc count =
    if count = 0 then Term.Con zero
    else Term.App (Term.Con suc, numeral zero suc (count - 1))
  in

  let normal st term = Eval.quote st 0 (Eval.eval st [] term) in

  let booleans st =
    let bool = add st "Bool" set (datatype ()) in
    let constructor name ordinal =
      add st name (Term.Def bool)
        (Term.Constructor
           {
             Term.datatype = bool;
             Term.ordinal;
             Term.parameters = 0;
             Term.fields = 0;
             Term.index_fields = None;
           })
    in
    let true_ = constructor "true" 0 in
    let false_ = constructor "false" 1 in
    complete st bool [| true_; false_ |] [||];
    (bool, true_, false_)
  in

  it "should return call arguments and constructor fields through slot aliases"
    (fun () ->
      let trial mode =
        let st = Term.create ~eval_mode:mode () in
        let nat, zero, suc, _ = naturals st in
        Term.bind_naturals st ~zero ~suc;
        let fn = add st "select" set (function_ ()) in
        (* Split on an alias of the first argument. Bind the last argument
         only after the split. The successor field precedes the old slots. *)
        let split yes =
          Term.Bind
            (Term.Bound
               ( Term.Var 0,
                 Term.Bind
                   (Term.Split
                      {
                        slot = 1;
                        data = nat;
                        index_refinements = None;
                        branches =
                          [:
                            Some (0, Term.Bind (Term.Body (Term.Var 0)));
                            Some
                              ( 1,
                                Term.Bind
                                  (Term.Bound
                                     (Term.Var 1, Term.Body (Term.Var yes))) );
                          :];
                      }) ))
        in
        install st fn (split 0);
        let num n = Term.VLit (Term.Nat n) in
        let apply s x = Eval.apply_global s fn [ x; num 8; num 42 ] in
        let before = Term.remaining_steps st in
        let values =
          List.map (apply st)
            [
              num 0;
              num 18;
              Term.VCon (suc, [ { Term.operand_raw = num 9 } ]);
              Term.VCon (zero, []);
            ]
        in
        assert_eq ~expected:(List.map num [ 42; 17; 9; 42 ]) values;
        equal_int ~expected:4 (before - Term.remaining_steps st);
        let hits_before = Term.projection_hits st in
        let original = Term.fork st ~fuel:8 in
        equal_int ~expected:0 (Term.projection_hits original);
        install st fn (split 1);
        assert_eq ~expected:(num 42) (apply st (num 18));
        assert_eq ~expected:(num 17) (apply original (num 18));
        let neutral = Term.VRigid (0, []) in
        let misses = [ Eval.apply_global st fn [ num 0 ]; apply st neutral ] in
        equal_int
          ~expected:(if mode = Term.Projection then 4 else 0)
          hits_before;
        equal_int
          ~expected:(if mode = Term.Projection then 5 else 0)
          (Term.projection_hits st);
        let call =
          Term.App
            ( Term.App
                ( Term.App (Term.Def fn, Term.Lit (Term.Nat 18)),
                  Term.Lit (Term.Nat 8) ),
              Term.Lit (Term.Nat 42) )
        in
        assert_eq ~expected:(num 42) (Eval.eval st [] call);
        equal_int
          ~expected:(if mode = Term.Projection then 6 else 0)
          (Term.projection_hits st);
        st.Term.fuel <- 0;
        raises ~expected:"body step"
          ~matches:(function
            | Term.Resource_exhausted Term.Steps -> true | _ -> false)
          (fun () -> ignore (apply st (num 0)));
        st.depth <- st.max_depth;
        raises ~expected:"call depth"
          ~matches:(function
            | Term.Resource_exhausted Term.Depth -> true | _ -> false)
          (fun () -> ignore (apply st (num 18)));
        misses
      in
      assert_eq ~expected:(trial Term.Reference) (trial Term.Projection));
  it
    "should defer extra arguments, unsolved metas and computed aliases to the \
     evaluator" (fun () ->
      let trial mode =
        let st = Term.create ~eval_mode:mode () in
        let nat, zero, suc, _ = naturals st in
        Term.bind_naturals st ~zero ~suc;
        let fn = add st "pick" set (function_ ()) in
        let g = add st "other" set (function_ ()) in
        install st g (Term.Body (Term.Lit (Term.Nat 19)));
        install st fn
          (Term.Bind
             (Term.Split
                {
                  slot = 0;
                  data = nat;
                  index_refinements = None;
                  branches =
                    [:
                      Some (0, Term.Bind (Term.Body (Term.Var 0)));
                      Some (1, Term.Bound (Term.Def g, Term.Body (Term.Var 0)));
                    :];
                }));
        let num n = Term.VLit (Term.Nat n) in
        let call args = Eval.apply_global st fn args in
        let identity =
          Eval.eval st [] (Term.Lam (Term.explicit "x", Term.Var 0))
        in
        assert_eq ~expected:(num 9) (call [ num 0; identity; num 9 ]);
        let fuel = Term.remaining_steps st in
        assert_eq ~expected:(num 19) (call [ num 2 ]);
        equal_int ~expected:2 (fuel - Term.remaining_steps st);
        let meta = Term.fresh_meta st in
        let blocked = call [ Term.VFlex (meta, []); num 42 ] in
        (match blocked with
        | Term.VBlocked (_, _, m) when m = meta -> ()
        | _ -> fail "expected blocked split");
        st.Term.metas.(meta).Term.solution <- Some (num 0);
        assert_eq ~expected:(num 42) (Eval.force st blocked);
        equal_int ~expected:0 (Term.projection_hits st);
        Term.remaining_steps st
      in
      equal_int ~expected:(trial Term.Reference) (trial Term.Projection));
  it "should fall back beyond the projection plan slot bound" (fun () ->
      let st = Term.create ~eval_mode:Term.Projection () in
      let bool, yes, _ = booleans st in
      let fn = add st "last" set (function_ ()) in
      let call n =
        let leaf = Some (0, Term.Body (Term.Var 0)) in
        let split =
          Term.Split
            {
              slot = 0;
              data = bool;
              index_refinements = None;
              branches = [: leaf; leaf :];
            }
        in
        let args =
          List.init n (function
            | 0 -> Term.VCon (yes, [])
            | i -> Term.VLit (Term.Nat i))
        in
        install st fn (List.fold_left (fun tree _ -> Term.Bind tree) split args);
        assert_eq
          ~expected:(Term.VLit (Term.Nat (n - 1)))
          (Eval.apply_global st fn args)
      in
      call 32;
      call 33;
      equal_int ~expected:1 (Term.projection_hits st));
  let text_primitive st name operation =
    Term.Def (add st name set (Term.Primitive (Term.Text_operation operation)))
  in

  let builtin_function st ~operand ~result ~arity builtin body =
    let rec signature = function
      | 0 -> result
      | arity -> Term.Pi (Term.explicit "_", operand, signature (arity - 1))
    in
    let rec tree = function
      | 0 -> body
      | arity -> Term.Bind (tree (arity - 1))
    in
    let id =
      add st "builtin" (signature arity)
        (Term.Function
           {
             Term.tree = Some (tree arity);
             Term.constant = None;
             Term.builtin = Some builtin;
           })
    in
    fun arguments ->
      List.fold_left
        (fun fn n -> Term.App (fn, Term.Lit (Term.Nat n)))
        (Term.Def id) arguments
  in

  let strict_call id input continuation =
    List.fold_left
      (fun fn argument -> Term.App (fn, argument))
      (Term.Def id)
      [
        Term.Def Term.level_zero;
        Term.Def Term.level_zero;
        set;
        set;
        input;
        continuation;
      ]
  in
  let exhausts_steps action =
    raises ~expected:"step budget"
      ~matches:(function
        | Term.Resource_exhausted Term.Steps -> true | _ -> false)
      action
  in
  it "should ensure that redexes reduce and normal forms are stable" (fun () ->
      let st = Term.create () in
      let identity = Term.Lam (Term.explicit "x", Term.Var 0) in
      require
        (normal st (Term.App (identity, set)) = set)
        "a beta redex did not reduce";
      require (normal st identity = identity) "a normal form changed";
      let constant =
        Term.Lam (Term.explicit "x", Term.Lam (Term.explicit "y", Term.Var 1))
      in
      require
        (normal st
           (Term.App (Term.App (constant, set), Term.Def Term.level_type))
        = set)
        "the wrong variable was returned");
  it "should take curried arguments in order within one binder of depth"
    (fun () ->
      let curried =
        Term.Lam
          ( Term.explicit "x",
            Term.Lam
              (Term.explicit "y", Term.Lam (Term.explicit "z", Term.Var 1)) )
      in
      let applied =
        Term.App
          ( Term.App
              (Term.App (curried, Term.Lit (Term.Nat 1)), Term.Lit (Term.Nat 2)),
            Term.Lit (Term.Nat 3) )
      in
      let st = Term.create ~max_depth:1 () in
      assert_eq ~expected:(Term.VLit (Term.Nat 2)) (Eval.eval st [] applied);
      equal_int ~expected:0 (Term.depth st);
      assert_eq
        ~expected:(Term.Lam (Term.explicit "z", Term.Lit (Term.Nat 2)))
        (normal
           (Term.create ~max_depth:2 ())
           (Term.App
              (Term.App (curried, Term.Lit (Term.Nat 1)), Term.Lit (Term.Nat 2))));
      raises ~expected:"depth budget"
        ~matches:(function
          | Term.Resource_exhausted Term.Depth -> true | _ -> false)
        (fun () -> ignore (Eval.eval (Term.create ~max_depth:0 ()) [] applied)));
  it "should use the current meta solution on a slice of an open environment"
    (fun () ->
      let check mode =
        let st = Term.create ~eval_mode:mode ~max_depth:1 ~max_steps:0 () in
        let id = Term.fresh_meta st in
        let env = List.init 7 (fun i -> Term.VRigid (i, [])) in
        let captured = [ Term.VLit (Term.Nat 11); Term.VLit (Term.Nat 13) ] in
        let env_cells = cells env and captured_cells = cells captured in
        let binder = Term.explicit "_" in
        let call =
          Term.App
            ( Term.App (Term.App (Term.Meta id, Term.Var 4), Term.Var 3),
              Term.Var 2 )
        in
        let run () = Eval.eval st env_cells call in
        let neutral = run () in
        let supplied = List.map (List.nth env) [ 2; 3; 4 ] in
        assert_eq
          ~expected:
            (Term.VFlex
               ( id,
                 List.map (fun v -> Term.EApp { Term.operand_raw = v }) supplied
               ))
          neutral;
        let solve body =
          st.Term.metas.(id).Term.solution <-
            Some
              (Eval.eval st captured_cells
                 (Term.Lam (binder, Term.Lam (binder, Term.Lam (binder, body)))))
        in
        List.iteri
          (fun slot expected ->
            solve (Term.Var slot);
            require (run () == expected) "selected a different value";
            require
              (Eval.force st neutral == expected)
              "replaying the unsolved spine changed its result")
          (supplied @ captured);
        solve (Term.Lam (binder, Term.Var 3));
        (match run () with
        | Term.VLam (_, closure) ->
            assert_eq ~expected:(cells (supplied @ captured)) closure.Term.env;
            require
              (Eval.drop_variables closure.env 3 == captured_cells)
              "lost the captured suffix";
            require
              (closure.env != Eval.drop_variables env_cells 2)
              "aliased the caller's bindings"
        | _ -> fail "expected a residual closure");
        st.metas.(id).Term.solution <- None;
        assert_eq ~expected:neutral (run ());
        equal_int ~expected:0 (Term.depth st);
        equal_int ~expected:0 (Term.remaining_steps st)
      in
      List.iter check
        [ Term.Reference; Term.Cached; Term.Native; Term.Projection ]);
  it "should read unary operands from the supplied slice and its captures"
    (fun () ->
      let st = Term.create ~max_depth:1 ~max_steps:0 () in
      let meta = Term.fresh_meta st in
      let b = Term.explicit "_" in
      let captured = Term.VRigid (7, []) in
      let env =
        [
          { Term.operand_raw = Term.VLit (Term.Nat 8) };
          { Term.operand_raw = Term.VRigid (3, []) };
          { Term.operand_raw = Term.VRigid (2, []) };
          { Term.operand_raw = Term.VRigid (1, []) };
        ]
      in
      let call = Term.App (Term.App (Term.Meta meta, Term.Var 2), Term.Var 1) in
      let run body =
        st.Term.metas.(meta).Term.solution <-
          Some
            (Eval.eval st (cells [ captured ])
               (Term.Lam (b, Term.Lam (b, body))));
        Eval.eval st env call
      in
      List.iteri
        (fun i value ->
          assert_eq ~expected:(Term.VSort (Term.VUniverse value))
            (run (Term.Sort (Term.Universe (Term.Var i))));
          assert_eq
            ~expected:(Term.VLevel (0, [ (value, 1) ]))
            (run (Term.App (Term.Def Term.level_suc, Term.Var i))))
        [
          Eval.force_operand st (List.nth env 1);
          Eval.force_operand st (List.nth env 2);
          captured;
        ];
      equal_int ~expected:0 (Term.depth st);
      raises ~expected:"unbound variable"
        ~matches:(function
          | Term.Internal "unbound variable" -> true | _ -> false)
        (fun () ->
          ignore (run (Term.App (Term.Def Term.level_suc, Term.Var 3)))));
  it "should keep constructor fields in reverse order and force numeral inputs"
    (fun () ->
      let st = Term.create () in
      let _, zero, suc, _ = naturals st in
      let tuple = add st "Tuple" set (datatype ()) in
      let tag =
        add st "tuple" set
          (Term.Constructor
             {
               Term.datatype = tuple;
               Term.ordinal = 0;
               Term.parameters = 0;
               Term.fields = 3;
               Term.index_fields = None;
             })
      in
      let env =
        [
          { Term.operand_raw = Term.VLit (Term.Nat 2) };
          { Term.operand_raw = Term.VRigid (7, []) };
          { Term.operand_raw = Term.VLit (Term.Nat 4) };
        ]
      in
      let call =
        Term.App
          ( Term.App (Term.App (Term.Con tag, Term.Var 2), Term.Var 1),
            Term.Var 0 )
      in
      assert_eq ~expected:(Term.VCon (tag, env)) (Eval.eval st env call);
      st.Term.nat_zero <- zero;
      st.nat_suc <- suc;
      assert_eq ~expected:(Term.VLit (Term.Nat 3))
        (Eval.eval st env (Term.App (Term.Con suc, Term.Var 0)));
      assert_eq
        ~expected:
          (Term.VCon
             ( suc,
               [ { Term.operand_raw = Eval.force_operand st (List.nth env 1) } ]
             ))
        (Eval.eval st env (Term.App (Term.Con suc, Term.Var 1))));
  it "should release the meta's depth slot before applying surplus arguments"
    (fun () ->
      let st = Term.create ~max_depth:1 ~max_steps:0 () in
      let binder = Term.explicit "_" in
      let id = Term.fresh_meta st in
      let identity = Eval.eval st [] (Term.Lam (binder, Term.Var 0)) in
      let selected = Term.VRigid (4, []) in
      let env =
        [
          { Term.operand_raw = selected };
          { Term.operand_raw = Term.VLit (Term.Nat 8) };
          { Term.operand_raw = identity };
          { Term.operand_raw = Term.VLit (Term.Nat 99) };
        ]
      in
      let term =
        Term.App
          ( Term.App (Term.App (Term.Meta id, Term.Var 2), Term.Var 1),
            Term.Var 0 )
      in
      let solve body =
        st.Term.metas.(id).Term.solution <- Some (Eval.eval st [] body)
      in
      solve (Term.Lam (binder, Term.Lam (binder, Term.Var 1)));
      require (Eval.eval st env term == selected) "lost the surplus argument";
      equal_int ~expected:0 (Term.depth st);
      solve
        (Term.Lam (binder, Term.Lam (binder, Term.Lam (binder, Term.Var 3))));
      raises ~expected:"unbound capture"
        ~matches:(function
          | Term.Internal "unbound variable" -> true | _ -> false)
        (fun () -> ignore (Eval.eval st env term)));
  it "should keep the original syntax of a quoted variable run" (fun () ->
      let st = Term.create () in
      let id = add st "quote" set Term.Axiom in
      let env = cells (List.init 4 (fun i -> Term.VRigid (i, []))) in
      let operand = Term.Var 1 in
      let term =
        Term.App
          (Term.App (Term.App (Term.Def id, Term.Var 3), Term.Var 2), operand)
      in
      Eval.with_operand_capture st ~quotation:id ~return:None (fun () ->
          let result = Eval.eval st env term in
          match Eval.captured_operand st result with
          | Some closure ->
              require (closure.Term.env == env) "lost the quotation environment";
              assert_eq ~expected:operand closure.body
          | None -> fail "missing quoted operand"));
  it "should resume an interrupted variable run in the original argument order"
    (fun () ->
      let st = Term.create ~max_steps:0 () in
      let env = List.init 9 (fun i -> Term.VLit (Term.Nat i)) in
      let id = Term.fresh_meta st in
      let apply head args =
        List.fold_left (fun fn arg -> Term.App (fn, arg)) head args
      in
      let check args expected =
        assert_eq
          ~expected:
            (Term.VFlex
               ( id,
                 List.map
                   (fun n ->
                     Term.EApp { Term.operand_raw = Term.VLit (Term.Nat n) })
                   expected ))
          (Eval.eval st (cells env) (apply (Term.Meta id) args))
      in
      check
        [ Term.Var 8; Term.Var 2; Term.Var 2; Term.Var 1; Term.Var 0 ]
        [ 0; 1; 2; 2; 8 ];
      check
        [ Term.Var 0; Term.Lit (Term.Nat 12); Term.Var 4; Term.Var 3 ]
        [ 3; 4; 12; 0 ];
      let st = Term.create ~max_depth:0 ~max_steps:0 () in
      let id = Term.fresh_meta st in
      let b = Term.explicit "_" in
      st.Term.metas.(id).Term.solution <-
        Some (Eval.eval st [] (Term.Lam (b, Term.Lam (b, Term.Var 0))));
      raises ~expected:"unbound argument before binder depth"
        ~matches:(function
          | Term.Internal "unbound variable" -> true | _ -> false)
        (fun () ->
          ignore
            (Eval.eval st (cells env)
               (apply (Term.Meta id) [ Term.Var 9; Term.Var 8 ])));
      raises ~expected:"binder depth"
        ~matches:(function
          | Term.Resource_exhausted Term.Depth -> true | _ -> false)
        (fun () ->
          ignore
            (Eval.eval st (cells env)
               (apply (Term.Meta id) [ Term.Var 8; Term.Var 7 ]))));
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
      equal_int ~expected:3 (hits st));
  it
    "should follow visible eta helpers through both projections of a field call"
    (fun () ->
      let run eval_mode =
        let st = Term.create ~eval_mode () in
        let record = add st "Pair" set (datatype ~record:true ~eta:true ()) in
        let ctor =
          add st "pair" set
            (Term.Constructor
               {
                 Term.datatype = record;
                 Term.ordinal = 0;
                 Term.parameters = 0;
                 Term.fields = 2;
                 Term.index_fields = None;
               })
        in
        let fst = add st "fst" set Term.Axiom
        and snd = add st "snd" set Term.Axiom in
        complete st record [| ctor |] [| fst; snd |];
        let helper name body =
          let id = add st name set (function_ ()) in
          let tree = Term.Bind (Term.Bind (Term.Body body)) in
          install st id tree;
          (id, tree)
        in
        let pair name first second =
          let call id =
            Term.App (Term.App (Term.Def id, Term.Var 1), Term.Var 0)
          in
          let id, source =
            helper name
              (Term.App (Term.App (Term.Con ctor, call first), call second))
          in
          (Term.global st id).Term.call_plan <-
            Term.Pair_call { source; arity = 2; record; first; second };
          id
        in
        let a, _ = helper "a" (Term.Var 1) and b, _ = helper "b" (Term.Var 0) in
        let inner = pair "inner" a b in
        let outer = pair "outer" inner b in
        let x = Term.VLit (Term.Nat 3) and y = Term.VLit (Term.Nat 7) in
        let spine = [ Term.EApp { Term.operand_raw = x } ] in
        let env =
          [
            {
              Term.operand_raw =
                Term.VCon
                  ( ctor,
                    [
                      { Term.operand_raw = y };
                      { Term.operand_raw = Term.VDef (outer, spine) };
                    ] );
            };
            { Term.operand_raw = y };
          ]
        in
        let result = Term.App (Term.Proj (Term.Var 0, 0, fst), Term.Var 1) in
        let left = Term.Proj (result, 0, fst) in
        let observe st i p = Eval.eval st env (Term.Proj (left, i, p)) in
        let before = Term.remaining_steps st in
        assert_eq ~expected:x (observe st 0 fst);
        let spent = before - Term.remaining_steps st in
        assert_eq ~expected:y (observe st 1 snd);
        assert_eq ~expected:y (Eval.eval st env (Term.Proj (result, 1, snd)));
        assert_eq
          ~expected:
            (Term.VCon
               (ctor, [ { Term.operand_raw = y }; { Term.operand_raw = x } ]))
          (Eval.eval st env left);
        equal_int ~expected:0 (Term.depth st);
        let forward head x y =
          Term.App (Term.App (Term.Def head, Term.Var x), Term.Var y)
        in
        let wrapper, source = helper "wrapper" (forward outer 1 0) in
        let retained state =
          state.Term.call_inference <- Term.Lossy;
          let call = Term.VCall (wrapper, spine, Term.VDef (outer, spine)) in
          let env =
            [
              {
                Term.operand_raw =
                  Term.VCon
                    ( ctor,
                      [ { Term.operand_raw = y }; { Term.operand_raw = call } ]
                    );
              };
              { Term.operand_raw = y };
            ]
          in
          Eval.eval state env (Term.Proj (left, 0, fst))
        in
        let selected = Term.fork st ~fuel:100 in
        let expected =
          Term.VCall
            ( a,
              [
                Term.EApp { Term.operand_raw = y };
                Term.EApp { Term.operand_raw = x };
              ],
              x )
        in
        assert_eq ~expected (retained selected);
        equal_int ~expected:0 (Term.depth selected);
        let selected_steps = 100 - Term.remaining_steps selected in
        (Term.global st b).Term.sealed <- true;
        let ordinary = Term.fork st ~fuel:100 in
        assert_eq ~expected (retained ordinary);
        require
          (selected_steps < 100 - Term.remaining_steps ordinary)
          "evaluated the hidden sibling";
        (Term.global st b).Term.sealed <- false;
        let limited = Term.fork st ~fuel:(selected_steps - 1) in
        raises ~expected:"retained helper step budget"
          ~matches:(function
            | Term.Resource_exhausted Term.Steps -> true | _ -> false)
          (fun () -> ignore (retained limited));
        let wrapped st =
          let env =
            [
              {
                Term.operand_raw =
                  Term.VCon
                    ( ctor,
                      [
                        { Term.operand_raw = y };
                        { Term.operand_raw = Term.VDef (wrapper, spine) };
                      ] );
              };
              { Term.operand_raw = y };
            ]
          in
          Eval.eval st env (Term.Proj (left, 0, fst))
        in
        let before = Term.remaining_steps st in
        assert_eq ~expected:x (wrapped st);
        equal_int ~expected:(spent + 1) (before - Term.remaining_steps st);
        equal_int ~expected:0 (Term.depth st);
        let limited = Term.fork st ~fuel:spent in
        raises ~expected:"wrapper step budget"
          ~matches:(function
            | Term.Resource_exhausted Term.Steps -> true | _ -> false)
          (fun () -> ignore (wrapped limited));
        let captured = Term.remaining_steps st in
        assert_eq ~expected:x
          (Eval.with_operand_capture st ~quotation:Term.erased ~return:None
             (fun () -> wrapped st));
        equal_int ~expected:6 (captured - Term.remaining_steps st);
        (Term.global st wrapper).Term.sealed <- true;
        equal_int ~expected:(-1) (Eval.forwarded_pair st wrapper spine);
        (Term.global st wrapper).Term.sealed <- false;
        equal_int ~expected:(-1) (Eval.forwarded_pair st wrapper []);
        equal_int ~expected:(-1)
          (Eval.forwarded_pair st wrapper [ Term.EProj (0, fst) ]);
        install st wrapper
          (Term.Bind (Term.Bind (Term.Body (forward outer 0 1))));
        assert_eq ~expected:y (wrapped st);
        install st wrapper source;
        let select = Eval.pair_field st outer in
        equal_int ~expected:(-1) (select [] 0 fst);
        equal_int ~expected:(-1) (select [ Term.EProj (0, fst) ] 0 fst);
        equal_int ~expected:(-1) (select spine 0 snd);
        (Term.global st b).Term.sealed <- true;
        equal_int ~expected:(-1) (select spine 0 fst);
        (Term.global st b).Term.sealed <- false;
        equal_int ~expected:inner (select spine 0 fst);
        let limited = Term.fork st ~fuel:(spent - 1) in
        raises ~expected:"step budget"
          ~matches:(function
            | Term.Resource_exhausted Term.Steps -> true | _ -> false)
          (fun () -> ignore (observe limited 0 fst));
        install st inner
          (Term.Bind
             (Term.Bind
                (Term.Body
                   (Term.App (Term.App (Term.Con ctor, Term.Var 0), Term.Var 1)))));
        assert_eq ~expected:y (observe st 0 fst);
        install st outer
          (Term.Bind
             (Term.Bind
                (Term.Body
                   (Term.App (Term.App (Term.Con ctor, Term.Var 0), Term.Var 1)))));
        equal_int ~expected:(-1) (select spine 0 fst);
        assert_eq ~expected:y (Eval.eval st env left);
        spent
      in
      List.iter
        (fun mode -> equal_int ~expected:3 (run mode))
        [ Term.Reference; Term.Projection; Term.Cached; Term.Native ]);
  it "should compile only bounded projections of the last parameter" (fun () ->
      let rec bind n body =
        if n = 0 then body else bind (n - 1) (Term.Bind body)
      in
      let body = Term.Body (Term.Proj (Term.Var 0, 1, 7)) in
      List.iter
        (fun arity ->
          let tree = bind arity body in
          match (tree, Term.compile_call tree) with
          | Term.Bind next, Term.Field_call plan ->
              require (plan.after_first == next) "lost the installed tree";
              assert_eq
                ~expected:(arity - 1, 1, 7)
                (plan.remaining_binders, plan.field, plan.projection)
          | _ -> fail "missing field call")
        [ 1; 2; 32 ];
      List.iter
        (fun tree ->
          match Term.compile_call tree with
          | Term.Field_call _ -> fail "compiled an unsupported field call"
          | _ -> ())
        [
          body;
          bind 33 body;
          bind 2 (Term.Body (Term.Proj (Term.Var 1, 0, 7)));
          bind 2 (Term.Bound (Term.Var 0, body));
        ]);
  (* [select b x y] splits on [b] and returns [x] or [y]. [twice (suc n)]
     calls [select true (twice n) (twice n)], so evaluating every operand
     doubles its work at each level. *)
  let selection st mode =
    let nat, zero, suc, plus = naturals st in
    Term.bind_naturals st ~zero ~suc;
    let bool, true_, false_ = booleans st in
    let select = add st "select" set (function_ ()) in
    let twice = add st "twice" set (function_ ()) in
    let define id tree =
      install st id tree;
      (Term.global st id).Term.call_plan <-
        (if mode then Term.compile_call tree else Term.Ordinary_call)
    in
    define select
      (Term.Bind
         (Term.Bind
            (Term.Bind
               (Term.Split
                  {
                    slot = 0;
                    data = bool;
                    index_refinements = None;
                    branches =
                      [:
                        Some (0, Term.Body (Term.Var 1));
                        Some (0, Term.Body (Term.Var 0));
                      :];
                  }))));
    let recursive = Term.App (Term.Def twice, Term.Var 0) in
    define twice
      (Term.Bind
         (Term.Split
            {
              slot = 0;
              data = nat;
              index_refinements = None;
              branches =
                [:
                  Some (0, Term.Body (Term.Con zero));
                  Some
                    ( 1,
                      Term.Body
                        (Term.App
                           ( Term.App
                               ( Term.App (Term.Def select, Term.Con true_),
                                 recursive ),
                             recursive )) );
                :];
            }));
    (plus, true_, false_, select, twice)
  in

  it "should plan deferred operands only for a discarding clause" (fun () ->
      let st = Term.create () in
      let plus, _, _, select, _ = selection st true in
      (match (Term.global st select).Term.call_plan with
      | Term.Demand_call plan -> equal_int ~expected:0b110 plan.Term.discards
      | _ -> fail "missing demand plan for select");
      match (Term.global st plus).Term.definition with
      | Term.Function { Term.tree = Some tree; _ } ->
          assert_eq ~expected:Term.Ordinary_call (Term.compile_call tree)
      | _ -> fail "missing addition tree");
  it "should evaluate a discarded operand never and a selected one once"
    (fun () ->
      List.iter
        (fun mode ->
          let st = Term.create ~eval_mode:mode ~max_steps:1_000 () in
          let _, _, _, _, twice = selection st true in
          assert_eq ~expected:(Term.VLit (Term.Nat 0))
            (Eval.eval st []
               (Term.App (Term.Def twice, Term.Lit (Term.Nat 60))));
          require (Term.remaining_steps st > 0) "spent the budget";
          equal_int ~expected:0 (Term.depth st))
        [ Term.Reference; Term.Cached; Term.Native; Term.Projection ]);
  it "should give the values of eager evaluation, including stuck calls"
    (fun () ->
      (* [outer b] runs [select b (1 + 2) (3 + 4)] from a function leaf,
         where deferral applies. *)
      let outcome mode operands =
        let st = Term.create () in
        let plus, true_, false_, select, _ = selection st mode in
        let sum a b =
          Term.App
            ( Term.App (Term.Def plus, Term.Lit (Term.Nat a)),
              Term.Lit (Term.Nat b) )
        in
        let outer = add st "outer" set (function_ ()) in
        install st outer
          (Term.Bind
             (Term.Body
                (Term.App
                   ( Term.App (Term.App (Term.Def select, Term.Var 0), sum 1 2),
                     sum 3 4 ))));
        let scrutinee =
          match operands with
          | 0 -> Term.Con true_
          | 1 -> Term.Con false_
          | 2 -> Term.Var 0
          | _ -> Term.Meta (Term.fresh_meta st)
        in
        let env = [ { Term.operand_raw = Term.VRigid (0, []) } ] in
        let before = Term.remaining_steps st in
        let value = Eval.eval st env (Term.App (Term.Def outer, scrutinee)) in
        ( (value, Eval.quote st 1 value, Term.depth st),
          before - Term.remaining_steps st )
      in
      List.iter
        (fun operands ->
          let eager, eager_steps = outcome false operands in
          let deferred, deferred_steps = outcome true operands in
          assert_eq ~expected:eager deferred;
          if operands < 2 then
            require (deferred_steps < eager_steps) "evaluated a discarded sum"
          else equal_int ~expected:eager_steps deferred_steps)
        [ 0; 1; 2; 3 ]);
  it "should agree with the installed projection tree at each call boundary"
    (fun () ->
      let run compiled args fuel depth_limit update =
        let st =
          Term.create ~eval_mode:Term.Native ~max_steps:fuel
            ~max_depth:depth_limit ()
        in
        let id = add st "project" set (function_ ()) in
        let tree =
          Term.Bind
            (Term.Bind (Term.Bind (Term.Body (Term.Proj (Term.Var 0, 0, id)))))
        in
        install st id tree;
        if compiled then
          (Term.global st id).Term.call_plan <- Term.compile_call tree;
        update st id;
        let identity =
          Eval.eval st [] (Term.Lam (Term.explicit "x", Term.Var 0))
        in
        let env =
          [
            { Term.operand_raw = Term.VLit (Term.Nat 12) };
            {
              Term.operand_raw =
                Term.VCon (0, [ { Term.operand_raw = identity } ]);
            };
            { Term.operand_raw = Term.VRigid (7, []) };
            { Term.operand_raw = Term.VLit (Term.Nat 4) };
          ]
        in
        let call =
          List.fold_left
            (fun fn index -> Term.App (fn, Term.Var index))
            (Term.Def id) args
        in
        let result =
          try Ok (Eval.eval st env call)
          with (Term.Internal _ | Term.Resource_exhausted _) as exn ->
            Error exn
        in
        (result, Term.remaining_steps st, Term.depth st)
      in
      let unchanged _ _ = () in
      let replace st id =
        install st id
          (Term.Bind (Term.Bind (Term.Bind (Term.Body (Term.Var 1)))))
      in
      let withhold st id =
        match (Term.global st id).Term.definition with
        | Term.Function fn -> fn.Term.tree <- None
        | _ -> fail "expected a projection function"
      in
      let rewrite st id =
        let rule =
          Term.add_rewrite_rule st
            {
              Term.proof = Term.erased;
              Term.head = id;
              Term.uninvertible = true;
              Term.patterns =
                [ Term.Rewrite_variable 0; Term.Rewrite_variable 1 ];
              Term.arity = 2;
              Term.variables = 2;
              Term.rhs = Term.Lit (Term.Nat 17);
            }
        in
        Term.activate_rewrite_rules st [ rule ]
      in
      let compare args fuel limit update =
        let expected = run false args fuel limit update in
        let actual = run true args fuel limit update in
        assert_eq ~expected actual;
        let value, _, _ = actual in
        value
      in
      (match compare [ 3 ] 0 1 unchanged with
      | Ok
          (Term.VDef
            (_, [ Term.EApp { Term.operand_raw = Term.VLit (Term.Nat 4) } ])) ->
          ()
      | _ -> fail "lost the single argument of a partial projection");
      ignore (compare [ 3; 2 ] 0 1 unchanged);
      assert_eq ~expected:(Ok (Term.VLit (Term.Nat 17)))
        (compare [ 3; 2 ] 16 3 rewrite);
      (match compare [ 3; 2; 1 ] 0 1 withhold with
      | Ok (Term.VBlocked (id, _, blocker)) when blocker = Term.undefined id ->
          ()
      | _ -> fail "reduced a withheld projection");
      ignore (compare [ 3; 2; 1 ] 1 1 unchanged);
      assert_eq ~expected:(Ok (Term.VLit (Term.Nat 12)))
        (compare [ 3; 2; 1; 0 ] 1 2 unchanged);
      assert_eq ~expected:(Error (Term.Resource_exhausted Term.Depth))
        (compare [ 3; 2; 1; 0 ] 1 1 unchanged);
      assert_eq ~expected:(Error (Term.Resource_exhausted Term.Steps))
        (compare [ 3; 2; 0 ] 0 1 unchanged);
      assert_eq ~expected:(Error (Term.Internal "unbound variable"))
        (compare [ 4; 2; 1 ] 0 0 unchanged);
      assert_eq
        ~expected:(Ok (Term.VRigid (7, [])))
        (compare [ 3; 2; 1 ] 1 1 replace));
  it "should resume a projection at the caller's first extra argument"
    (fun () ->
      let run mode compiled fuel limit change =
        let st =
          Term.create ~eval_mode:mode ~max_depth:limit ~max_steps:fuel ()
        in
        let field = add st "field" set (function_ ()) in
        let tree =
          Term.Bind
            (Term.Bind
               (Term.Bind (Term.Body (Term.Proj (Term.Var 0, 0, field)))))
        in
        install st field tree;
        let global = Term.global st field in
        if compiled then global.Term.call_plan <- Term.compile_call tree;
        let delay = add st "delay" set (function_ ()) in
        install st delay (Term.Bind (Term.Body (Term.Var 0)));
        let identity =
          Eval.eval st [] (Term.Lam (Term.explicit "x", Term.Var 0))
        in
        let record = Term.VCon (0, [ { Term.operand_raw = identity } ]) in
        let operand = Term.App (Term.Def delay, Term.Lit (Term.Nat 8)) in
        let body left = Term.App (Term.App (Term.Def field, left), operand) in
        let call left args = Eval.case_body st (body left) [] args in
        let invoke () =
          let left = Term.Lit (Term.Nat 1) in
          match change with
          | `Resume -> call left [ record; Term.VLit (Term.Nat 47) ]
          | `Unbound -> call (Term.Var 0) [ record ]
          | `Neutral -> call left [ Term.VFlex (Term.fresh_meta st, []) ]
          | `Captured ->
              Eval.with_operand_capture st ~quotation:field ~return:None
                (fun () -> call left [ record ])
          | `Replace ->
              install st field
                (Term.Bind (Term.Bind (Term.Bind (Term.Body (Term.Var 1)))));
              call left [ record ]
          | `Withhold ->
              global.sealed <- true;
              (match global.definition with
              | Term.Function fn -> fn.Term.tree <- None
              | _ -> assert false);
              call left [ record ]
          | `Rewrite ->
              let rule =
                Term.add_rewrite_rule st
                  {
                    Term.proof = Term.erased;
                    Term.head = field;
                    Term.uninvertible = true;
                    Term.patterns =
                      [ Term.Rewrite_variable 0; Term.Rewrite_variable 1 ];
                    Term.arity = 2;
                    Term.variables = 2;
                    Term.rhs =
                      Term.Lam (Term.explicit "r", Term.Lit (Term.Nat 9));
                  }
              in
              Term.activate_rewrite_rules st [ rule ];
              call left [ record ]
        in
        let result =
          try Ok (invoke ())
          with (Term.Internal _ | Term.Resource_exhausted _) as exn ->
            Error exn
        in
        (result, Term.remaining_steps st, Term.depth st)
      in
      let check mode =
        let compare fuel limit change =
          let expected = run mode false fuel limit change in
          let actual = run mode true fuel limit change in
          assert_eq ~expected actual;
          actual
        in
        assert_eq
          ~expected:(Ok (Term.VLit (Term.Nat 47)), 0, 0)
          (compare 3 1 `Resume);
        assert_eq
          ~expected:(Error (Term.Internal "unbound variable"), 0, 0)
          (compare 2 1 `Unbound);
        assert_eq
          ~expected:(Ok (Term.VLit (Term.Nat 8)), 0, 0)
          (compare 3 1 `Replace);
        let rewritten, _, _ = compare 20 4 `Rewrite in
        assert_eq ~expected:(Ok (Term.VLit (Term.Nat 9))) rewritten;
        List.iter
          (fun change -> ignore (compare 6 3 change))
          [ `Captured; `Withhold; `Neutral ];
        ignore (compare 2 1 `Resume);
        ignore (compare 3 0 `Resume)
      in
      List.iter check
        [ Term.Reference; Term.Projection; Term.Cached; Term.Native ]);
  it "should avoid constructing a discarded partial field spine" (fun () ->
      let iterations = 100_000 in
      let st = Term.create ~max_steps:(iterations * 2) ~max_depth:1 () in
      let id = add st "field" set (function_ ()) in
      let tree =
        Term.Bind
          (Term.Bind (Term.Bind (Term.Body (Term.Proj (Term.Var 0, 0, id)))))
      in
      install st id tree;
      (Term.global st id).Term.call_plan <- Term.compile_call tree;
      let body = Term.App (Term.App (Term.Def id, Term.Var 1), Term.Var 0) in
      let env =
        [
          { Term.operand_raw = Term.VRigid (2, []) };
          { Term.operand_raw = Term.VRigid (1, []) };
        ]
      in
      let result = Term.VRigid (9, []) in
      let args = [ Term.VCon (0, [ { Term.operand_raw = result } ]) ] in
      Test.measure_allocation "resumed_field" ~iterations ~expected:iterations
        (fun () ->
          let hits = ref 0 in
          for _ = 1 to iterations do
            if Eval.case_body st body env args == result then incr hits
          done;
          !hits);
      equal_int ~expected:0 (Term.depth st);
      equal_int ~expected:0 (Term.remaining_steps st));
  it "should preserve every argument and the captured environment" (fun () ->
      let st = Term.create ~max_depth:1 ~max_steps:0 () in
      let binder = Term.explicit "_" in
      let value i = Term.VLit (Term.Nat i) in
      for count = 1 to 8 do
        let arguments = List.init count (fun i -> value (i + 1)) in
        for index = 0 to count do
          let term =
            List.fold_left
              (fun body _ -> Term.Lam (binder, body))
              (Term.Var index) arguments
          in
          let fn = Eval.eval st (cells [ value 0 ]) term in
          let actual = Eval.apply_all st fn arguments in
          assert_eq ~expected:(value (count - index)) actual;
          equal_int ~expected:0 (Term.depth st)
        done
      done);
  it "should index the captured environment beyond the supplied arguments"
    (fun () ->
      let binder = Term.explicit "_" in
      let outer = Term.VRigid (0, []) in
      let select index =
        let st = Term.create ~max_depth:1 ~max_steps:0 () in
        let fn =
          Eval.eval st
            (cells [ Term.VLit (Term.Nat 1); outer ])
            (Term.Lam (binder, Term.Lam (binder, Term.Var index)))
        in
        Eval.apply_all st fn [ Term.VLit (Term.Nat 2); Term.VLit (Term.Nat 3) ]
      in
      require (select 3 == outer) "lost the captured value";
      List.iter
        (fun index ->
          raises ~expected:"unbound variable"
            ~matches:(function
              | Term.Internal "unbound variable" -> true | _ -> false)
            (fun () -> ignore (select index)))
        [ -1; 4; max_int ]);
  it "should project a neutral argument without allocating an environment"
    (fun () ->
      let st = Term.create ~max_depth:1 ~max_steps:0 () in
      let binder = Term.explicit "_" in
      let fn =
        Eval.eval st []
          (Term.Lam (binder, Term.Lam (binder, Term.Lam (binder, Term.Var 1))))
      in
      let selected = Term.VRigid (0, []) in
      let arguments =
        Sys.opaque_identity
          [ Term.VLit (Term.Nat 1); selected; Term.VLit (Term.Nat 3) ]
      in
      let iterations = 100_000 in
      Test.measure_allocation "curried_projection" ~iterations
        ~expected:iterations (fun () ->
          let hits = ref 0 in
          for _ = 1 to iterations do
            if Eval.apply_all st fn arguments == selected then incr hits
          done;
          !hits);
      equal_int ~expected:0 (Term.depth st);
      equal_int ~expected:0 (Term.remaining_steps st));
  it "should bind only the consumed prefix before applying a computed closure"
    (fun () ->
      let st = Term.create ~max_depth:2 ~max_steps:0 () in
      let binder = Term.explicit "_" in
      let identity = Term.Lam (binder, Term.Var 0) in
      let body = Term.App (identity, Term.Lam (binder, Term.Var 3)) in
      let fn =
        Eval.eval st []
          (Term.Lam (binder, Term.Lam (binder, Term.Lam (binder, body))))
      in
      let first = Term.VRigid (0, []) in
      let args =
        [
          first;
          Term.VLit (Term.Nat 2);
          Term.VLit (Term.Nat 3);
          Term.VLit (Term.Nat 4);
        ]
      in
      require (Eval.apply_all st fn args == first) "lost the first binder";
      equal_int ~expected:0 (Term.depth st));
  it "should keep the final curried body inside its depth limit" (fun () ->
      let binder = Term.explicit "_" in
      let rec wrap n term =
        if n = 0 then term else wrap (n - 1) (Term.Lam (binder, term))
      in
      let count = 128 in
      let nested = Term.App (Term.Lam (binder, Term.Var count), Term.Var 0) in
      let term = wrap count nested in
      let arguments = List.init count (fun i -> Term.VLit (Term.Nat i)) in
      let run st = Eval.apply_all st (Eval.eval st [] term) arguments in
      raises ~expected:"nested application depth"
        ~matches:(function
          | Term.Resource_exhausted Term.Depth -> true | _ -> false)
        (fun () -> ignore (run (Term.create ~max_depth:1 ())));
      let st = Term.create ~max_depth:2 ~max_steps:0 () in
      assert_eq ~expected:(Term.VLit (Term.Nat 0)) (run st);
      equal_int ~expected:0 (Term.depth st));
  it "should release curried depth before applying surplus arguments" (fun () ->
      let binder = Term.explicit "_" in
      let first = Term.Lam (binder, Term.Lam (binder, Term.Var 1)) in
      let identity = Term.Lam (binder, Term.Var 0) in
      let call = Term.App (Term.App (first, identity), Term.Lit (Term.Nat 5)) in
      let st = Term.create ~max_depth:1 ~max_steps:0 () in
      let result = Eval.eval st [] (Term.App (call, Term.Lit (Term.Nat 13))) in
      assert_eq ~expected:(Term.VLit (Term.Nat 13)) result;
      equal_int ~expected:0 (Term.depth st));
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
          | _ -> fail "expected the continuation to return a closure"));
  it "should preserve the full call spine when a binder prefix gets stuck"
    (fun () ->
      let trial mode =
        let st = Term.create ~eval_mode:mode ~max_depth:1 ~max_steps:0 () in
        let id = add st "choose" set (function_ ()) in
        let meta = Term.fresh_meta st in
        let split =
          Term.Split_literal
            { slot = 1; cases = [::]; fallback = Term.Body (Term.Var 0) }
        in
        install st id (Term.Bind (Term.Bind (Term.Bind (Term.Bind split))));
        let call args =
          List.fold_left
            (fun head argument -> Term.App (head, argument))
            (Term.Def id) args
        in
        let a, b, c =
          (Term.Lit (Term.Nat 2), Term.Meta meta, Term.Lit (Term.Nat 5))
        in
        let prefix =
          [
            Term.EApp { Term.operand_raw = Term.VLit (Term.Nat 5) };
            Term.EApp { Term.operand_raw = Term.VFlex (meta, []) };
            Term.EApp { Term.operand_raw = Term.VLit (Term.Nat 2) };
          ]
        in
        assert_eq
          ~expected:(Term.VDef (id, prefix))
          (Eval.eval st [] (call [ a; b; c ]));
        assert_eq
          ~expected:
            (Term.VBlocked
               ( id,
                 Term.EApp { Term.operand_raw = Term.VLit (Term.Nat 11) }
                 :: Term.EApp { Term.operand_raw = Term.VLit (Term.Nat 7) }
                 :: prefix,
                 meta ))
          (Eval.eval st []
             (call [ a; b; c; Term.Lit (Term.Nat 7); Term.Lit (Term.Nat 11) ]));
        equal_int ~expected:0 (Term.depth st);
        equal_int ~expected:0 (Term.remaining_steps st)
      in
      List.iter trial
        [ Term.Reference; Term.Cached; Term.Native; Term.Projection ]);
  it "should charge the case body and apply surplus inside the call depth"
    (fun () ->
      let binder = Term.explicit "_" in
      let trial mode max_depth steps =
        let st = Term.create ~eval_mode:mode ~max_depth ~max_steps:steps () in
        let id = add st "first" set (function_ ()) in
        install st id
          (Term.Bind
             (Term.Bind (Term.Bind (Term.Body (Term.Lam (binder, Term.Var 3))))));
        let term =
          List.fold_left
            (fun head n -> Term.App (head, Term.Lit (Term.Nat n)))
            (Term.Def id) [ 2; 3; 5; 7 ]
        in
        let result = Eval.eval st [] term in
        equal_int ~expected:0 (Term.depth st);
        equal_int ~expected:0 (Term.remaining_steps st);
        result
      in
      List.iter
        (fun mode ->
          assert_eq ~expected:(Term.VLit (Term.Nat 2)) (trial mode 2 1);
          exhausts_steps (fun () -> ignore (trial mode 1 0));
          raises ~expected:"surplus argument depth"
            ~matches:(function
              | Term.Resource_exhausted Term.Depth -> true | _ -> false)
            (fun () -> ignore (trial mode 1 1)))
        [ Term.Reference; Term.Cached; Term.Native; Term.Projection ]);
  it "should evaluate the rightmost operand before entering a case tree"
    (fun () ->
      let st = Term.create ~max_depth:0 ~max_steps:0 () in
      let id = add st "first" set (function_ ()) in
      install st id (Term.Bind (Term.Bind (Term.Body (Term.Var 1))));
      let bad = Term.App (Term.Lit (Term.Nat 0), Term.Lit (Term.Nat 1)) in
      raises ~expected:"right operand failure"
        ~matches:(function
          | Term.Internal "applied a value that is not a function" -> true
          | _ -> false)
        (fun () ->
          ignore
            (Eval.eval st []
               (Term.App (Term.App (Term.Def id, Term.Var 2), bad)))));
  it "should reduce only simultaneous predecessor tail calls" (fun () ->
      let run eval_mode =
        let st = Term.create ~eval_mode ~max_steps:1000 ~max_depth:20 () in
        let nat, zero, suc, _ = naturals st in
        Term.bind_naturals st ~zero ~suc;
        let fn = add st "distance" set (function_ ()) in
        let split slot terminal next =
          Term.Split
            {
              slot;
              data = nat;
              index_refinements = None;
              branches =
                [:
                  Some (0, Term.Body terminal);
                  Some (1, Term.Bound (Term.Var 0, next));
                :];
            }
        in
        let define first second left right =
          let body =
            Term.Body
              (Term.App (Term.App (Term.Def fn, Term.Var first), Term.Var second))
          in
          install st fn
            (Term.Bind (Term.Bind (split 1 left (split 0 right body))))
        in
        let call st m n =
          Eval.eval st []
            (Term.App
               ( Term.App (Term.Def fn, Term.Lit (Term.Nat m)),
                 Term.Lit (Term.Nat n) ))
        in
        define 0 2 (Term.Var 1) (Term.Var 2);
        List.iter
          (fun (m, n, d) ->
            assert_eq ~expected:(Term.VLit (Term.Nat d)) (call st m n))
          [
            (0, 3, 3);
            (5, 0, 5);
            (40000, 40000, 0);
            (40000, 40005, 5);
            (50000, 40000, 10000);
          ];
        equal_int ~expected:0 (Term.depth st);
        let limited = Term.fork st ~fuel:1 in
        raises ~expected:"terminal reduction budget"
          ~matches:(function
            | Term.Resource_exhausted Term.Steps -> true | _ -> false)
          (fun () -> ignore (call limited 40000 40000));
        define 0 0 (Term.Var 1) (Term.Var 2);
        assert_eq ~expected:(Term.VLit (Term.Nat 0)) (call st 2 6);
        define 2 0 (Term.Var 1) (Term.Lit (Term.Nat 99));
        assert_eq ~expected:(Term.VLit (Term.Nat 5)) (call st 1 6);
        define 0 2
          (Term.Lam (Term.explicit "x", Term.Var 0))
          (Term.Lam (Term.explicit "x", Term.Var 3));
        let apply m n =
          Eval.apply_global st fn
            [
              Term.VLit (Term.Nat m);
              Term.VLit (Term.Nat n);
              Term.VLit (Term.Nat 7);
            ]
        in
        assert_eq ~expected:(Term.VLit (Term.Nat 7)) (apply 40000 40000);
        assert_eq ~expected:(Term.VLit (Term.Nat 3)) (apply 40000 40003)
      in
      List.iter run
        [ Term.Reference; Term.Cached; Term.Projection; Term.Native ]);
  it "should ensure that case trees dispatch on constructors" (fun () ->
      let st = Term.create () in
      let _, zero, suc, plus = naturals st in
      require
        (normal st
           (Term.App
              (Term.App (Term.Def plus, numeral zero suc 2), numeral zero suc 3))
        = numeral zero suc 5)
        "two plus three is not five";
      (* A function applied to too few arguments waits for the rest. *)
      match Eval.eval st [] (Term.App (Term.Def plus, numeral zero suc 1)) with
      | Term.VDef (id, [ Term.EApp _ ]) -> equal_int ~expected:plus id
      | _ -> fail "a partial application did not wait");
  it "should track new bindings and constructor fields through nested splits"
    (fun () ->
      let st = Term.create ~max_steps:1024 () in
      let nat, zero, suc, _ = naturals st in
      Term.bind_naturals st ~zero ~suc;
      let nat_type = Term.Def nat in
      let nested =
        add st "nested"
          (Term.Pi (Term.explicit "n", nat_type, nat_type))
          (function_ ())
      in
      let split slot branches =
        Term.Split { slot; data = nat; branches; index_refinements = None }
      in
      let compare_predecessor =
        split 2
          [:
            Some (0, Term.Body (Term.Lit (Term.Nat 11)));
            Some (1, Term.Body (Term.Var 0));
          :]
      in
      install st nested
        (Term.Bind
           (Term.Bound
              ( Term.App (Term.Con suc, Term.Var 0),
                split 1 [: None; Some (1, compare_predecessor) :] )));
      let at n =
        normal st (Term.App (Term.Def nested, Term.Lit (Term.Nat n)))
      in
      assert_eq ~expected:(Term.Lit (Term.Nat 11)) (at 0);
      assert_eq ~expected:(Term.Lit (Term.Nat 0)) (at 1);
      assert_eq ~expected:(Term.Lit (Term.Nat 6)) (at 7));
  it "should ensure that a match on a variable is stuck for good" (fun () ->
      let st = Term.create () in
      let _, zero, suc, plus = naturals st in
      let variable = Term.VRigid (0, []) in
      (match
         Eval.eval st (cells [ variable ])
           (Term.App (Term.App (Term.Def plus, Term.Var 0), Term.Con zero))
       with
      | Term.VBlocked (id, _, blocker) ->
          equal_int ~expected:plus id;
          equal_int ~expected:Term.rigid blocker
      | _ -> fail "a match on a variable reduced");
      match
        Eval.eval st (cells [ variable ])
          (Term.App (Term.App (Term.Def plus, numeral zero suc 1), Term.Var 0))
      with
      | Term.VCon (constructor, [ { Term.operand_raw = Term.VRigid (0, []) } ])
        ->
          equal_int ~expected:suc constructor
      | _ -> fail "a match on a constructor did not reduce");
  it "should ensure that a match on a metavariable resumes" (fun () ->
      let st = Term.create () in
      let _, zero, suc, plus = naturals st in
      let meta = Term.fresh_meta st in
      let blocked =
        Eval.eval st []
          (Term.App (Term.App (Term.Def plus, Term.Meta meta), Term.Con zero))
      in
      (match blocked with
      | Term.VBlocked (_, _, blocker) -> equal_int ~expected:meta blocker
      | _ -> fail "a match on a metavariable was not blocked");
      require
        (Eval.force st blocked == blocked)
        "an unsolved blocker was retried";
      st.Term.metas.(meta).Term.solution <-
        Some (Eval.eval st [] (numeral zero suc 1));
      require
        (Eval.quote st 0 blocked = numeral zero suc 1)
        "the match did not resume after the solution");
  it "should ensure that an undefined function blocks until it is defined"
    (fun () ->
      let st = Term.create () in
      let nat, zero, _, _ = naturals st in
      let later =
        add st "later"
          (Term.Pi (Term.explicit "n", Term.Def nat, Term.Def nat))
          (function_ ())
      in
      let waiting =
        Eval.eval st [] (Term.App (Term.Def later, Term.Con zero))
      in
      (match waiting with
      | Term.VBlocked (_, _, blocker) ->
          equal_int ~expected:(Term.undefined later) blocker;
          require
            (Term.is_undefined blocker)
            "the blocker is not an undefined function";
          equal_int ~expected:later (Term.undefined_function blocker)
      | _ -> fail "an undefined function reduced");
      install st later (Term.Bind (Term.Body (Term.Var 0)));
      require
        (Eval.quote st 0 waiting = Term.Con zero)
        "the definition was not picked up");
  it "should charge for resuming both forms of blocked evaluation" (fun () ->
      let resume_definition steps =
        let st = Term.create ~max_steps:steps () in
        let later = add st "later" set (function_ ()) in
        let waiting = Eval.eval st [] (Term.Def later) in
        install st later (Term.Body set);
        Eval.force st waiting
      in
      let resume_match steps =
        let st = Term.create ~max_steps:steps () in
        let nat, _, _, _ = naturals st in
        let match_ =
          add st "match"
            (Term.Pi (Term.explicit "n", Term.Def nat, Term.Def nat))
            (function_ ())
        in
        install st match_
          (Term.Bind
             (Term.Split_literal
                {
                  slot = 0;
                  cases = [: (Term.Nat 0, Term.Body (Term.Lit (Term.Nat 1))) :];
                  fallback = Term.Body (Term.Lit (Term.Nat 2));
                }));
        let input = Term.fresh_meta st in
        let waiting =
          Eval.eval st [] (Term.App (Term.Def match_, Term.Meta input))
        in
        st.Term.metas.(input).Term.solution <- Some (Term.VLit (Term.Nat 0));
        Eval.force st waiting
      in
      exhausts_steps (fun () -> ignore (resume_definition 1));
      exhausts_steps (fun () -> ignore (resume_match 2));
      assert_eq ~expected:(Term.VSort (Term.VUniverse Term.zero_level))
        (resume_definition 2);
      assert_eq ~expected:(Term.VLit (Term.Nat 1)) (resume_match 3));
  (* Repeating a match before its blocker is resolved returns the same value. *)
  it "should ensure that a match waits for the function it is stuck on"
    (fun () ->
      let st = Term.create ~max_steps:1000 () in
      let nat, zero, _, plus = naturals st in
      let later =
        add st "later"
          (Term.Pi (Term.explicit "n", Term.Def nat, Term.Def nat))
          (function_ ())
      in
      let stuck =
        Eval.eval st []
          (Term.App
             ( Term.App (Term.Def plus, Term.App (Term.Def later, Term.Con zero)),
               Term.Con zero ))
      in
      (match stuck with
      | Term.VBlocked (id, _, blocker) ->
          equal_int ~expected:plus id;
          (* The blocker names the undefined function, not the stuck one. *)
          equal_int ~expected:later (Term.undefined_function blocker)
      | _ -> fail "the outer match was not blocked");
      let before = Term.remaining_steps st in
      require (Eval.force st stuck == stuck) "a stuck match was rebuilt";
      equal_int ~expected:before (Term.remaining_steps st);
      (* Nested deeper, the wait is still for the same function. *)
      let nested =
        Eval.eval st []
          (Term.App
             ( Term.App
                 ( Term.Def plus,
                   Term.App
                     ( Term.App
                         ( Term.Def plus,
                           Term.App (Term.Def later, Term.Con zero) ),
                       Term.Con zero ) ),
               Term.Con zero ))
      in
      require
        (Eval.force st nested == nested)
        "a nested stuck match was rebuilt";
      install st later (Term.Bind (Term.Body (Term.Var 0)));
      require (Eval.quote st 0 stuck = Term.Con zero) "the match did not resume";
      require
        (Eval.quote st 0 nested = Term.Con zero)
        "the nested match did not resume";
      (* Resuming costs steps, so even a retry is bounded work. *)
      require (Term.remaining_steps st < before) "resuming was free");
  it "should ensure that literals are the canonical naturals" (fun () ->
      let st = Term.create () in
      let _, zero, suc, plus = naturals st in
      Term.bind_naturals st ~zero ~suc;
      require
        (normal st (numeral zero suc 3) = Term.Lit (Term.Nat 3))
        "constructors did not fold";
      require
        (normal st
           (Term.App
              ( Term.App (Term.Def plus, Term.Lit (Term.Nat 2)),
                numeral zero suc 3 ))
        = Term.Lit (Term.Nat 5))
        "the clauses do not compute on literals";
      (match (Term.global st plus).Term.definition with
      | Term.Function fn -> fn.Term.builtin <- Some Term.Nat_plus
      | _ -> fail "not a function");
      require
        (normal st
           (Term.App
              ( Term.App (Term.Def plus, Term.Lit (Term.Nat 1_000_000)),
                Term.Lit (Term.Nat 1_000_000) ))
        = Term.Lit (Term.Nat 2_000_000))
        "the literal fast path disagrees";
      (* 2^128 - 1 plus one leaves the old 128-bit range exactly. *)
      let past_128 =
        Term.natural_result (Term.Wide.of_digits ~radix:16 (String.make 32 'f'))
      in
      require
        (normal st
           (Term.App
              ( Term.App (Term.Def plus, Term.Lit past_128),
                Term.Lit (Term.Nat 1) ))
        = Term.Lit
            (Term.natural_result
               (Term.Wide.of_digits ~radix:16 ("1" ^ String.make 32 '0'))))
        "a sum past 2^128 is not exact";
      let largest =
        Term.natural_result
          (Term.Wide.of_digits ~radix:16
             (String.make (2 * Term.Wide.max_bytes) 'f'))
      in
      raises ~expected:"literal overflow"
        ~matches:(function
          | Term.Resource_exhausted Term.Literal -> true | _ -> false)
        (fun () ->
          ignore
            (Eval.eval st []
               (Term.App
                  ( Term.App (Term.Def plus, Term.Lit largest),
                    Term.Lit (Term.Nat 1) )))));
  it "should expose one successor of an open literal sum on demand" (fun () ->
      let st = Term.create ~max_depth:16 ~max_steps:256 () in
      let _, zero, suc, plus = naturals st in
      Term.bind_naturals st ~zero ~suc;
      (match (Term.global st plus).Term.definition with
      | Term.Function fn -> fn.Term.builtin <- Some Term.Nat_plus
      | _ -> fail "not a function");
      let sum n =
        Term.App (Term.App (Term.Def plus, Term.Lit (Term.Nat n)), Term.Var 0)
      in
      let term = sum 1_000_000_000 in
      let value = Eval.eval st (cells [ Term.VRigid (0, []) ]) term in
      assert_eq ~expected:term (Eval.quote st 1 value);
      (match Eval.force st value with
      | Term.VCon (head, [ tail ]) ->
          let tail = Eval.force_operand st tail in
          equal_int ~expected:suc head;
          assert_eq ~expected:(sum 999_999_999) (Eval.quote st 1 tail)
      | _ -> fail "the leading successor did not reduce");
      assert_eq ~expected:(Term.VLit (Term.Nat 1_000_000_007))
        (Eval.eval st
           (cells [ Term.VLit (Term.Nat 7) ])
           (Eval.quote st 1 value));
      st.Term.fuel <- 0;
      raises ~expected:"successor step"
        ~matches:(function
          | Term.Resource_exhausted Term.Steps -> true | _ -> false)
        (fun () -> ignore (Eval.force st value)));
  it "should keep right-recursive addition blocked on its open argument"
    (fun () ->
      let st = Term.create ~max_depth:16 ~max_steps:256 () in
      let nat, zero, suc, plus = naturals st in
      Term.bind_naturals st ~zero ~suc;
      (match (Term.global st plus).Term.definition with
      | Term.Function fn -> fn.Term.builtin <- Some Term.Nat_plus
      | _ -> fail "not a function");
      let recursive =
        Term.App (Term.App (Term.Def plus, Term.Var 2), Term.Var 0)
      in
      install st plus
        (Term.Bind
           (Term.Bind
              (Term.Split
                 {
                   slot = 1;
                   data = nat;
                   index_refinements = None;
                   branches =
                     [:
                       Some (0, Term.Body (Term.Var 1));
                       Some (1, Term.Body (Term.App (Term.Con suc, recursive)));
                     :];
                 })));
      let term =
        Term.App
          ( Term.App (Term.Def plus, Term.Lit (Term.Nat 1_000_000_000)),
            Term.Var 0 )
      in
      match
        Eval.force st (Eval.eval st (cells [ Term.VRigid (0, []) ]) term)
      with
      | Term.VBlocked (head, _, blocker) ->
          equal_int ~expected:plus head;
          equal_int ~expected:Term.rigid blocker
      | _ -> fail "exposed a successor on the wrong argument");
  it "should convert words exactly and keep the low 64 bits of a Nat" (fun () ->
      let st = Term.create () in
      let from_nat =
        add st "fromNat" set
          (Term.Primitive (Term.Word_operation Term.Word_from_nat))
      in
      let to_nat =
        add st "toNat" set
          (Term.Primitive (Term.Word_operation Term.Word_to_nat))
      in
      List.iter
        (fun (number, high, low) ->
          let word = Term.Lit (Term.Word { high; low }) in
          assert_eq ~expected:word
            (normal st
               (Term.App (Term.Def from_nat, Term.Lit (Term.Nat number))));
          assert_eq ~expected:(Term.Lit (Term.Nat number))
            (normal st (Term.App (Term.Def to_nat, word))))
        [
          (0, 0, 0);
          (0xffff_ffff, 0, 0xffff_ffff);
          (0x1_0000_0000, 1, 0);
          (max_int, max_int lsr 32, 0xffff_ffff);
        ];
      let word =
        Term.Lit (Term.Word { high = (max_int lsr 32) + 1; low = 0 })
      in
      let wide = normal st (Term.App (Term.Def to_nat, word)) in
      assert_eq
        ~expected:(Term.Lit (Term.natural_add (Term.Nat max_int) (Term.Nat 1)))
        wide;
      assert_eq ~expected:word (normal st (Term.App (Term.Def from_nat, wide))));
  it "should retry a float primitive blocked on its second operand" (fun () ->
      let st = Term.create () in
      let plus =
        add st "plus" set (Term.Primitive (Term.Float_operation Term.Float_add))
      in
      let id = Term.fresh_meta st in
      let half = Term.Lit (Term.Float 0.5) in
      let stuck =
        Eval.eval st []
          (Term.App (Term.App (Term.Def plus, half), Term.Meta id))
      in
      (match stuck with
      | Term.VBlocked (_, _, blocker) -> equal_int ~expected:id blocker
      | _ -> fail "expected a blocked sum");
      st.Term.metas.(id).Term.solution <- Some (Term.VLit (Term.Float 0.25));
      assert_eq ~expected:(Term.VLit (Term.Float 0.75)) (Eval.force st stuck));
  it "should retry word conversion when its input metavariable is solved"
    (fun () ->
      let st = Term.create () in
      let convert =
        add st "fromNat" set
          (Term.Primitive (Term.Word_operation Term.Word_from_nat))
      in
      let id = Term.fresh_meta st in
      let stuck = Eval.eval st [] (Term.App (Term.Def convert, Term.Meta id)) in
      assert_eq
        ~expected:
          (Term.VBlocked
             ( convert,
               [ Term.EApp { Term.operand_raw = Term.VFlex (id, []) } ],
               id ))
        stuck;
      st.Term.metas.(id).Term.solution <- Some (Term.VLit (Term.Nat 42));
      assert_eq
        ~expected:(Term.VLit (Term.Word { high = 0; low = 42 }))
        (Eval.force st stuck));
  it "should resume equality erasure after a nested endpoint meta is solved"
    (fun () ->
      let st = Term.create () in
      let _, refl, suc, _ = naturals st in
      let erase =
        add st "erase" set (Term.Primitive (Term.Erase_equality refl))
      in
      let meta = Term.fresh_meta st in
      let endpoint field = Term.VCon (suc, [ { Term.operand_raw = field } ]) in
      let left = endpoint (Term.VFlex (meta, [])) in
      let right = endpoint (Term.VLit (Term.Nat 42)) in
      let ignored = Term.VDef (Term.erased, []) in
      let partial =
        List.fold_left (Eval.apply st)
          (Term.VDef (erase, []))
          [ ignored; ignored; left; right ]
      in
      let stuck = Eval.apply st partial ignored in
      (match stuck with
      | Term.VBlocked (id, _, blocker) ->
          equal_int ~expected:erase id;
          equal_int ~expected:meta blocker
      | _ -> fail "the endpoint meta did not block erasure");
      st.Term.metas.(meta).Term.solution <- Some (Term.VLit (Term.Nat 42));
      assert_eq ~expected:(Term.VCon (refl, [])) (Eval.force st stuck));
  it "should charge the equality erasure comparison for nested endpoints"
    (fun () ->
      let st = Term.create ~max_steps:1 () in
      let erase =
        add st "erase" set (Term.Primitive (Term.Erase_equality Term.erased))
      in
      let ignored = Term.VDef (Term.erased, []) in
      let endpoint field =
        Term.VCon
          (Term.erased, [ { Term.operand_raw = Term.VLit (Term.Nat field) } ])
      in
      let partial =
        List.fold_left (Eval.apply st)
          (Term.VDef (erase, []))
          [ ignored; ignored; endpoint 1; endpoint 2 ]
      in
      raises ~expected:"step budget"
        ~matches:(function
          | Term.Resource_exhausted Term.Steps -> true | _ -> false)
        (fun () -> ignore (Eval.apply st partial ignored)));
  it "should wait for reflexivity before reducing conversion injectivity"
    (fun () ->
      let st = Term.create () in
      let _, refl, other, _ = naturals st in
      List.iter
        (fun (conversion, input) ->
          let injective =
            add st "injective" set
              (Term.Primitive (Term.Conversion_injective (conversion, refl)))
          in
          let partial =
            Eval.apply st
              (Eval.apply st (Term.VDef (injective, [])) input)
              input
          in
          let spine proof =
            [
              Term.EApp { Term.operand_raw = proof };
              Term.EApp { Term.operand_raw = input };
              Term.EApp { Term.operand_raw = input };
            ]
          in
          let refl = Term.VCon (refl, []) in
          assert_eq ~expected:refl (Eval.apply st partial refl);
          List.iter
            (fun proof ->
              assert_eq
                ~expected:(Term.VBlocked (injective, spine proof, Term.rigid))
                (Eval.apply st partial proof))
            [ Term.VRigid (0, []); Term.VCon (other, []) ];
          let id = Term.fresh_meta st in
          let proof = Term.VFlex (id, []) in
          let stuck = Eval.apply st partial proof in
          assert_eq ~expected:(Term.VBlocked (injective, spine proof, id)) stuck;
          st.Term.metas.(id).Term.solution <- Some refl;
          assert_eq ~expected:refl (Eval.force st stuck))
        [
          ( Term.Word_to_nat_injective,
            Term.VLit (Term.Word { high = 1; low = 0 }) );
          (Term.Char_to_nat_injective, Term.VLit (Term.Character 0x10ffff));
          (Term.String_to_list_injective, Term.VLit (Term.text "λ"));
          (Term.String_from_list_injective, Term.VCon (other, []));
        ]);
  it "should reduce natural subtraction and multiplication on literals"
    (fun () ->
      let st = Term.create () in
      let nat, _, _, _ = naturals st in
      let binary builtin =
        builtin_function st ~operand:(Term.Def nat) ~result:(Term.Def nat)
          ~arity:2 builtin Term.Unreachable
      in
      let minus = binary Term.Nat_minus in
      assert_eq ~expected:(Term.Lit (Term.Nat 2)) (normal st (minus [ 5; 3 ]));
      assert_eq ~expected:(Term.Lit (Term.Nat 0)) (normal st (minus [ 3; 5 ]));
      let times = binary Term.Nat_times in
      assert_eq ~expected:(Term.Lit (Term.Nat 15)) (normal st (times [ 5; 3 ]));
      assert_eq ~expected:(Term.Lit (Term.Nat 0))
        (normal st (times [ 0; max_int ]));
      assert_eq
        ~expected:
          (Term.Lit (Term.natural_add (Term.Nat max_int) (Term.Nat max_int)))
        (normal st (times [ max_int; 2 ])));
  it "should use registered Boolean constructors for natural comparisons"
    (fun () ->
      let st = Term.create () in
      let nat, _, _, _ = naturals st in
      let bool, true_, false_ = booleans st in
      let comparison builtin =
        builtin_function st ~operand:(Term.Def nat) ~result:(Term.Def bool)
          ~arity:2 builtin (Term.Body (Term.Con true_))
      in
      let equal = comparison Term.Nat_equal in
      let less = comparison Term.Nat_less in
      assert_eq ~expected:(Term.Con true_) (normal st (equal [ 2; 3 ]));
      Term.bind_boolean st ~value:true true_;
      assert_eq ~expected:(Term.Con true_) (normal st (equal [ 2; 3 ]));
      Term.bind_boolean st ~value:false false_;
      assert_eq ~expected:(Term.Con true_) (normal st (equal [ 2; 2 ]));
      assert_eq ~expected:(Term.Con false_) (normal st (equal [ 2; 3 ]));
      assert_eq ~expected:(Term.Con true_) (normal st (less [ 2; 3 ]));
      assert_eq ~expected:(Term.Con false_) (normal st (less [ 2; 2 ])));
  it "should reduce division and modulo on both sides of the counter boundary"
    (fun () ->
      let st = Term.create () in
      let nat, _, _, _ = naturals st in
      let helper builtin =
        builtin_function st ~operand:(Term.Def nat) ~result:(Term.Def nat)
          ~arity:4 builtin Term.Unreachable
      in
      let div = helper Term.Nat_div_helper in
      let modulo = helper Term.Nat_mod_helper in
      assert_eq ~expected:(Term.Lit (Term.Nat 5))
        (normal st (div [ 5; 2; 1; 2 ]));
      assert_eq ~expected:(Term.Lit (Term.Nat 5))
        (normal st (div [ 5; 2; 2; 2 ]));
      assert_eq ~expected:(Term.Lit (Term.Nat 6))
        (normal st (div [ 5; 2; 3; 2 ]));
      assert_eq ~expected:(Term.Lit (Term.Nat 7))
        (normal st (div [ 5; 2; 8; 2 ]));
      assert_eq ~expected:(Term.Lit (Term.Nat 6))
        (normal st (modulo [ 5; 2; 1; 2 ]));
      assert_eq ~expected:(Term.Lit (Term.Nat 7))
        (normal st (modulo [ 5; 2; 2; 2 ]));
      assert_eq ~expected:(Term.Lit (Term.Nat 0))
        (normal st (modulo [ 5; 2; 3; 2 ]));
      assert_eq ~expected:(Term.Lit (Term.Nat 2))
        (normal st (modulo [ 5; 2; 8; 2 ]));
      assert_eq ~expected:(Term.Lit (Term.Nat 5))
        (normal st (div [ 5; max_int; 2; 2 ]));
      assert_eq ~expected:(Term.Lit (Term.Nat 6))
        (normal st (div [ 5; max_int - 1; 2; 0 ]));
      assert_eq
        ~expected:(Term.Lit (Term.natural_add (Term.Nat max_int) (Term.Nat 1)))
        (normal st (div [ max_int; 2; 3; 2 ]));
      assert_eq
        ~expected:(Term.Lit (Term.natural_add (Term.Nat max_int) (Term.Nat 2)))
        (normal st (modulo [ max_int; 2; 2; 2 ])));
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
      | _ -> fail "an irrelevant field was projected");
  it "should ensure that levels evaluate to maxima" (fun () ->
      let st = Term.create () in
      let a = Term.VRigid (0, []) in
      let b = Term.VRigid (1, []) in
      let quote = Eval.quote st 2 in
      let ( ||| ) = Eval.level_maximum st in
      let suc = Eval.level_successor st in
      require (quote (a ||| a) = Term.Var 1) "⊔ is not idempotent";
      require
        (quote (Term.zero_level ||| a) = Term.Var 1)
        "lzero is not neutral";
      require (quote (a ||| suc a) = quote (suc a)) "a smaller offset survived";
      require
        (quote (suc (a ||| b)) = quote (suc a ||| suc b))
        "suc does not distribute";
      require
        (quote (suc (suc Term.zero_level))
        = Term.App
            ( Term.Def Term.level_suc,
              Term.App (Term.Def Term.level_suc, Term.Def Term.level_zero) ))
        "a closed level is not a numeral";
      let max =
        Term.App
          ( Term.App (Term.Def Term.level_max, Term.Var 1),
            Term.App (Term.Def Term.level_suc, Term.Var 0) )
      in
      require
        (Eval.quote st 2 (Eval.eval st (cells [ b; a ]) max) = max)
        "a normal maximum changed");
  it "should quote level maxima in order with only meaningful components"
    (fun () ->
      let st = Term.create () in
      let a = Term.VRigid (0, []) and b = Term.VRigid (1, []) in
      let zero = Term.Def Term.level_zero in
      let suc level = Term.App (Term.Def Term.level_suc, level) in
      let maximum left right =
        Term.App (Term.App (Term.Def Term.level_max, left), right)
      in
      let quote constant atoms =
        Eval.quote st 2 (Term.VLevel (constant, atoms))
      in
      assert_eq ~expected:zero (quote 0 []);
      assert_eq ~expected:(suc (suc zero)) (quote 2 []);
      assert_eq ~expected:(suc (Term.Var 1)) (quote 0 [ (a, 1) ]);
      assert_eq
        ~expected:(maximum (suc (Term.Var 1)) (Term.Var 0))
        (quote 0 [ (a, 1); (b, 0) ]);
      assert_eq
        ~expected:
          (maximum (maximum (suc (suc zero)) (suc (Term.Var 1))) (Term.Var 0))
        (quote 2 [ (a, 1); (b, 0) ]));
  it "should share an independent maximum and merge repeated atoms" (fun () ->
      let st = Term.create () in
      let a = Term.VRigid (0, [])
      and b = Term.VRigid (1, [])
      and c = Term.VRigid (2, []) in
      let ( ||| ) = Eval.level_maximum st in
      let suc = Eval.level_successor st in
      let tail = b ||| c in
      (match (a ||| tail, tail) with
      | Term.VLevel (0, _ :: rest), Term.VLevel (0, atoms) ->
          assert (rest == atoms)
      | _ -> fail "expected a maximum of distinct variables");
      let same_a = Term.VRigid (0, []) in
      assert (
        Eval.quote st 3 (a ||| (b ||| suc same_a))
        = Eval.quote st 3 (suc a ||| b)));
  it "should share dominated level atoms without changing comparison fuel"
    (fun () ->
      let st = Term.create () in
      let a = Term.VRigid (0, []) in
      let b = Term.VRigid (1, []) in
      let c = Term.VRigid (2, []) in
      let first = (a, 0) in
      let tail = [ (c, 0) ] in
      let original = first :: (b, 1) :: tail in
      let left = Term.VLevel (0, original) in
      let before = Term.remaining_steps st in
      let right = Term.VRigid (Sys.opaque_identity 1, []) in
      (match Eval.level_maximum st left right with
      | Term.VLevel (0, atoms) ->
          require (atoms == original) "a dominated join rebuilt its atoms"
      | _ -> fail "a dominated join changed the level shape");
      assert_eq ~expected:2 (before - Term.remaining_steps st);
      let right = Term.VLevel (0, [ (right, 2) ]) in
      match Eval.level_maximum st left right with
      | Term.VLevel (0, prefix :: (atom, 2) :: rest) ->
          require (prefix == first) "the prefix entry was rebuilt";
          require (atom == b) "the previous atom representative was replaced";
          require (rest == tail) "the unchanged suffix was rebuilt"
      | _ -> fail "a raised atom changed the order or shape");
  it "should charge level comparison when atom identity does not settle it"
    (fun () ->
      let st = Term.create ~max_steps:0 () in
      let atom () = Term.VRigid (Sys.opaque_identity 0, []) in
      let a = atom () and b = atom () in
      assert_eq ~expected:a (Eval.level_maximum st a a);
      exhausts_steps (fun () -> ignore (Eval.level_maximum st a b));
      let st = Term.create ~max_steps:2 () in
      assert_eq ~expected:a (Eval.level_maximum st a b));
  it "should wait for strict inputs and retain subsequent applications"
    (fun () ->
      let st = Term.create () in
      let nat, zero, _, _ = naturals st in
      let force =
        add st "primForce" set (Term.Primitive (Term.Strict Term.Force))
      in
      let identity = Term.Lam (Term.explicit "n", Term.Var 0) in
      let neutral = strict_call force (Term.Var 0) identity in
      let rigid_value = Term.VRigid (0, []) in
      let stuck = Eval.eval st (cells [ rigid_value ]) neutral in
      (match stuck with
      | Term.VBlocked (_, _, blocker) -> equal_int ~expected:Term.rigid blocker
      | _ -> fail "strict application reduced on a neutral input");
      require (Eval.quote st 1 stuck = neutral) "a stuck application changed";
      let meta = Term.fresh_meta st in
      let waiting =
        Eval.eval st [] (strict_call force (Term.Meta meta) identity)
      in
      (match waiting with
      | Term.VBlocked (_, _, blocker) -> equal_int ~expected:meta blocker
      | _ -> fail "strict application did not remember its blocker");
      let before = Term.remaining_steps st in
      require
        (Eval.force st waiting == waiting)
        "the unresolved input was retried";
      equal_int ~expected:before (Term.remaining_steps st);
      st.Term.metas.(meta).Term.solution <- Some (Term.VCon (zero, []));
      require
        (Eval.quote st 0 waiting = Term.Con zero)
        "the solved input did not resume";
      let opaque = add st "opaque" (Term.Def nat) Term.Axiom in
      (match Eval.eval st [] (strict_call force (Term.Def opaque) identity) with
      | Term.VBlocked (_, _, blocker) -> equal_int ~expected:Term.rigid blocker
      | _ -> fail "strict application reduced on an opaque input");
      require
        (Eval.quote st 0
           (Eval.eval st [] (strict_call force (Term.Def nat) identity))
        = Term.Def nat)
        "a datatype head did not reduce";
      let constant =
        Term.Lam (Term.explicit "x", Term.Lam (Term.explicit "y", Term.Var 1))
      in
      let overapplied =
        Term.App (strict_call force (Term.Con zero) constant, Term.Def nat)
      in
      require
        (Eval.quote st 0 (Eval.eval st [] overapplied) = Term.Con zero)
        "strict application discarded a later argument";
      let lemma =
        add st "primForceLemma" set
          (Term.Primitive (Term.Strict (Term.Force_lemma zero)))
      in
      require
        (Eval.quote st 0
           (Eval.eval st [] (strict_call lemma (Term.Con zero) identity))
        = Term.Con zero)
        "the lemma did not use its stored constructor";
      let st = Term.create ~max_steps:0 () in
      let force =
        add st "primForce" set (Term.Primitive (Term.Strict Term.Force))
      in
      raises ~expected:"step budget"
        ~matches:(function
          | Term.Resource_exhausted Term.Steps -> true | _ -> false)
        (fun () -> ignore (Eval.eval st [] (strict_call force set identity))));
  it "should classify characters at the ASCII and Latin-1 boundaries" (fun () ->
      let st = Term.create () in
      let _, true_, false_ = booleans st in
      Term.bind_boolean st ~value:true true_;
      Term.bind_boolean st ~value:false false_;
      let check property name ~yes ~no =
        let primitive = text_primitive st name (Term.Char_property property) in
        let expect constructor scalar =
          assert_eq ~expected:(Term.Con constructor)
            (normal st (Term.App (primitive, Term.Lit (Term.Character scalar))))
        in
        List.iter (expect true_) yes;
        List.iter (expect false_) no
      in
      check Term.Digit "primIsDigit" ~yes:[ 0x30; 0x39 ]
        ~no:[ 0x2f; 0x3a; 0x661 ];
      check Term.Hex_digit "primIsHexDigit"
        ~yes:[ 0x30; 0x39; 0x41; 0x46; 0x61; 0x66 ]
        ~no:[ 0x2f; 0x3a; 0x40; 0x47; 0x60; 0x67; 0x661 ];
      check Term.Ascii "primIsAscii" ~yes:[ 0x7f ] ~no:[ 0x80 ];
      check Term.Latin1 "primIsLatin1" ~yes:[ 0xff ] ~no:[ 0x100 ]);
  it "should count strict evaluation against the depth budget" (fun () ->
      let run max_depth =
        let st = Term.create ~max_depth () in
        let nat, zero, _, _ = naturals st in
        let lemma =
          add st "primForceLemma" set
            (Term.Primitive (Term.Strict (Term.Force_lemma zero)))
        in
        Eval.eval st []
          (strict_call lemma (Term.Con zero)
             (Term.Lam (Term.explicit "n", Term.Def nat)))
      in
      raises ~expected:"depth budget"
        ~matches:(function
          | Term.Resource_exhausted Term.Depth -> true | _ -> false)
        (fun () -> ignore (run 0));
      match run 1 with
      | Term.VCon (_, []) -> ()
      | _ -> fail "the strict lemma did not run within its depth budget");
  it "should wrap natural character codes and replace surrogates" (fun () ->
      let st = Term.create () in
      let char = text_primitive st "primNatToChar" Term.Nat_to_char in
      List.iter
        (fun (code, scalar) ->
          assert_eq ~expected:(Term.Lit (Term.Character scalar))
            (normal st (Term.App (char, Term.Lit (Term.Nat code)))))
        [
          (0xd7ff, 0xd7ff);
          (0xd800, 0xfffd);
          (0xdfff, 0xfffd);
          (0xe000, 0xe000);
          (0x10ffff, 0x10ffff);
          (0x110000, 0);
          (0x11d800, 0xfffd);
        ]);
  it "should quote single characters at UTF-8 width and escape boundaries"
    (fun () ->
      let st = Term.create () in
      let show = text_primitive st "primShowChar" Term.Show_char in
      List.iter
        (fun (scalar, quoted) ->
          assert_eq
            ~expected:(Term.Lit (Term.text quoted))
            (normal st (Term.App (show, Term.Lit (Term.Character scalar)))))
        [
          (0, "'\\NUL'");
          (0x20, "' '");
          (0x7e, "'~'");
          (0x7f, "'\\DEL'");
          (0x80, "'\\128'");
          (0x07ff, "'\u{07ff}'");
          (0x0800, "'\u{0800}'");
          (0xfffd, "'�'");
          (0x10000, "'\u{10000}'");
        ]);
  it "should quote string suffixes and delimit ambiguous escapes" (fun () ->
      let st = Term.create () in
      let show = text_primitive st "primShowString" Term.Show_string in
      List.iter
        (fun (bytes, start, quoted) ->
          assert_eq
            ~expected:(Term.Lit (Term.text quoted))
            (normal st (Term.App (show, Term.Lit (Term.Text (bytes, start))))))
        [
          ("", 0, "\"\"");
          ("xx plain猫😀", 2, "\" plain猫😀\"");
          ( "xx pre\"mid\\post\x7fa\000z",
            2,
            "\" pre\\\"mid\\\\post\\DELa\\NULz\"" );
          ("\014H\014I", 0, "\"\\SO\\&H\\SOI\"");
          ("\x7f1", 0, "\"\\DEL1\"");
          ( "\u{0080}0\u{0080}:\u{2028}9\u{2028}/\u{2028}",
            0,
            "\"\\128\\&0\\128:\\8232\\&9\\8232/\\8232\"" );
        ]);
  it "should charge for string escapes and quotation marks" (fun () ->
      let show steps =
        let st = Term.create ~max_steps:steps () in
        let show = text_primitive st "primShowString" Term.Show_string in
        normal st (Term.App (show, Term.Lit (Term.text "\t")))
      in
      raises ~expected:"step budget"
        ~matches:(function
          | Term.Resource_exhausted Term.Steps -> true | _ -> false)
        (fun () -> ignore (show 4));
      assert_eq ~expected:(Term.Lit (Term.text "\"\\t\"")) (show 5));
  it "should convert a string suffix to ordered Unicode scalars and back"
    (fun () ->
      let st = Term.create () in
      let nil = add st "nil" set Term.Axiom
      and cons = add st "cons" set Term.Axiom in
      let to_list =
        text_primitive st "primStringToList"
          (Term.String_to_list { Term.nil; Term.cons })
      in
      let from_list =
        text_primitive st "primStringFromList"
          (Term.String_from_list { Term.nil; Term.cons })
      in
      let suffix = "a\u{0080}\u{0800}\u{10000}z" in
      let characters =
        List.fold_right
          (fun scalar tail ->
            Term.App
              (Term.App (Term.Con cons, Term.Lit (Term.Character scalar)), tail))
          [ 0x61; 0x80; 0x0800; 0x10000; 0x7a ]
          (Term.Con nil)
      in
      assert_eq ~expected:(Term.Con nil)
        (normal st (Term.App (to_list, Term.Lit (Term.text ""))));
      assert_eq ~expected:characters
        (normal st
           (Term.App (to_list, Term.Lit (Term.Text ("xx" ^ suffix, 2)))));
      assert_eq
        ~expected:(Term.Lit (Term.text suffix))
        (normal st (Term.App (from_list, characters))));
  it "should concatenate and compare strings using only their visible bytes"
    (fun () ->
      let st = Term.create () in
      let _, true_, false_ = booleans st in
      Term.bind_boolean st ~value:true true_;
      Term.bind_boolean st ~value:false false_;
      let append = text_primitive st "primStringAppend" Term.String_append in
      let equal = text_primitive st "primStringEquality" Term.String_equal in
      let call primitive left right =
        normal st
          (Term.App (Term.App (primitive, Term.Lit left), Term.Lit right))
      in
      let left = Term.Text ("xx猫", 2) and right = Term.Text ("y😀", 1) in
      assert_eq ~expected:(Term.Lit (Term.text "猫😀")) (call append left right);
      assert_eq
        ~expected:(Term.Lit (Term.text "猫😀"))
        (call append (Term.text "猫") (Term.text "😀"));
      assert_eq ~expected:(Term.Con true_)
        (call equal left (Term.Text ("z猫", 1)));
      assert_eq ~expected:(Term.Con false_) (call equal left (Term.text "犬"));
      assert_eq ~expected:(Term.Con false_) (call equal left (Term.text "猫x"));
      let bytes = "x猫" in
      assert_eq ~expected:(Term.Con true_)
        (call equal (Term.Text (bytes, 1)) (Term.Text (bytes, 1)));
      assert_eq ~expected:(Term.Con false_)
        (call equal (Term.Text (bytes, 0)) (Term.Text (bytes, 1))));
  it "should charge append for copied bytes and equality for inspected bytes"
    (fun () ->
      let call ~steps operation left right =
        let st = Term.create ~max_steps:steps () in
        let _, true_, false_ = booleans st in
        Term.bind_boolean st ~value:true true_;
        Term.bind_boolean st ~value:false false_;
        let primitive = text_primitive st "string operation" operation in
        ( true_,
          normal st
            (Term.App (Term.App (primitive, Term.Lit left), Term.Lit right)) )
      in
      let append ~steps left right =
        snd (call ~steps Term.String_append left right)
      in
      let cat = Term.text "猫" and tail = Term.Text ("xc", 1) in
      assert_eq ~expected:(Term.Lit (Term.text "c猫")) (append ~steps:5 tail cat);
      assert_eq ~expected:(Term.Lit (Term.text "猫c")) (append ~steps:5 cat tail);
      exhausts_steps (fun () -> ignore (append ~steps:4 tail cat));
      assert_eq ~expected:(Term.Lit tail) (append ~steps:1 (Term.text "") tail);
      assert_eq ~expected:(Term.Lit tail) (append ~steps:1 tail (Term.text ""));
      let same_suffix = Term.Text ("x猫", 1) in
      let true_, actual =
        call ~steps:1 Term.String_equal same_suffix same_suffix
      in
      assert_eq ~expected:(Term.Con true_) actual;
      let separate = Term.Text ("yz猫", 2) in
      let true_, actual =
        call ~steps:4 Term.String_equal same_suffix separate
      in
      assert_eq ~expected:(Term.Con true_) actual;
      exhausts_steps (fun () ->
          ignore (call ~steps:3 Term.String_equal same_suffix separate)));
  it "should show positive and negative integers at the machine limit"
    (fun () ->
      let st = Term.create () in
      let nat, _, _, _ = naturals st in
      let int = add st "Int" set (datatype ()) in
      let constructor name ordinal =
        add st name
          (Term.Pi (Term.explicit "n", Term.Def nat, Term.Def int))
          (Term.Constructor
             {
               Term.datatype = int;
               Term.ordinal;
               Term.parameters = 0;
               Term.fields = 1;
               Term.index_fields = None;
             })
      in
      let positive = constructor "pos" 0
      and negative = constructor "negsuc" 1 in
      complete st int [| positive; negative |] [||];
      let show =
        text_primitive st "primShowInteger"
          (Term.Show_int { positive; negative })
      in
      let call constructor magnitude =
        Term.App (show, Term.App (Term.Con constructor, magnitude))
      in
      List.iter
        (fun (constructor, magnitude, expected) ->
          assert_eq
            ~expected:(Term.Lit (Term.text expected))
            (normal st (call constructor (Term.Lit (Term.Nat magnitude)))))
        [
          (positive, 0, "0");
          (positive, max_int, string_of_int max_int);
          (negative, 0, "-1");
          (negative, 2, "-3");
          (negative, max_int, string_of_int min_int);
        ];
      let meta = Term.fresh_meta st in
      let awaiting = Eval.eval st [] (call negative (Term.Meta meta)) in
      (match awaiting with
      | Term.VBlocked (_, _, blocker) -> equal_int ~expected:meta blocker
      | _ -> fail "the integer did not wait for its magnitude");
      st.Term.metas.(meta).Term.solution <- Some (Term.VLit (Term.Nat 3));
      assert_eq ~expected:(Term.VLit (Term.text "-4")) (Eval.force st awaiting));
  it "should dispatch text literal cases by their visible length and bytes"
    (fun () ->
      let st = Term.create () in
      let nat, _, _, _ = naturals st in
      let string =
        add st "String" set (Term.Primitive (Term.Text_type Term.String_type))
      in
      let match_ =
        add st "classify"
          (Term.Pi (Term.explicit "input", Term.Def string, Term.Def nat))
          (function_ ())
      in
      let branch n = Term.Body (Term.Lit (Term.Nat n)) in
      install st match_
        (Term.Bind
           (Term.Split_literal
              {
                slot = 0;
                cases =
                  [:
                    (Term.text "z", branch 1);
                    (Term.text "aa", branch 2);
                    (Term.text "猫", branch 3);
                  :];
                fallback = branch 0;
              }));
      List.iter
        (fun (literal, expected) ->
          assert_eq ~expected:(Term.Lit (Term.Nat expected))
            (normal st (Term.App (Term.Def match_, Term.Lit literal))))
        [
          (Term.text "", 0);
          (Term.Text ("x猫z", 4), 1);
          (Term.Text ("preaa", 3), 2);
          (Term.text "ab", 0);
          (Term.Text ("xx猫", 2), 3);
          (Term.text "犬", 0);
          (Term.text "猫a", 0);
        ]);
  it "should find every present natural literal case at every table size"
    (fun () ->
      (* Conformance with `table-complete` and `search-sound` in eval.agda:
         each present literal selects its own branch and each absent one
         falls back, for tables whose search takes every midpoint shape. *)
      for size = 0 to 17 do
        let st = Term.create () in
        let nat, _, _, _ = naturals st in
        let match_ =
          add st "classify"
            (Term.Pi (Term.explicit "n", Term.Def nat, Term.Def nat))
            (function_ ())
        in
        install st match_
          (Term.Bind
             (Term.Split_literal
                {
                  slot = 0;
                  cases =
                    Iarray.of_list
                      (List.init size (fun index ->
                           ( Term.Nat (2 * index),
                             Term.Body (Term.Lit (Term.Nat (index + 1))) )));
                  fallback = Term.Body (Term.Lit (Term.Nat 0));
                }));
        for literal = 0 to (2 * size) + 1 do
          let expected =
            if literal mod 2 = 0 && literal < 2 * size then (literal / 2) + 1
            else 0
          in
          assert_eq ~expected:(Term.Lit (Term.Nat expected))
            (normal st
               (Term.App (Term.Def match_, Term.Lit (Term.Nat literal))))
        done
      done);
  it "should charge text pattern matching at the long comparison boundary"
    (fun () ->
      let run ~steps ~input ~pattern =
        let st = Term.create ~max_steps:steps () in
        let nat, _, _, _ = naturals st in
        let string =
          add st "String" set (Term.Primitive (Term.Text_type Term.String_type))
        in
        let match_ =
          add st "matches"
            (Term.Pi (Term.explicit "input", Term.Def string, Term.Def nat))
            (function_ ())
        in
        install st match_
          (Term.Bind
             (Term.Split_literal
                {
                  slot = 0;
                  cases = [: (pattern, Term.Body (Term.Lit (Term.Nat 1))) :];
                  fallback = Term.Body (Term.Lit (Term.Nat 0));
                }));
        normal st (Term.App (Term.Def match_, Term.Lit input))
      in
      let sample prefix count =
        Term.Text (prefix ^ String.make count 'a', String.length prefix)
      in
      let same ~steps count =
        run ~steps ~input:(sample "left" count) ~pattern:(sample "r" count)
      in
      let exhaust count steps =
        raises ~expected:"step budget"
          ~matches:(function
            | Term.Resource_exhausted Term.Steps -> true | _ -> false)
          (fun () -> ignore (same ~steps count))
      in
      assert_eq ~expected:(Term.Lit (Term.Nat 1)) (same ~steps:2 63);
      assert_eq ~expected:(Term.Lit (Term.Nat 1)) (same ~steps:3 64);
      assert_eq ~expected:(Term.Lit (Term.Nat 1)) (same ~steps:4 128);
      exhaust 64 2;
      exhaust 128 3;
      assert_eq ~expected:(Term.Lit (Term.Nat 0))
        (run ~steps:2 ~input:(sample "left" 64) ~pattern:(sample "r" 65)));
  it
    "should dispatch the last of many literal cases within a logarithmic budget"
    (fun () ->
      let st = Term.create ~max_steps:9 () in
      let nat, _, _, _ = naturals st in
      let match_ =
        add st "lookup"
          (Term.Pi (Term.explicit "n", Term.Def nat, Term.Def nat))
          (function_ ())
      in
      let cases =
        Iarray.init 256 (fun n ->
            (Term.Nat n, Term.Body (Term.Lit (Term.Nat (n + 1)))))
      in
      install st match_
        (Term.Bind
           (Term.Split_literal
              { slot = 0; cases; fallback = Term.Body (Term.Lit (Term.Nat 0)) }));
      assert_eq ~expected:(Term.Lit (Term.Nat 256))
        (normal st (Term.App (Term.Def match_, Term.Lit (Term.Nat 255)))));
  it "should expose a rigid list tail beyond an unknown character" (fun () ->
      let st = Term.create () in
      let nil = add st "nil" set Term.Axiom
      and cons = add st "cons" set Term.Axiom in
      let from_list =
        add st "primStringFromList" set
          (Term.Primitive
             (Term.Text_operation
                (Term.String_from_list { Term.nil; Term.cons })))
      in
      let head = Term.fresh_meta st in
      let prepend tail =
        Term.VCon
          ( cons,
            [
              { Term.operand_raw = tail };
              { Term.operand_raw = Term.VFlex (head, []) };
            ] )
      in
      let check expected tail =
        let input = prepend (prepend tail) in
        assert_eq
          ~expected:
            (Term.VBlocked
               (from_list, [ Term.EApp { Term.operand_raw = input } ], expected))
          (Eval.apply st (Term.VDef (from_list, [])) input)
      in
      let pending = add st "pending" set (function_ ()) in
      check Term.rigid (Term.VRigid (0, []));
      check Term.rigid (Term.VBlocked (pending, [], Term.rigid));
      check head (Term.VBlocked (pending, [], Term.undefined pending));
      check head (Term.VFlex (Term.fresh_meta st, []));
      check head (Term.VCon (nil, []));
      let rec repeat n xs = if n = 0 then xs else repeat (n - 1) (prepend xs) in
      st.Term.fuel <- 10;
      exhausts_steps (fun () ->
          check Term.rigid (repeat 16 (Term.VRigid (0, [])))));
  it "should retry list-to-string conversion after a blocked tail or head"
    (fun () ->
      let st = Term.create () in
      let nil = add st "nil" set Term.Axiom
      and cons = add st "cons" set Term.Axiom in
      let from_list =
        add st "primStringFromList" set
          (Term.Primitive
             (Term.Text_operation
                (Term.String_from_list { Term.nil; Term.cons })))
      in
      let head = Term.fresh_meta st and tail = Term.fresh_meta st in
      let input =
        Term.App (Term.App (Term.Con cons, Term.Meta head), Term.Meta tail)
      in
      let blocked = Eval.eval st [] (Term.App (Term.Def from_list, input)) in
      let blocker = function Term.VBlocked (_, _, meta) -> meta | _ -> -1 in
      equal_int ~expected:head (blocker blocked);
      st.Term.metas.(head).Term.solution <-
        Some (Term.VLit (Term.Character 0x1f600));
      let blocked = Eval.force st blocked in
      equal_int ~expected:tail (blocker blocked);
      st.metas.(tail).Term.solution <- Some (Term.VCon (nil, []));
      assert_eq ~expected:(Term.VLit (Term.text "😀")) (Eval.force st blocked));
  it "should charge for constructing the character list" (fun () ->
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
            ( Term.App (Term.Con cons, Term.Lit (Term.Character 0x41)),
              Term.Con nil )
        in
        assert_eq ~expected
          (normal st (Term.App (to_list, Term.Lit (Term.text "A"))))
      in
      exhausts_steps (fun () -> run 17);
      run 18);
  it "should charge for decoding a list into a string" (fun () ->
      let run steps =
        let st = Term.create ~max_steps:steps () in
        let nil = add st "nil" set Term.Axiom
        and cons = add st "cons" set Term.Axiom in
        let from_list =
          text_primitive st "primStringFromList"
            (Term.String_from_list { Term.nil; Term.cons })
        in
        let input =
          Term.App
            ( Term.App (Term.Con cons, Term.Lit (Term.Character 0x1f600)),
              Term.Con nil )
        in
        normal st (Term.App (from_list, input))
      in
      exhausts_steps (fun () -> ignore (run 6));
      assert_eq ~expected:(Term.Lit (Term.text "😀")) (run 7));
  it "should share string tails until half the backing bytes are consumed"
    (fun () ->
      let st = Term.create () in
      let nothing = add st "nothing" set Term.Axiom in
      let just = add st "just" set Term.Axiom
      and pair = add st "pair" set Term.Axiom in
      let split =
        add st "primStringUncons" set
          (Term.Primitive
             (Term.Text_operation
                (Term.String_uncons { Term.nothing; Term.just; Term.pair })))
      in
      let input = "a猫bcdef" in
      let next value =
        match Eval.apply st (Term.VDef (split, [])) value with
        | Term.VCon
            (outer, [ { Term.operand_raw = Term.VCon (inner, [ tail; _ ]) } ])
          when outer = just && inner = pair ->
            let tail = Eval.force_operand st tail in
            tail
        | _ -> fail "expected a character and a suffix"
      in
      let tail = next (Term.VLit (Term.text input)) in
      (match tail with
      | Term.VLit (Term.Text (bytes, start)) ->
          require (bytes == input) "the suffix did not share the backing bytes";
          equal_int ~expected:1 start
      | _ -> fail "expected a string literal");
      let short = next (next tail) in
      assert_eq ~expected:(Term.VLit (Term.text "cdef")) short;
      assert_eq
        ~expected:(Term.VLit (Term.text "b"))
        (next (Term.VLit (Term.text "ab"))));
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
      run 2);
  it "should reduce rewritten nullary constructors during quotation" (fun () ->
      let st = Term.create ~max_depth:8 () in
      let _, source, target = booleans st in
      let saved = Eval.eval st [] (Term.Con source) in
      let rule =
        Term.add_rewrite_rule st
          {
            Term.proof = Term.erased;
            Term.head = source;
            Term.uninvertible = true;
            Term.patterns = [];
            Term.arity = 0;
            Term.variables = 0;
            Term.rhs = Term.Con target;
          }
      in
      assert_eq ~expected:(Term.Con source) (Eval.quote st 0 saved);
      Term.activate_rewrite_rules st [ rule ];
      assert_eq ~expected:(Term.VCon (target, [])) (Eval.force st saved);
      assert_eq ~expected:(Term.Con target) (Eval.quote st 0 saved);
      let head = add st "neutral" set Term.Axiom in
      let nested =
        Term.VDef
          ( head,
            [
              Term.EApp { Term.operand_raw = saved };
              Term.EApp { Term.operand_raw = Term.VCon (target, []) };
            ] )
      in
      assert_eq
        ~expected:
          (Term.App (Term.App (Term.Def head, Term.Con target), Term.Con target))
        (Eval.quote st 0 nested);
      let loop =
        Term.add_rewrite_rule st
          { (Term.rewrite_rule st rule) with Term.rhs = Term.Con source }
      in
      Term.activate_rewrite_rules st [ loop ];
      raises ~expected:"depth budget"
        ~matches:(function
          | Term.Resource_exhausted Term.Depth -> true | _ -> false)
        (fun () -> ignore (Eval.quote st 0 saved)));
  it "should reuse a repeated binary operand only within its application"
    (fun () ->
      let st = Term.create () in
      let fn = add st "binary" set Term.Axiom in
      let arg = Term.App (Term.Def fn, Term.Var 0) in
      let check point arg' shared =
        let result =
          Eval.eval st
            (cells [ Term.VLit (Term.Nat point) ])
            (Term.App (Term.App (Term.Def fn, arg), arg'))
        in
        match result with
        | Term.VDef (id, [ Term.EApp last; Term.EApp first ]) ->
            let last = Eval.force_operand st last in
            let first = Eval.force_operand st first in
            equal_int ~expected:fn id;
            assert_eq ~expected:shared (first == last);
            assert_eq
              ~expected:
                (Term.VDef
                   ( fn,
                     [
                       Term.EApp
                         { Term.operand_raw = Term.VLit (Term.Nat point) };
                     ] ))
              first;
            assert_eq
              ~expected:
                (Eval.eval st (cells [ Term.VLit (Term.Nat point) ]) arg')
              last
        | _ -> fail "missing operands"
      in
      check 3 arg true;
      check 7 arg true;
      check 7 (Term.App (Term.Def fn, Term.Lit (Term.Nat 9))) false;
      Eval.with_operand_capture st ~quotation:Term.erased ~return:None
        (fun () -> check 7 arg false);
      let _, source, target = booleans st in
      let rule =
        Term.add_rewrite_rule st
          {
            Term.proof = Term.erased;
            Term.head = source;
            Term.uninvertible = true;
            Term.patterns = [];
            Term.arity = 0;
            Term.variables = 0;
            Term.rhs = Term.Con target;
          }
      in
      Term.activate_rewrite_rules st [ rule ];
      check 7 arg false);
  it "should finish colliding negative reads before visiting another branch"
    (fun () ->
      let st = Term.create () in
      let fn = add st "binary" set Term.Axiom in
      st.Term.faces <- { st.faces with Term.path = fn };
      let rec grow n child =
        if n = 0 then child
        else
          grow (n - 1)
            (Term.VDef
               ( fn,
                 [
                   Term.EApp { Term.operand_raw = child };
                   Term.EApp { Term.operand_raw = child };
                 ] ))
      in
      let shared = grow 18 (Term.VRigid (0, [])) in
      let count = ref 0 in
      let member _ =
        incr count;
        false
      in
      assert_eq ~expected:false (Eval.readback_may_call st 1 member shared);
      require (!count < 20000) "revisited colliding children";
      let before = Gc.allocated_bytes () in
      let body = Eval.quote st 1 shared in
      require (Gc.allocated_bytes () -. before < 8_000_000.) "rebuilt the tree";
      (match body with
      | Term.App (Term.App (_, a), b) ->
          require (a == b) "lost the shared subtree"
      | _ -> fail "missing applications");
      let hole = Term.fresh_meta st in
      let both =
        Term.VDef
          ( fn,
            [
              Term.EApp { Term.operand_raw = shared };
              Term.EApp { Term.operand_raw = Term.VFlex (hole, []) };
            ] )
      in
      assert_eq ~expected:true (Eval.readback_has_meta st 1 (( = ) hole) both);
      st.metas.(hole).Term.solution <- Some (Term.VLit (Term.Nat 0));
      assert_eq ~expected:false (Eval.readback_has_meta st 1 (( = ) hole) both);
      equal_int ~expected:0 st.depth);
  it "should read a repeated value back once as a shared subterm" (fun () ->
      let st = Term.create () in
      let pair = add st "pair" set Term.Axiom in
      (* Each value holds its predecessor twice: the tree doubles per step,
         the graph grows by one node. The step's literal sets apart values
         whose shapes the structural hash would otherwise see as equal. *)
      let rec graph step =
        if step = 0 then Term.VLit (Term.Nat 0)
        else
          let inner = graph (step - 1) in
          Term.VDef
            ( pair,
              [
                Term.EApp { Term.operand_raw = inner };
                Term.EApp { Term.operand_raw = inner };
                Term.EApp { Term.operand_raw = Term.VLit (Term.Nat step) };
              ] )
      in
      let rec tree step =
        if step = 0 then Term.Lit (Term.Nat 0)
        else
          let inner = tree (step - 1) in
          Term.App
            ( Term.App
                (Term.App (Term.Def pair, Term.Lit (Term.Nat step)), inner),
              inner )
      in
      assert_eq ~expected:(tree 14) (Eval.quote st 0 (graph 14));
      match Eval.quote st 0 (graph 48) with
      | Term.App (Term.App (_, left), right) ->
          require (left == right) "a repeated value was read back twice"
      | _ -> fail "expected an application of the pair");
  it "should share completed projected reads only within one binder level"
    (fun () ->
      let binder = Term.explicit "i" in
      let rec graph n =
        if n = 0 then Term.VRigid (0, [])
        else
          let child = graph (n - 1) in
          Term.VDef
            ( Term.erased,
              [
                Term.EApp { Term.operand_raw = child };
                Term.EApp { Term.operand_raw = child };
                Term.EApp { Term.operand_raw = Term.VLit (Term.Nat n) };
              ] )
      in
      let value = graph 14 in
      let under =
        Term.VLam
          ( binder,
            {
              Term.env = [ { Term.operand_raw = value } ];
              Term.body = Term.Var 1;
            } )
      in
      let input =
        Term.VDef
          ( Term.erased,
            [
              Term.EApp { Term.operand_raw = under };
              Term.EApp { Term.operand_raw = value };
              Term.EApp { Term.operand_raw = value };
            ] )
      in
      let expected = Eval.quote_line (Term.create ()) 1 input in
      let shared = function
        | Term.App (Term.App (Term.App (_, first), second), Term.Lam (_, third))
          ->
            require (first != third) "reused a quotation under another binder";
            first == second
        | _ -> fail "missing projected fields"
      in
      List.iter
        (fun eval_mode ->
          let st = Term.create ~eval_mode () in
          let result = Eval.quote_line st 1 input in
          assert_eq ~expected result;
          assert_eq ~expected:true (shared result);
          equal_int ~expected:0 (Term.depth st);
          let captured =
            Eval.with_operand_capture st ~quotation:Term.erased ~return:None
              (fun () -> Eval.quote_line st 1 input)
          in
          require (not (shared captured)) "shared a captured operand")
        [ Term.Reference; Term.Projection; Term.Cached; Term.Native ];
      let limited = Term.create ~eval_mode:Term.Native ~max_depth:8 () in
      raises ~expected:"depth budget"
        ~matches:(function
          | Term.Resource_exhausted Term.Depth -> true | _ -> false)
        (fun () -> ignore (Eval.quote_line limited 1 input)));
  it "should guard rebuilt variables even at a forced bucket collision"
    (fun () ->
      let table = Eval.Recent.create () in
      Eval.Recent.start table;
      let binder = Term.explicit "i" in
      let code = Term.App (Term.Var 1, Term.Var 0) in
      let close binder body value =
        Term.VLam (binder, { Term.env = [ { Term.operand_raw = value } ]; body })
      in
      let line i = close binder code (Term.VRigid (i, [])) in
      let first = line 2 and second = line 2 in
      let saved = Term.Lam (binder, code) in
      Eval.Recent.remember table 0 3 first saved;
      let lookup =
        Eval.Recent.find_matching Eval.Recent.Reopened_variables table 0
      in
      let result = function Null -> None | This term -> Some term in
      assert_eq ~expected:None (result (Eval.Recent.find table 0 3 second));
      assert_eq ~expected:(Some saved) (result (lookup 3 second));
      assert_eq ~expected:None (result (lookup 4 second));
      let miss x = assert_eq ~expected:None (result (lookup 3 x)) in
      miss (line 1);
      miss (close (Term.explicit "j") code (Term.VRigid (2, [])));
      miss
        (close binder (Term.App (Term.Var 0, Term.Var 1)) (Term.VRigid (2, [])));
      miss (close binder code (Term.VRigid (2, [ Term.EProj (0, 4) ])));
      miss (close binder code (Term.VFlex (2, []))));
  it "should reuse rebuilt lambdas only with the same captures and code"
    (fun () ->
      let binder = Term.explicit "i" and body = Term.Var 1 in
      let rec graph n =
        if n = 0 then Term.VRigid (0, [])
        else
          let child = graph (n - 1) in
          Term.VDef
            ( Term.erased,
              [
                Term.EApp { Term.operand_raw = child };
                Term.EApp { Term.operand_raw = child };
              ] )
      in
      let env = [ { Term.operand_raw = graph 14 } ] in
      let close env = Term.VLam (binder, { Term.env; Term.body }) in
      let first = close env and second = close (Sys.opaque_identity env) in
      require (first != second) "expected independent wrappers";
      let pair v =
        Term.VDef
          ( Term.erased,
            [
              Term.EApp { Term.operand_raw = v };
              Term.EApp { Term.operand_raw = first };
            ] )
      in
      let shared = function
        | Term.App (Term.App (_, a), b) -> a == b
        | _ -> fail "missing lambda pair"
      in
      let st = Term.create () in
      let read = Eval.quote_line st 1 in
      let both = pair second in
      assert_eq ~expected:(Eval.quote st 1 both) (read both);
      require (shared (read both)) "opened a rebuilt lambda twice";
      let table = Eval.Recent.create () in
      Eval.Recent.start table;
      Eval.Recent.remember table 0 1 first body;
      let miss v =
        match Eval.Recent.find table 0 1 v with
        | This _ -> fail "reused a different lambda at the same hash"
        | Null -> ()
      in
      miss (close [ { Term.operand_raw = Term.VRigid (1, []) } ]);
      miss (Term.VLam (Term.explicit "j", { Term.env; Term.body }));
      miss (Term.VLam (binder, { Term.env; Term.body = Term.Var 0 }));
      st.Term.faces <- { st.faces with Term.path = 0 };
      require (shared (Eval.quote st 1 both)) "reopened a shared cubical lambda";
      let same_at policy =
        let table = Eval.Quoted.create ~policy () in
        Eval.Quoted.add table ~hash:0 first 1 body;
        fun level value ->
          match Eval.Quoted.find table ~hash:0 value level with
          | This term -> term == body
          | Null -> false
      in
      assert_eq ~expected:false (same_at Eval.Quoted.Primary 1 second);
      List.iter
        (fun policy ->
          let found = same_at policy in
          assert_eq ~expected:true (found 1 second);
          assert_eq ~expected:false (found 2 second);
          assert_eq ~expected:false
            (found 1 (close [ { Term.operand_raw = Term.VRigid (1, []) } ]));
          assert_eq ~expected:false
            (found 1 (Term.VLam (Term.explicit "j", { Term.env; Term.body })));
          assert_eq ~expected:false
            (found 1 (Term.VLam (binder, { Term.env; Term.body = Term.Var 0 }))))
        [ Eval.Quoted.Siblings; Eval.Quoted.Faces ];
      let meta = Term.fresh_meta st in
      let solution v = Eval.quote_full_solution st meta 1 (pair v) in
      (match solution second with
      | This term -> require (shared term) "duplicated a checked solution"
      | Null -> fail "missing solution");
      let blocked v =
        match solution (close [ { Term.operand_raw = v } ]) with
        | Null -> ()
        | This _ -> fail "skipped a scope or occurrence check"
      in
      blocked (Term.VFlex (meta, []));
      blocked (Term.VRigid (2, []));
      equal_int ~expected:0 (Term.depth st));
  it "should replace colliding recent reads without trusting their hash"
    (fun () ->
      let table = Eval.Recent.create () in
      Eval.Recent.start table;
      let values =
        Array.init (Eval.Recent.ways + 1) (fun i -> Term.VLit (Term.Nat i))
      in
      Array.iteri
        (fun i value -> Eval.Recent.remember table 0 1 value (Term.Var i))
        values;
      let found i level =
        match Eval.Recent.find table 0 level values.(i) with
        | This term ->
            assert_eq ~expected:(Term.Var i) term;
            true
        | Null -> false
      in
      require (not (found 0 1)) "retained an evicted value";
      require (not (found 1 2)) "ignored the binder level";
      require (found 1 1 && found Eval.Recent.ways 1) "lost a recent value");
  it "should keep primary reads when a face quotation rotates its collisions"
    (fun () ->
      let values =
        Array.init
          (Eval.Quoted.max_probes + Eval.Recent.ways + 1)
          (fun i -> Term.VRigid (i, []))
      in
      let fill faces =
        let table =
          Eval.Quoted.create
            ~policy:(if faces then Eval.Quoted.Faces else Eval.Quoted.Primary)
            ()
        in
        Array.iteri
          (fun i v -> Eval.Quoted.add table ~hash:0 v 1 (Term.Var i))
          values;
        table
      in
      let ordinary = fill false and faces = fill true in
      let present table i =
        match Eval.Quoted.find table ~hash:0 values.(i) 1 with
        | This term ->
            assert_eq ~expected:(Term.Var i) term;
            true
        | Null -> false
      in
      let last = Array.length values - 1 in
      for i = 0 to Eval.Quoted.max_probes - 1 do
        require (present ordinary i && present faces i) "lost a primary read"
      done;
      require (not (present ordinary last)) "rotated an ordinary read";
      require
        (not (present faces Eval.Quoted.max_probes))
        "kept an expired collision";
      require (present faces last) "dropped the most recent read";
      let miss v level =
        match Eval.Quoted.find faces ~hash:0 v level with
        | Null -> ()
        | This _ -> fail "shared a different value or binder level"
      in
      miss values.(last) 2;
      miss (Term.VRigid (last, [])) 1);
  it "should keep a quotation table's entries as it grows" (fun () ->
      let table = Eval.Quoted.create () in
      let count = 3 * Eval.Quoted.initial_capacity in
      let values = Array.init count (fun step -> Term.VLit (Term.Nat step)) in
      let terms = Array.init count (fun step -> Term.Lit (Term.Nat step)) in
      let hash value = Eval.Quoted.hash_key value 0 in
      Array.iteri
        (fun step value ->
          Eval.Quoted.add table ~hash:(hash value) value 0 terms.(step))
        values;
      require
        (Array.length table.Eval.Quoted.levels > Eval.Quoted.initial_capacity)
        "the table did not grow";
      (* Probing stops after eight slots, so a value can go unrecorded, but a
         recorded value keeps its own term through each doubling. *)
      let found = ref 0 in
      Array.iteri
        (fun step value ->
          match Eval.Quoted.find table ~hash:(hash value) value 0 with
          | This term ->
              require (term == terms.(step)) "a value found another term";
              incr found
          | Null -> ())
        values;
      require (2 * !found > count) "most recorded values were lost";
      (* Identity, not structure, finds an entry. *)
      let copy = Term.VLit (Term.Nat 0) in
      match Eval.Quoted.find table ~hash:(hash copy) copy 0 with
      | This _ -> fail "a structurally equal value found an entry"
      | Null -> ());
  it "should read a chain deeper than the sharing threshold back whole"
    (fun () ->
      let st = Term.create () in
      let pair = add st "pair" set Term.Axiom in
      (* The table starts partway down the chain, so most levels are looked up
         in it, and a missed lookup reads the level back again. *)
      let depth = 6000 in
      let rec graph step inner =
        if step > depth then inner
        else
          graph (step + 1)
            (Term.VDef
               ( pair,
                 [
                   Term.EApp { Term.operand_raw = inner };
                   Term.EApp { Term.operand_raw = inner };
                   Term.EApp { Term.operand_raw = Term.VLit (Term.Nat step) };
                 ] ))
      in
      let rec check step term =
        match term with
        | Term.Lit (Term.Nat 0) -> equal_int ~expected:0 step
        | Term.App
            ( Term.App
                (Term.App (Term.Def head, Term.Lit (Term.Nat found)), left),
              _ ) ->
            require
              (head = pair && found = step)
              "a level of the chain was read back wrongly";
            check (step - 1) left
        | _ -> fail "expected an application of the pair"
      in
      check depth (Eval.quote st 0 (graph 1 (Term.VLit (Term.Nat 0)))));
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
        ]);
  let transport_fixture st =
    let interval = add st "I" set (Term.Primitive Term.Interval_type) in
    let zero =
      add st "i0" (Term.Def interval) (Term.Primitive Term.Interval_zero)
    in
    let one =
      add st "i1" (Term.Def interval) (Term.Primitive Term.Interval_one)
    in
    let min = add st "min" set (Term.Primitive Term.Interval_min) in
    let max = add st "max" set (Term.Primitive Term.Interval_max) in
    let endpoints = { Term.zero; Term.one; Term.min; Term.max } in
    let negation =
      add st "neg" set (Term.Primitive (Term.Interval_negation endpoints))
    in
    let names = { Term.interval; Term.endpoints; Term.negation } in
    let transp =
      add st "transp" set (Term.Primitive (Term.Kan (Term.Transport, names)))
    in
    (names, transp)
  in
  it "should restrict Glue branch inputs to earlier levels and live captures"
    (fun () ->
      let st = Term.create () in
      let binder = Term.explicit "i" in
      let lam values body =
        Term.VLam (binder, { Term.env = cells values; body })
      in
      let held =
        Term.VRigid (0, [ Term.EApp { Term.operand_raw = Term.VRigid (1, []) } ])
      in
      let dead =
        Term.VRigid (1, [ Term.EApp { Term.operand_raw = Term.VRigid (2, []) } ])
      in
      let pair =
        Term.VCon
          ( 0,
            [
              { Term.operand_raw = held };
              { Term.operand_raw = Term.VLit (Term.Nat 1) };
            ] )
      in
      let source = lam [ dead; pair ] (Term.Var 2) in
      let forward = lam [ source ] (Term.App (Term.Var 1, Term.Var 0)) in
      let accepts xs = Eval.glue_inputs st forward 2 (cells xs) in
      assert_eq ~expected:true (accepts [ held; pair; Term.VRigid (1, []) ]);
      assert_eq ~expected:false (accepts [ dead ]);
      assert_eq ~expected:false (accepts [ Term.VRigid (2, []) ]);
      let copy =
        Term.VRigid
          ( Sys.opaque_identity 0,
            [ Term.EApp { Term.operand_raw = Term.VRigid (1, []) } ] )
      in
      require (copy != held) "merged the independent capture";
      assert_eq ~expected:held copy;
      assert_eq ~expected:false (accepts [ copy ]);
      let applied tail =
        let path = Term.VDef (0, tail) in
        lam [ path; dead ] (Term.Var 1)
      in
      let captured =
        applied
          [
            Term.EApp { Term.operand_raw = held };
            Term.EApp { Term.operand_raw = copy };
          ]
      in
      assert_eq ~expected:true (Eval.glue_inputs st captured 2 (cells [ held ]));
      assert_eq ~expected:false
        (Eval.glue_inputs st captured 2 (cells [ copy ]));
      assert_eq ~expected:false
        (Eval.glue_inputs st captured 2 (cells [ dead ]));
      let projected =
        applied [ Term.EProj (0, 0); Term.EApp { Term.operand_raw = held } ]
      in
      assert_eq ~expected:false
        (Eval.glue_inputs st projected 2 (cells [ held ]));
      let copies = List.init 8 (fun _ -> held) in
      assert_eq ~expected:true (accepts copies);
      assert_eq ~expected:false (accepts (held :: copies));
      let at n = lam (List.init n (fun _ -> held)) (Term.Var n) in
      assert_eq ~expected:true (Eval.glue_inputs st (at 16) 2 (cells [ held ]));
      assert_eq ~expected:false (Eval.glue_inputs st (at 17) 2 (cells [ held ])));

  let glue_fixture st =
    let a = add st "A" set (datatype ()) in
    complete st a [||] [||];
    let sigma = add st "Pair" set (datatype ~record:true ()) in
    let ctor =
      add st "pair" set
        (Term.Constructor
           {
             Term.datatype = sigma;
             ordinal = 0;
             parameters = 0;
             fields = 2;
             index_fields = None;
           })
    in
    let fst = add st "fst" set (function_ ()) in
    let snd = add st "snd" set Term.Axiom in
    complete st sigma [| ctor |] [| fst; snd |];
    let equiv_fun = add st "forward" set (function_ ()) in
    let kit = { Term.equiv_fun; fst; snd; proof = fst } in
    (a, ctor, kit)
  in
  it "should rebind the shared partial union at both Glue endpoints" (fun () ->
      let check eval_mode =
        let st = Term.create ~eval_mode () in
        let names, transp = transport_fixture st in
        let a, ctor, ({ Term.equiv_fun; fst; snd; _ } as kit) =
          glue_fixture st
        in
        let tree = Term.Bind (Term.Body (Term.Proj (Term.Var 0, 0, fst))) in
        install st fst tree;
        (Term.global st fst).call_plan <- Term.compile_call tree;
        let body = Term.App (Term.Def fst, Term.Var 0) in
        install st equiv_fun
          (Term.Bind
             (Term.Bind (Term.Bind (Term.Bind (Term.Bind (Term.Body body))))));
        let glue =
          add st "Glue" set
            (Term.Primitive (Term.Kan (Term.Glue_type kit, names)))
        in
        let union =
          add st "union" set
            (Term.Primitive (Term.Partial_union names.endpoints))
        in
        let b = Term.explicit "x" in
        let lam body = Term.Lam (b, body) in
        let app head args =
          List.fold_left (fun f x -> Term.App (f, x)) (Term.Def head) args
        in
        let pair x y = Term.App (Term.App (Term.Con ctor, x), y) in
        let point = Term.Var 0 and level = Term.Def Term.level_zero in
        let neg = app names.negation [ point ] in
        let face = app names.endpoints.max [ neg; point ] in
        let mark = pair (Term.Var 0) (Term.Var 2) in
        let branch image centre =
          let proof = lam (pair (pair centre set) set) in
          lam (pair (Term.Def a) (pair (lam image) (pair proof set)))
        in
        let left = branch mark (Term.Var 0)
        and right = branch (Term.Var 0) mark in
        let system = app union [ level; neg; point; lam set; left; right ] in
        let project =
          lam (Term.Proj (Term.App (Term.Var 1, Term.Var 0), 1, snd))
        in
        let equiv = Term.App (lam project, system) in
        let family =
          Eval.eval st []
            (lam
               (app glue
                  [ level; level; Term.Def a; face; lam (Term.Def a); equiv ]))
        in
        let zero = Term.VDef (names.endpoints.zero, []) in
        let one = Term.VDef (names.endpoints.one, []) in
        let base = Term.VRigid (0, []) in
        let expected =
          Term.VCon
            ( ctor,
              [
                { Term.operand_raw = one };
                {
                  Term.operand_raw =
                    Term.VCon
                      ( ctor,
                        [
                          { Term.operand_raw = zero };
                          { Term.operand_raw = base };
                        ] );
                };
              ] )
        in
        let move st =
          let start = Term.remaining_steps st in
          assert_eq ~expected
            (Eval.apply_global st transp
               [ Term.zero_level; family; zero; base ]);
          equal_int ~expected:0 (Term.depth st);
          start - Term.remaining_steps st
        in
        let ordinary = move st in
        st.faces <- { st.faces with union };
        let direct = move st in
        require (direct < ordinary) "read back both partial branches";
        (Term.global st union).sealed <- true;
        equal_int ~expected:ordinary (move st);
        (Term.global st union).sealed <- false;
        let record =
          add st "R"
            (Term.Pi (b, set, set))
            (datatype ~record:true ~parameters:1 ())
        in
        complete st record [||] [||];
        let fixed =
          Term.VDef
            (record, [ Term.EApp { Term.operand_raw = Term.VRigid (4, []) } ])
        in
        let universe = Term.VRigid (1, []) in
        let lines ty =
          let family =
            Eval.eval st
              (cells [ fixed; universe ])
              (lam
                 (app glue
                    [ Term.Var 2; level; ty; face; lam (Term.Def a); equiv ]))
          in
          match
            Eval.apply_global st transp [ Term.zero_level; family; zero; base ]
          with
          | Term.VCon
              ( _,
                [
                  target;
                  {
                    Term.operand_raw =
                      Term.VDef
                        ( id,
                          [
                            Term.EApp image;
                            Term.EApp extent;
                            Term.EApp types;
                            Term.EApp levels;
                          ] );
                  };
                ] ) ->
              let target = Eval.force_operand st target in
              let image = Eval.force_operand st image in
              let extent = Eval.force_operand st extent in
              let types = Eval.force_operand st types in
              let levels = Eval.force_operand st levels in
              equal_int ~expected:transp id;
              assert_eq ~expected:one target;
              assert_eq ~expected:zero extent;
              assert_eq
                ~expected:
                  (Term.VCon
                     ( ctor,
                       [
                         { Term.operand_raw = zero };
                         { Term.operand_raw = base };
                       ] ))
                image;
              assert_eq ~expected:universe (Eval.apply st levels one);
              types
          | _ -> fail "lost the transport along the base"
        in
        let constant = lines (Term.Var 1) in
        require (Eval.apply st constant zero == fixed) "rebuilt a constant base";
        require
          (Eval.apply st constant one == fixed)
          "changed the captured base";
        let varying = lines (app record [ point ]) in
        List.iter
          (fun p ->
            assert_eq
              ~expected:
                (Term.VDef (record, [ Term.EApp { Term.operand_raw = p } ]))
              (Eval.apply st varying p))
          [ zero; one ];
        let limited = Term.fork st ~fuel:(direct - 1) in
        raises ~expected:"Glue branch step limit"
          ~matches:(function
            | Term.Resource_exhausted Term.Steps -> true | _ -> false)
          (fun () -> ignore (move limited))
      in
      List.iter check
        [ Term.Reference; Term.Projection; Term.Cached; Term.Native ]);

  it "should demand only the image field of a checked Glue equivalence"
    (fun () ->
      let check eval_mode =
        let st = Term.create ~eval_mode () in
        let names, transp = transport_fixture st in
        let a, ctor, ({ Term.equiv_fun; fst; _ } as kit) = glue_fixture st in
        let tree =
          Term.Bind (Term.Bind (Term.Body (Term.Proj (Term.Var 0, 0, fst))))
        in
        install st fst tree;
        let field = Term.global st fst in
        let forward slot =
          let body =
            Term.App (Term.App (Term.Def fst, Term.Var 2), Term.Var slot)
          in
          Term.Bind
            (Term.Bind (Term.Bind (Term.Bind (Term.Bind (Term.Body body)))))
        in
        install st equiv_fun (forward 0);
        let b = Term.explicit "x" in
        let lam x = Term.Lam (b, x) in
        let pair x y = Term.App (Term.App (Term.Con ctor, x), y) in
        (* Mark the forward image with the source point and the chosen centre
         with the target point. Both must survive closing the line. *)
        let marked = pair (Term.Var 0) (Term.Var 2) in
        let proof = lam (pair (pair marked set) set) in
        let equiv =
          Eval.eval st
            (cells [ Term.VRigid (0, []) ])
            (lam (pair (lam marked) (pair proof set)))
        in
        let delay = add st "delay" set (function_ ()) in
        install st delay (Term.Bind (Term.Body (Term.Var 0)));
        let side =
          Eval.eval st [] (lam (Term.App (Term.Def delay, Term.Def a)))
        in
        let base = Term.VRigid (1, []) in
        let tag x point =
          Term.VCon
            ( ctor,
              [
                { Term.operand_raw = Term.VDef (point, []) };
                { Term.operand_raw = x };
              ] )
        in
        let expected =
          tag (tag base names.endpoints.zero) names.endpoints.one
        in
        let run st side =
          let before = Term.remaining_steps st in
          assert_eq ~expected
            (Eval.transport_glue st transp names 0 kit side Term.zero_level
               Term.zero_level
               (Term.VDef (a, []))
               side equiv base);
          equal_int ~expected:0 (Term.depth st);
          before - Term.remaining_steps st
        in
        let ordinary = run st side in
        field.call_plan <- Term.compile_call tree;
        let reduced = run st side in
        let simple = Eval.eval st [] (lam (Term.Def a)) in
        equal_int ~expected:reduced (run st simple);
        require (reduced < ordinary) "evaluated an unused type line";
        let limited = Term.fork st ~fuel:(reduced - 1) in
        raises ~expected:"image step limit"
          ~matches:(function
            | Term.Resource_exhausted Term.Steps -> true | _ -> false)
          (fun () -> ignore (run limited side));
        let fallback () =
          assert_eq ~expected:Term.Ordinary_call
            (Eval.glue_image_field st equiv_fun)
        in
        Eval.with_operand_capture st ~quotation:Term.erased ~return:None
          fallback;
        st.call_inference <- Term.Lossy;
        fallback ();
        st.call_inference <- Term.Unique;
        field.sealed <- true;
        fallback ();
        field.sealed <- false;
        install st equiv_fun (Term.Bind (forward 0));
        fallback ();
        install st equiv_fun (forward 1);
        fallback ();
        install st equiv_fun (forward 0);
        install st fst (Term.Bind (Term.Bind (Term.Body (Term.Var 1))));
        fallback ()
      in
      List.iter check
        [ Term.Reference; Term.Projection; Term.Cached; Term.Native ]);

  it "should keep only in-scope family calls in a lossy signature" (fun () ->
      let st = Term.create () in
      let id = add st "constant" set (function_ ()) in
      install st id (Term.Bind (Term.Body (Term.Lit (Term.Nat 4))));
      let call =
        Term.VCall
          ( id,
            [ Term.EApp { Term.operand_raw = Term.VRigid (0, []) } ],
            Term.VLit (Term.Nat 4) )
      in
      let ordinary = Term.Lit (Term.Nat 4) in
      assert_eq ~expected:ordinary (Eval.quote_signature st 1 call);
      st.Term.call_inference <- Term.Lossy;
      assert_eq
        ~expected:(Term.App (Term.Def id, Term.Var 0))
        (Eval.quote_signature st 1 call);
      assert_eq ~expected:ordinary (Eval.quote st 1 call);
      assert_eq ~expected:ordinary (Eval.quote_signature st 0 call);
      equal_int ~expected:0 (Term.depth st);
      let limited = Term.fork st ~fuel:0 in
      raises ~expected:"signature quotation budget"
        ~matches:(function
          | Term.Resource_exhausted Term.Steps -> true | _ -> false)
        (fun () -> ignore (Eval.quote_signature limited 1 call)));
  it "should read a lossy line without allocating discarded call spines"
    (fun () ->
      List.iter
        (fun eval_mode ->
          let st = Term.create ~eval_mode () in
          st.Term.call_inference <- Term.Lossy;
          let binder = Term.explicit "i" in
          let id = add st "identity" set (function_ ()) in
          install st id (Term.Bind (Term.Body (Term.Var 0)));
          let body = Term.App (Term.Def id, Term.Var 0) in
          let family = Term.VLam (binder, { Term.env = []; body }) in
          let image = Term.Lam (binder, Term.Var 0) in
          let signature = Term.Lam (binder, body) in
          let call = Term.App (Term.Def id, image) in
          let captured =
            Term.VLam
              ( binder,
                {
                  Term.env = [ { Term.operand_raw = Eval.eval st [] call } ];
                  body = Term.App (Term.Var 1, Term.Var 0);
                } )
          in
          let check_read cost family expected =
            let before = st.fuel in
            assert_eq ~expected:image (Eval.quote_line st 0 family);
            equal_int ~expected:cost (before - st.fuel);
            assert_eq ~expected (Eval.quote_signature st 0 family)
          in
          Eval.with_record_lines st (fun () ->
              check_read 1 family signature;
              check_read 0 captured
                (Term.Lam (binder, Term.App (call, Term.Var 0))));
          let limited = Term.fork st ~fuel:0 in
          raises ~expected:"line step limit"
            ~matches:(function
              | Term.Resource_exhausted Term.Steps -> true | _ -> false)
            (fun () -> ignore (Eval.quote_line limited 0 family));
          limited.fuel <- 100;
          Term.restore_depth limited 0;
          assert_eq ~expected:signature (Eval.quote_signature limited 0 family))
        [ Term.Reference; Term.Projection; Term.Cached; Term.Native ]);
  it "should capture only independent parts of an open universe line" (fun () ->
      let check eval_mode =
        let st = Term.create ~eval_mode () in
        let head = add st "pair" set Term.Axiom in
        let point = Term.VRigid (1, []) and fixed = Term.VRigid (0, []) in
        let binder = Term.explicit "x" in
        let pair x y = Term.App (Term.App (Term.Def head, x), y) in
        let wall =
          Term.VLam
            ( binder,
              {
                Term.env = cells [ point; fixed ];
                body = pair (Term.Var 1) (Term.Var 2);
              } )
        in
        let value = Eval.apply_global st head [ wall; point ] in
        let ordinary = Eval.abstract_line st 1 in
        let fast value =
          Eval.close_transport_line st 1
            (fun _ -> fail "unexpected readback")
            value
        in
        let line = fast value in
        List.iter
          (fun at ->
            let read line = Eval.quote st 2 (Eval.apply st line at) in
            assert_eq ~expected:(read (ordinary value)) (read line))
          [ fixed; point; Term.VLit (Term.Nat 1) ];
        require (Eval.apply st (fast wall) fixed <> wall) "lost the point";
        let fallback value =
          Eval.close_transport_line st 1 (fun _ -> fixed) value
        in
        let nested =
          Term.VLam
            (binder, { Term.env = cells [ fixed; point ]; body = Term.Var 2 })
        in
        assert_eq ~expected:fixed
          (Eval.apply st (Eval.apply st (fast nested) fixed) point);
        assert_eq ~expected:fixed (fallback (Term.VRigid (2, [])));
        assert_eq ~expected:fixed
          (Eval.with_operand_capture st ~quotation:head ~return:None (fun () ->
               fallback value));
        st.call_inference <- Term.Lossy;
        assert_eq ~expected:fixed (fallback value)
      in
      List.iter check
        [ Term.Reference; Term.Projection; Term.Cached; Term.Native ]);
  it
    "should preserve dependent domains, annotations and constructor fields \
     while closing a line" (fun () ->
      let check eval_mode =
        let st = Term.create ~eval_mode () in
        let _, _, suc, _ = naturals st in
        let point = Term.VRigid (1, []) and fixed = Term.VRigid (0, []) in
        let binder =
          {
            (Term.explicit "x") with
            Term.tactic = Some (Term.Var 1);
            transport_levels = Term.Open_levels (Term.Var 0, Term.Var 1);
          }
        in
        let env = cells [ fixed; point ] in
        let domain = Term.VCon (suc, [ { Term.operand_raw = point } ]) in
        let value =
          Term.VPi (binder, domain, { Term.env; body = Term.Var 2 })
        in
        let ordinary = Eval.abstract_line st 1 value in
        let line =
          Eval.close_transport_line st 1
            (fun _ -> fail "unexpected readback")
            value
        in
        List.iter
          (fun at ->
            let read line = Eval.quote st 2 (Eval.apply st line at) in
            assert_eq ~expected:(read ordinary) (read line))
          [ fixed; point; Term.VLit (Term.Nat 7) ];
        let long =
          Term.VLam
            ( Term.explicit "x",
              {
                Term.env = cells (List.init 41 (fun _ -> point));
                body = Term.Var 1;
              } )
        in
        assert_eq ~expected:fixed
          (Eval.close_transport_line st 1 (fun _ -> fixed) long)
      in
      List.iter check
        [ Term.Reference; Term.Projection; Term.Cached; Term.Native ]);
  it "should share transported domains and codomains at their own binder levels"
    (fun () ->
      let check eval_mode =
        let st = Term.create ~eval_mode () in
        let names, _ = transport_fixture st in
        (* Keep the transport neutral so both abstracted lines are observable. *)
        let observe = add st "observe" set Term.Axiom in
        let rec graph n =
          if n = 0 then Term.VRigid (0, [])
          else
            let child = graph (n - 1) in
            Term.VDef
              ( observe,
                [
                  Term.EApp { Term.operand_raw = child };
                  Term.EApp { Term.operand_raw = child };
                  Term.EApp { Term.operand_raw = Term.VLit (Term.Nat n) };
                ] )
        in
        let value = graph 14 in
        let codomain =
          {
            Term.env = [ { Term.operand_raw = value } ];
            Term.body = Term.Var 1;
          }
        in
        let identity =
          Eval.eval st [] (Term.Lam (Term.explicit "f", Term.Var 0))
        in
        let face = Term.VDef (names.Term.endpoints.zero, []) in
        let read st =
          Eval.transport_function st observe names 0 Term.zero_level
            Term.Unknown_levels face identity (`Fibrant value) codomain face
        in
        let line shared level = function
          | Term.App (Term.App (_, l), r) as body ->
              assert_eq ~expected:shared (l == r);
              assert_eq ~expected:(Eval.quote st level value) body
          | _ -> fail "missing repeated argument"
        in
        let check_lines shared = function
          | Term.VDef
              ( _,
                [
                  _;
                  _;
                  Term.EApp { Term.operand_raw = Term.VLam (_, family) };
                  _;
                ] ) -> (
              match (family.Term.env, family.body) with
              | ( [
                    {
                      Term.operand_raw =
                        Term.VLam
                          ( _,
                            {
                              Term.env =
                                [
                                  { Term.operand_raw = Term.VLam (_, domain) };
                                  _;
                                  _;
                                  _;
                                ];
                              _;
                            } );
                    };
                  ],
                  Term.App (Term.Lam (_, body), _) ) ->
                  line shared 1 domain.Term.body;
                  line shared 2 body
              | _ -> fail "missing transport filler")
          | _ -> fail "lost the transport"
        in
        check_lines true (read st);
        check_lines false
          (Eval.with_operand_capture st ~quotation:Term.erased ~return:None
             (fun () -> read st));
        equal_int ~expected:0 (Term.depth st)
      in
      List.iter check
        [ Term.Reference; Term.Cached; Term.Projection; Term.Native ]);
  it
    "should replay a transported function when forcing or projecting its result"
    (fun () ->
      let check pair eval_mode =
        let st = Term.create ~eval_mode () in
        let names, transp = transport_fixture st in
        let record = add st "R" set (datatype ~record:true ()) in
        let field = add st "run" set Term.Axiom in
        complete st record [||] [| field |];
        let binder = Term.explicit "i" in
        let result = add st "Pair" set (datatype ~record:true ~eta:true ()) in
        let fst = add st "fst" set Term.Axiom
        and snd = add st "snd" set Term.Axiom in
        let mk =
          add st "mk" set
            (Term.Constructor
               {
                 Term.datatype = result;
                 Term.ordinal = 0;
                 Term.parameters = 0;
                 Term.fields = 2;
                 Term.index_fields = None;
               })
        in
        complete st result [| mk |] [| fst; snd |];
        let codomain = if pair then Term.Def result else set in
        let domain =
          Term.Pi
            ( binder,
              Term.Def names.Term.interval,
              Term.Pi (binder, Term.Def names.interval, codomain) )
        in
        let plan =
          Term.Function_field { level = Term.Def Term.level_zero; domain }
        in
        (match (Term.global st record).Term.definition with
        | Term.Datatype info -> info.Term.transport_parameters <- [| plan |]
        | _ -> fail "missing record");
        let constant term = Eval.eval st [] (Term.Lam (binder, term)) in
        let base = Term.VRigid (0, [])
        and i = Term.VRigid (1, [])
        and j = Term.VRigid (2, []) in
        let args =
          [
            constant (Term.Def Term.level_zero);
            constant (Term.Def record);
            Term.VDef (names.endpoints.zero, []);
            base;
          ]
        in
        let moved = Eval.apply_global st transp args in
        let fn = Eval.project st moved 0 field in
        let before = Term.remaining_steps st in
        let applied = Eval.apply st (Eval.apply st fn i) j in
        equal_int ~expected:0 (before - Term.remaining_steps st);
        let suffix =
          [
            Term.EApp { Term.operand_raw = j };
            Term.EApp { Term.operand_raw = i };
            Term.EProj (0, field);
          ]
        in
        let spine = suffix @ Term.spine_of args in
        assert_eq ~expected:(Term.VField_transport (transp, spine)) applied;
        assert_eq
          ~expected:(Eval.quote st 3 (Term.VDef (transp, spine)))
          (Eval.quote st 3 applied);
        equal_int ~expected:3 (Eval.rigid_bound st applied);
        let forced = Eval.force st applied in
        if not pair then assert_eq ~expected:(Term.VRigid (0, suffix)) forced
        else
          List.iteri
            (fun index projection ->
              let expected = Eval.project st forced index projection in
              let before = Term.remaining_steps st in
              let observed = Eval.project st applied index projection in
              equal_int ~expected:0 (before - Term.remaining_steps st);
              assert_eq
                ~expected:
                  (Term.VField_transport
                     (transp, Term.EProj (index, projection) :: spine))
                observed;
              assert_eq ~expected (Eval.force st observed);
              let second = Eval.project st observed 0 fst in
              assert_eq
                ~expected:(Eval.project st expected 0 fst)
                (Eval.force st second);
              assert_eq ~expected:(Eval.quote st 3 expected)
                (Eval.quote st 3 observed);
              let next = Eval.apply st observed j in
              assert_eq
                ~expected:(Eval.quote st 3 (Eval.apply st expected j))
                (Eval.quote st 3 next))
            [ fst; snd ];
        let wrap value =
          Term.VDef
            ( transp,
              Term.EApp { Term.operand_raw = value }
              :: List.tl (Term.spine_of args) )
        in
        let rec chain n arg = if n = 0 then arg else chain (n - 1) (wrap arg) in
        let ready arg =
          Eval.constructor_argument st transp
            (Term.EApp { Term.operand_raw = arg } :: spine)
        in
        let pair_value =
          Term.VCon (mk, [ { Term.operand_raw = i }; { Term.operand_raw = j } ])
        in
        assert_eq ~expected:true (ready pair_value);
        assert_eq ~expected:true (ready (chain 8 pair_value));
        assert_eq ~expected:false (ready (chain 9 pair_value));
        assert_eq ~expected:false
          (ready (wrap (Term.VFlex (Term.fresh_meta st, []))));
        let exhausted = Term.fork st ~fuel:0 in
        raises ~expected:"projection step limit"
          ~matches:(function
            | Term.Resource_exhausted Term.Steps -> true | _ -> false)
          (fun () ->
            ignore
              (Eval.constructor_argument exhausted transp
                 (Term.EApp { Term.operand_raw = wrap pair_value } :: spine)));
        equal_int ~expected:0 (Term.depth st)
      in
      List.iter
        (fun mode ->
          check false mode;
          check true mode)
        [ Term.Reference; Term.Cached; Term.Projection; Term.Native ]);
  it
    "should keep both projections if the field type or its level needs the \
     parent" (fun () ->
      let check eval_mode =
        let st = Term.create ~eval_mode () in
        let names, transp = transport_fixture st in
        let record name n =
          add st name set (datatype ~record:true ~eta:true ~parameters:n ())
        in
        let outer = record "Outer" 0 and inner = record "Inner" 1 in
        let b = Term.explicit "x" in
        let fst =
          add st "first"
            (Term.Pi (b, Term.Def outer, Term.App (Term.Def inner, Term.Var 0)))
            Term.Axiom
        in
        let snd = add st "second" set Term.Axiom in
        let field id projection plan =
          complete st id [||] [| projection |];
          match (Term.global st id).Term.definition with
          | Term.Datatype info -> info.Term.transport_parameters <- [| plan |]
          | _ -> fail "missing record"
        in
        field outer fst Term.Needs_filler;
        let const body = Eval.eval st [] (Term.Lam (b, body)) in
        let base = Term.VRigid (0, []) in
        let spine =
          [
            Term.EProj (0, fst);
            Term.EApp { Term.operand_raw = base };
            Term.EApp
              { Term.operand_raw = Term.VDef (names.Term.endpoints.zero, []) };
            Term.EApp { Term.operand_raw = const (Term.Def outer) };
            Term.EApp { Term.operand_raw = const (Term.Def Term.level_zero) };
          ]
        in
        let run level domain =
          field inner snd (Term.Independent_field { level; domain });
          Eval.project st (Term.VDef (transp, spine)) 0 snd
        in
        let expected = Term.VDef (transp, Term.EProj (0, snd) :: spine) in
        assert_eq ~expected (run (Term.Var 1) set);
        assert_eq ~expected (run (Term.Def Term.level_zero) (Term.Var 1));
        assert_eq
          ~expected:
            (Term.VRigid (0, [ Term.EProj (0, snd); Term.EProj (0, fst) ]))
          (run (Term.Def Term.level_zero) set);
        equal_int ~expected:0 (Term.depth st)
      in
      List.iter check
        [ Term.Reference; Term.Projection; Term.Cached; Term.Native ]);
  it
    "should leave path transport and composition under the eliminator until \
     conversion" (fun () ->
      let check eval_mode =
        let st = Term.create ~eval_mode () in
        let names, transp = transport_fixture st in
        let path = add st "PathP" set Term.Axiom in
        let path_elim = add st "apply" set (Term.Primitive Term.Path_apply) in
        let union =
          add st "por" set
            (Term.Primitive (Term.Partial_union names.Term.endpoints))
        in
        let hcomp =
          add st "hcomp" set
            (Term.Primitive (Term.Kan (Term.Homogeneous_composition, names)))
        in
        st.Term.faces <-
          {
            st.faces with
            Term.path;
            Term.path_elim;
            Term.union;
            Term.hcomp;
            Term.endpoints = names.endpoints;
          };
        let level = Term.VLevel (0, []) in
        let constant v =
          Term.VLam
            ( Term.explicit "i",
              {
                Term.env = [ { Term.operand_raw = v } ];
                Term.body = Term.Var 1;
              } )
        in
        let family = constant (Term.VRigid (0, [])) in
        let x = Term.VRigid (1, []) and y = Term.VRigid (2, []) in
        let line =
          constant
            (Term.VDef
               ( path,
                 [
                   Term.EApp { Term.operand_raw = y };
                   Term.EApp { Term.operand_raw = x };
                   Term.EApp { Term.operand_raw = family };
                   Term.EApp { Term.operand_raw = level };
                 ] ))
        in
        let moved =
          Eval.apply_global st transp
            [
              constant level;
              line;
              Term.VDef (names.endpoints.zero, []);
              Term.VRigid (3, []);
            ]
        in
        let at = Term.VRigid (4, []) in
        let field = add st "fst" set Term.Axiom in
        let carrier = Eval.apply st line at in
        let composed =
          Eval.apply_global st hcomp
            [
              level;
              carrier;
              Term.VRigid (5, []);
              Term.VRigid (6, []);
              Term.VRigid (7, []);
            ]
        in
        let observe path point =
          Eval.apply_global st path_elim [ level; family; x; y; path; point ]
        in
        List.iter
          (fun path ->
            let before = Term.remaining_steps st in
            let result = observe path at in
            equal_int ~expected:1 (before - Term.remaining_steps st);
            let spine = Term.spine_of [ level; family; x; y; path; at ] in
            assert_eq ~expected:(Term.VDef (path_elim, spine)) result;
            let before = Term.remaining_steps st in
            let projected = Eval.project st result 0 field in
            equal_int ~expected:0 (before - Term.remaining_steps st);
            assert_eq
              ~expected:(Term.VDef (path_elim, Term.EProj (0, field) :: spine))
              projected;
            assert_eq ~expected:x
              (observe path (Term.VDef (names.endpoints.zero, [])));
            assert_eq ~expected:y
              (observe path (Term.VDef (names.endpoints.one, []))))
          [ moved; composed ];
        (* Demanding the interior still composes the walls and the base. *)
        (match Eval.apply st composed at with
        | Term.VDef
            ( op,
              [
                Term.EApp base;
                Term.EApp { Term.operand_raw = Term.VLam _ };
                _;
                Term.EApp fibre;
                _;
              ] ) ->
            let base = Eval.force_operand st base in
            let fibre = Eval.force_operand st fibre in
            equal_int ~expected:hcomp op;
            assert_eq ~expected:(Term.VRigid (0, [])) fibre;
            assert_eq ~expected:(observe (Term.VRigid (7, [])) at) base
        | _ -> fail "composition did not compute at the requested point");
        equal_int ~expected:0 (Term.depth st)
      in
      List.iter check
        [ Term.Reference; Term.Cached; Term.Native; Term.Projection ]);
  let path_fixture st =
    let names, _ = transport_fixture st in
    let id = add st "apply" set (Term.Primitive Term.Path_apply) in
    st.Term.faces <-
      { st.faces with Term.path = id; Term.endpoints = names.Term.endpoints };
    let call l a x y p r =
      List.fold_left
        (fun f t -> Term.App (f, t))
        (Term.Def id) [ l; a; x; y; p; r ]
    in
    (id, call, Term.Def names.endpoints.zero, Term.Def names.endpoints.one)
  in
  it "should open only a captured path lambda at the fresh coordinate"
    (fun () ->
      let st = Term.create () in
      let path_elim, call, zero, one = path_fixture st in
      st.faces <- { st.faces with path_elim };
      let b = Term.explicit "i" in
      let path = Eval.eval st [] (Term.Lam (b, Term.Var 0)) in
      let wrap values slot at =
        Term.VLam
          ( b,
            {
              Term.env = cells values;
              body = call set set zero one (Term.Var slot) at;
            } )
      in
      let point = Term.Var 0 in
      let family = wrap [ Term.VRigid (8, []); path ] 2 point in
      let inner = Eval.interior_family st family in
      require (inner == path) "lost the captured path";
      let fresh = Term.VRigid (9, []) in
      assert_eq
        ~expected:(Eval.apply st family fresh)
        (Eval.apply st inner fresh);
      let keep f =
        require (Eval.interior_family st f == f) "discarded a path wrapper"
      in
      keep (wrap [ path ] 1 zero);
      keep (wrap [ path ] 0 point);
      keep (wrap [ Term.VFlex (Term.fresh_meta st, []) ] 1 point);
      keep (wrap [ fresh ] 1 point);
      let captures = List.init 32 (fun _ -> path) in
      require
        (Eval.interior_family st (wrap captures 32 point) == path)
        "missed the last bounded slot";
      keep (wrap (path :: captures) 33 point);
      Eval.with_operand_capture st ~quotation:Term.erased ~return:None
        (fun () -> keep family);
      (Term.global st path_elim).sealed <- true;
      keep family;
      (Term.global st path_elim).sealed <- false;
      st.faces <- { st.faces with path_elim = -1 };
      keep family);
  it "should bound only a projected constant path at an interior point"
    (fun () ->
      let check eval_mode =
        let st = Term.create ~eval_mode () in
        let path_elim, call, zero, one = path_fixture st in
        st.faces <- { st.faces with path_elim };
        let _, ctor, _ = glue_fixture st in
        let path = add st "constant" set (function_ ()) in
        let bind = Term.explicit "i" in
        let first = Term.VRigid (2, []) and second = Term.VRigid (8, []) in
        let pair =
          Term.VCon
            ( ctor,
              [ { Term.operand_raw = second }; { Term.operand_raw = first } ] )
        in
        let captured =
          Term.VDef (path, [ Term.EApp { Term.operand_raw = pair } ])
        in
        let test field expected size =
          let projection = add st "component" set (function_ ()) in
          let tree =
            Term.Bind
              (Term.Bind (Term.Body (Term.Proj (Term.Var 0, field, projection))))
          in
          install st projection tree;
          (Term.global st projection).call_plan <- Term.compile_call tree;
          let constant = Term.Bind (Term.Bind (Term.Body (Term.Var 1))) in
          install st path constant;
          let wrap value point =
            let receiver = call set set zero one (Term.Var 1) point in
            let body =
              Term.App (Term.App (Term.Def projection, Term.Var 2), receiver)
            in
            Term.VLam
              ( bind,
                {
                  Term.env =
                    [
                      { Term.operand_raw = value };
                      { Term.operand_raw = Term.VRigid (19, []) };
                    ];
                  body;
                } )
          in
          let family = wrap captured (Term.Var 0) in
          let line = Eval.projected_family st family in
          equal_int ~expected:20 (Eval.transport_bound st family);
          equal_int ~expected:size (Eval.transport_bound st line);
          assert_eq ~expected (Eval.apply st family (Term.VRigid (20, [])));
          assert_eq ~expected (Eval.apply st line (Term.VRigid (size, [])));
          let keep f =
            require
              (Eval.projected_family st f == f)
              "projected an unchecked path"
          in
          keep (wrap captured zero);
          keep
            (wrap
               (Term.VDef (path, [ Term.EApp { Term.operand_raw = first } ]))
               (Term.Var 0));
          keep
            (wrap
               (Term.VDef
                  ( path,
                    [
                      Term.EApp { Term.operand_raw = pair };
                      Term.EProj (0, projection);
                    ] ))
               (Term.Var 0));
          Eval.with_operand_capture st ~quotation:Term.erased ~return:None
            (fun () -> keep family);
          st.call_inference <- Term.Lossy;
          keep family;
          st.call_inference <- Term.Unique;
          List.iter
            (fun id ->
              let entry = Term.global st id in
              entry.sealed <- true;
              keep family;
              entry.sealed <- false)
            [ projection; path; path_elim ];
          let rec extend n tree spine =
            if n = 0 then (tree, Term.EApp { Term.operand_raw = pair } :: spine)
            else
              extend (n - 1) (Term.Bind tree)
                (Term.EApp { Term.operand_raw = first } :: spine)
          in
          let wide n =
            let tree, spine = extend n constant [] in
            install st path tree;
            wrap (Term.VDef (path, spine)) (Term.Var 0)
          in
          let last = wide 30 in
          require
            (Eval.projected_family st last != last)
            "missed a 32-binder path";
          keep (wide 31);
          install st path (Term.Bind (Term.Bind (Term.Body (Term.Var 0))));
          keep family;
          install st path constant;
          install st projection (Term.Bind (Term.Bind (Term.Body (Term.Var 0))));
          keep family
        in
        test 0 first 3;
        test 1 second 9;
        equal_int ~expected:0 (Term.depth st)
      in
      List.iter check
        [ Term.Reference; Term.Cached; Term.Projection; Term.Native ]);
  it "should skip a path point only when the family ignores it" (fun () ->
      let check eval_mode =
        let st = Term.create ~eval_mode () in
        let path_elim, call, zero, _ = path_fixture st in
        st.Term.faces <- { st.faces with Term.path_elim };
        let b = Term.explicit "x" in
        let left = Term.Lit (Term.Nat 41) and right = Term.Lit (Term.Nat 17) in
        let point = call set set left right (Term.Lam (b, left)) zero in
        let run fn =
          Eval.eval st (cells [ fn ]) (Term.App (Term.Var 0, point))
        in
        let constant =
          Term.VLam
            ( b,
              {
                Term.env = [ { Term.operand_raw = Term.VLit (Term.Nat 13) } ];
                Term.body = Term.Var 1;
              } )
        in
        let meta = Term.fresh_meta st in
        let pending = Term.VFlex (meta, []) in
        let selected = Term.VLit (Term.Nat 41) in
        assert_eq
          ~expected:
            (Term.VFlex (meta, [ Term.EApp { Term.operand_raw = selected } ]))
          (run pending);
        st.metas.(meta).Term.solution <- Some constant;
        let before = Term.remaining_steps st in
        assert_eq ~expected:(Term.VLit (Term.Nat 13)) (run pending);
        equal_int ~expected:0 (before - Term.remaining_steps st);
        let dependent =
          Eval.eval st [] (Term.Lam (b, Term.Lam (b, Term.Var 1)))
        in
        assert_eq ~expected:selected (Eval.apply st (run dependent) constant);
        let before = Term.remaining_steps st in
        Eval.with_operand_capture st ~quotation:Term.erased ~return:None
          (fun () ->
            assert_eq ~expected:(Term.VLit (Term.Nat 13)) (run constant));
        require (Term.remaining_steps st < before) "lost operand evaluation";
        st.call_inference <- Term.Lossy;
        let id = add st "family" set (function_ ()) in
        assert_eq
          ~expected:
            (Term.VCall
               ( id,
                 [ Term.EApp { Term.operand_raw = selected } ],
                 Term.VLit (Term.Nat 13) ))
          (run (Term.VCall (id, [], constant)));
        equal_int ~expected:0 (Term.depth st)
      in
      List.iter check
        [ Term.Reference; Term.Projection; Term.Cached; Term.Native ]);
  it "should select the endpoint before building the path or its family"
    (fun () ->
      let check eval_mode =
        let st = Term.create ~eval_mode () in
        let _, call, zero, one = path_fixture st in
        let delay = add st "delay" set (function_ ()) in
        install st delay (Term.Bind (Term.Body (Term.Var 0)));
        let costly = Term.App (Term.Def delay, Term.Lit (Term.Nat 41)) in
        let run point left right =
          let before = Term.remaining_steps st in
          let value =
            Eval.eval st [] (call costly costly left right costly point)
          in
          assert_eq ~expected:(Term.VLit (Term.Nat 13)) value;
          equal_int ~expected:0 (Term.depth st);
          before - Term.remaining_steps st
        in
        let selected = Term.Lit (Term.Nat 13) in
        equal_int ~expected:1 (run zero selected costly);
        equal_int ~expected:1 (run one costly selected);
        equal_int ~expected:5
          (Eval.with_operand_capture st ~quotation:Term.erased ~return:None
             (fun () -> run zero selected costly));
        let rule =
          Term.add_rewrite_rule st
            {
              Term.proof = Term.erased;
              Term.head = delay;
              Term.uninvertible = true;
              Term.patterns = [ Term.Rewrite_variable 0 ];
              Term.arity = 1;
              Term.variables = 1;
              Term.rhs = Term.Lit (Term.Nat 5);
            }
        in
        Term.activate_rewrite_rules st [ rule ];
        equal_int ~expected:5 (run one costly selected)
      in
      List.iter check
        [ Term.Reference; Term.Projection; Term.Cached; Term.Native ]);
  it
    "should use a path body at a neutral point and keep blocked inputs for \
     retry" (fun () ->
      let check eval_mode =
        let st = Term.create ~eval_mode () in
        let id, call, zero, one = path_fixture st in
        let b = Term.explicit "i" in
        let delay = add st "delay" set (function_ ()) in
        install st delay (Term.Bind (Term.Body (Term.Var 0)));
        let costly = Term.App (Term.Def delay, Term.Lit (Term.Nat 19)) in
        let at p = call costly costly costly costly p (Term.Var 0) in
        let env = [ { Term.operand_raw = Term.VRigid (0, []) } ] in
        let test path =
          let before = Term.remaining_steps st in
          assert_eq
            ~expected:(Eval.force_operand st (List.hd env))
            (Eval.eval st env (at path));
          before - Term.remaining_steps st
        in
        equal_int ~expected:1 (test (Term.Lam (b, Term.Var 0)));
        equal_int ~expected:2 (test (Term.Def delay));
        let hole = Term.fresh_meta st in
        let path = Term.VRigid (0, []) in
        let term =
          call (Term.Def Term.level_zero) set zero one (Term.Var 1)
            (Term.Meta hole)
        in
        let blocked = Eval.eval st (cells [ Term.VRigid (1, []); path ]) term in
        (match blocked with
        | Term.VBlocked
            ( head,
              [
                Term.EApp { Term.operand_raw = Term.VFlex (meta, []) };
                Term.EApp original;
                _;
                _;
                _;
                _;
              ],
              blocker )
          when let original = Eval.force_operand st original in
               head = id && meta = hole && blocker = hole && original == path ->
            ()
        | _ -> fail "lost path spine or blocker");
        assert_eq ~expected:term (Eval.quote st 2 blocked);
        st.Term.metas.(hole).Term.solution <- Some (Eval.eval st [] one);
        assert_eq ~expected:(Eval.eval st [] one) (Eval.force st blocked);
        st.metas.(hole).Term.solution <- None;
        assert_eq ~expected:term (Eval.quote st 2 blocked);
        equal_int ~expected:0 (Term.depth st)
      in
      List.iter check
        [ Term.Reference; Term.Projection; Term.Cached; Term.Native ]);
  it "should expose the constructor of a solved path to a split" (fun () ->
      let check eval_mode =
        let st = Term.create ~eval_mode () in
        let _, call, zero, one = path_fixture st in
        let hole = Term.fresh_meta st in
        let point = Term.VRigid (0, []) in
        let term =
          call (Term.Def Term.level_zero) set zero one (Term.Meta hole)
            (Term.Var 0)
        in
        let blocked = Eval.eval st (cells [ point ]) term in
        let data = add st "D" set (datatype ()) in
        let line =
          add st "line" set
            (Term.Constructor
               {
                 Term.datatype = data;
                 Term.ordinal = 0;
                 Term.parameters = 0;
                 Term.fields = 1;
                 Term.index_fields = None;
               })
        in
        complete st data [| line |] [||];
        let payload = Term.VLit (Term.Nat 7) in
        st.Term.metas.(hole).Term.solution <-
          Some (Term.VCon (line, [ { Term.operand_raw = payload } ]));
        let actual = Eval.path_constructor st (Eval.force st blocked) in
        let endpoints =
          Eval.Line_faces (point, Eval.eval st [] zero, Eval.eval st [] one)
        in
        let expected =
          Some
            ( line,
              [ { Term.operand_raw = point }; { Term.operand_raw = payload } ],
              endpoints )
        in
        assert_eq ~expected actual;
        (* A retained application can expose the constructor immediately,
           before the interval eliminator has ever blocked. *)
        let result = Term.VCon (line, [ { Term.operand_raw = payload } ]) in
        let wrapped =
          Term.VCall (line, [ Term.EApp { Term.operand_raw = payload } ], result)
        in
        let apply =
          call (Term.Def Term.level_zero) set zero one (Term.Var 1) (Term.Var 0)
        in
        let interior = Eval.eval st (cells [ point; wrapped ]) apply in
        assert_eq ~expected (Eval.path_constructor st interior);
        st.metas.(hole).Term.solution <- None;
        assert_eq ~expected:term (Eval.quote st 1 blocked)
      in
      List.iter check
        [ Term.Reference; Term.Projection; Term.Cached; Term.Native ]);
  it "should keep the record family suspended until a field is projected"
    (fun () ->
      let check eval_mode =
        let st = Term.create ~eval_mode () in
        let names, transp = transport_fixture st in
        let binder = Term.explicit "i" in
        let record =
          add st "R"
            (Term.Pi (binder, set, set))
            (datatype ~record:true ~eta:true ~parameters:1 ())
        in
        let field = add st "get" set Term.Axiom in
        complete st record [||] [| field |];
        (Term.datatype_info st record).transport_parameters <-
          [| Term.Type_parameter 0 |];
        let a = add st "A" set (datatype ()) in
        complete st a [||] [||];
        let family_id = add st "F" set (function_ ()) in
        let body = Term.App (Term.Def record, Term.Var 1) in
        install st family_id (Term.Bind (Term.Bind (Term.Body body)));
        let ty = Term.VDef (a, []) in
        let named =
          Term.VDef (family_id, [ Term.EApp { Term.operand_raw = ty } ])
        in
        let lambda =
          Term.VLam (binder, { Term.env = [ { Term.operand_raw = ty } ]; body })
        in
        let path_elim = add st "apply" set (Term.Primitive Term.Path_apply) in
        st.faces <- { st.faces with path = path_elim; path_elim };
        let endpoint = Term.App (Term.Def record, Term.Def a) in
        let wrapped =
          let body =
            List.fold_left
              (fun fn x -> Term.App (fn, x))
              (Term.Def path_elim)
              [ set; set; endpoint; endpoint; Term.Var 1; Term.Var 0 ]
          in
          Term.VLam
            (binder, { Term.env = [ { Term.operand_raw = lambda } ]; body })
        in
        let level =
          Eval.eval st [] (Term.Lam (binder, Term.Def Term.level_zero))
        in
        let base = Term.VRigid (2, []) in
        let zero = Term.VDef (names.Term.endpoints.zero, []) in
        let one = Term.VDef (names.endpoints.one, []) in
        let args family face = [ level; family; face; base ] in
        let move st family face =
          Eval.apply_global st transp (args family face)
        in
        List.iter
          (fun family ->
            let before = st.fuel in
            let value = move st family zero in
            equal_int ~expected:1 (before - st.fuel);
            assert_eq
              ~expected:(Term.VDef (transp, Term.spine_of (args family zero)))
              value;
            assert_eq
              ~expected:(Term.VRigid (2, [ Term.EProj (0, field) ]))
              (Eval.project st value 0 field);
            assert_eq ~expected:base (move st family one);
            let meta = Term.fresh_meta st in
            let face = Term.VFlex (meta, []) in
            assert_eq
              ~expected:
                (Term.VBlocked (transp, Term.spine_of (args family face), meta))
              (move st family face);
            let captured =
              Eval.with_operand_capture st ~quotation:Term.erased ~return:None
                (fun () ->
                  let before = st.fuel in
                  let value = move st family zero in
                  require (before - st.fuel > 1) "skipped operand capture";
                  value)
            in
            assert_eq ~expected:value captured;
            equal_int ~expected:0 (Term.depth st))
          [ lambda; named; wrapped ];
        let limited = Term.fork st ~fuel:0 in
        raises ~expected:"transport budget"
          ~matches:(function
            | Term.Resource_exhausted Term.Steps -> true | _ -> false)
          (fun () -> ignore (move limited named zero));
        let rule =
          Term.add_rewrite_rule st
            {
              Term.proof = Term.erased;
              Term.head = record;
              Term.uninvertible = true;
              Term.patterns = [ Term.Rewrite_variable 0 ];
              Term.arity = 1;
              Term.variables = 1;
              Term.rhs = Term.Def a;
            }
        in
        Term.activate_rewrite_rules st [ rule ];
        assert_eq ~expected:base (move st lambda zero);
        assert_eq ~expected:base (move st named zero);
        assert_eq ~expected:base (move st wrapped zero)
      in
      List.iter check
        [ Term.Reference; Term.Projection; Term.Cached; Term.Native ]);

  it "should require an exact record application after the final binder"
    (fun () ->
      let st = Term.create () in
      let record = add st "R" set (datatype ~record:true ~parameters:1 ()) in
      let id = add st "F" set (function_ ()) in
      let app = Term.EApp { Term.operand_raw = Term.VRigid (0, []) } in
      let accepts spine =
        Eval.applied_record_family st (Term.VDef (id, spine))
      in
      let body = Term.App (Term.Def record, Term.Var 0) in
      let rec bind n =
        if n = 0 then Term.Body body else Term.Bind (bind (n - 1))
      in
      install st id (bind 2);
      assert_eq ~expected:false (accepts [ app ]);
      complete st record [||] [||];
      assert_eq ~expected:true (accepts [ app ]);
      assert_eq ~expected:false (accepts []);
      assert_eq ~expected:false (accepts [ app; app ]);
      assert_eq ~expected:false (accepts [ Term.EProj (0, record) ]);
      (Term.global st record).sealed <- true;
      assert_eq ~expected:false (accepts [ app ]);
      (Term.global st record).sealed <- false;
      install st id (Term.Bind (Term.Bound (set, bind 1)));
      assert_eq ~expected:false (accepts [ app ]);
      install st id (Term.Bind (Term.Body (Term.Def record)));
      assert_eq ~expected:false (accepts []);
      install st id (Term.Bind (Term.Body (Term.App (body, Term.Var 0))));
      assert_eq ~expected:false (accepts []);
      let check n =
        install st id (bind n);
        accepts (List.init (n - 1) (fun _ -> app))
      in
      assert_eq ~expected:true (check 32);
      assert_eq ~expected:false (check 33));
  it "should open a transport above the live levels of nested closures"
    (fun () ->
      let st = Term.create ~eval_mode:Term.Native () in
      let binder = Term.explicit "i" in
      let env =
        [
          { Term.operand_raw = Term.VRigid (2, []) };
          { Term.operand_raw = Term.VRigid (17, []) };
          { Term.operand_raw = Term.VRigid (5, []) };
        ]
      in
      let family body = Term.VLam (binder, { Term.env; Term.body }) in
      let body =
        Term.Pi
          ( binder,
            Term.Sort (Term.Universe (Term.Var 1)),
            Term.Lam (binder, Term.App (Term.Var 5, Term.Var 0)) )
      in
      let line = family body in
      equal_int ~expected:18 (Eval.rigid_bound st line);
      List.iter
        (fun eval_mode ->
          let st = Term.create ~eval_mode () in
          equal_int ~expected:6 (Eval.transport_bound st line);
          equal_int ~expected:18
            (Eval.with_operand_capture st ~quotation:Term.erased ~return:None
               (fun () -> Eval.transport_bound st line)))
        [ Term.Reference; Term.Projection; Term.Cached; Term.Native ];
      equal_int ~expected:0 (Eval.transport_bound st (family (Term.Var 0)));
      let use =
        Term.App (Term.Meta (Term.fresh_meta st), Term.Proj (Term.Var 2, 0, 0))
      in
      equal_int ~expected:18 (Eval.transport_bound st (family use));
      let levels =
        {
          binder with
          Term.transport_levels = Term.Open_levels (Term.Var 1, Term.Var 2);
        }
      in
      equal_int ~expected:18
        (Eval.transport_bound st (family (Term.Pi (levels, set, set))));
      equal_int ~expected:18
        (Eval.transport_bound st
           (Term.VPi
              (levels, Eval.eval st [] set, { Term.env; Term.body = Term.Var 0 })));
      let tactic = { binder with Term.tactic = Some (Term.Var 2) } in
      equal_int ~expected:18
        (Eval.transport_bound st (family (Term.Pi (tactic, set, set))));
      equal_int ~expected:18
        (Eval.transport_bound st
           (Term.VPi
              (tactic, Eval.eval st [] set, { Term.env; Term.body = Term.Var 0 })));
      let rec nest n term =
        if n = 0 then term else nest (n - 1) (Term.Lam (binder, term))
      in
      equal_int ~expected:0
        (Eval.transport_bound st (family (nest 63 (Term.Var 0))));
      equal_int ~expected:18
        (Eval.transport_bound st (family (nest 64 (Term.Var 0))));
      let long =
        List.init Sys.int_size (fun level -> Term.VRigid (level, []))
      in
      let distant =
        Term.VLam
          (binder, { Term.env = cells long; Term.body = Term.Var Sys.int_size })
      in
      equal_int ~expected:Sys.int_size (Eval.transport_bound st distant);
      equal_int ~expected:0 (Term.depth st));
  it "should keep a dependent function base neutral under universe transport"
    (fun () ->
      let st = Term.create () in
      let names, transp = transport_fixture st in
      st.Term.transp_proof <- true;
      let hcomp =
        add st "hcomp" set
          (Term.Primitive (Term.Kan (Term.Homogeneous_composition, names)))
      in
      let a = add st "A" set Term.Axiom in
      let b =
        add st "B" (Term.Pi (Term.explicit "_", Term.Def a, set)) Term.Axiom
      in
      let point = Term.Var 0 in
      let face =
        Term.App
          ( Term.App (Term.Def names.Term.endpoints.max, point),
            Term.App (Term.Def names.negation, point) )
      in
      let constant body = Term.Lam (Term.explicit "i", body) in
      let applied id =
        List.fold_left (fun f x -> Term.App (f, x)) (Term.Def id)
      in
      let move codomain =
        let fn = Term.Pi (Term.explicit "x", Term.Def a, codomain) in
        let value = add st "f" fn Term.Axiom in
        let family =
          applied hcomp
            [
              Term.App (Term.Def Term.level_suc, Term.Def Term.level_zero);
              set;
              face;
              constant (constant fn);
              fn;
            ]
        in
        Eval.eval st []
          (applied transp
             [
               constant (Term.Def Term.level_zero);
               constant family;
               Term.Def names.endpoints.zero;
               Term.Def value;
             ])
      in
      require
        (match move (Term.App (Term.Def b, Term.Var 0)) with
        | Term.VDef (id, _) -> id = transp
        | _ -> false)
        "the dependent transport must retain its shared family";
      require
        (match move (Term.Def a) with Term.VLam _ -> true | _ -> false)
        "a nondependent function should still transport");
  it "should resume constructor transport when the field type or base is solved"
    (fun () ->
      let st = Term.create () in
      let names, transp = transport_fixture st in
      let zero = names.Term.endpoints.zero in
      let data = add st "D" set (datatype ()) in
      let element = add st "d" (Term.Def data) Term.Axiom in
      let box =
        add st "Box"
          (Term.Pi (Term.explicit "A", set, set))
          (datatype ~parameters:1 ())
      in
      let wrap =
        add st "wrap"
          (Term.Pi
             ( Term.explicit "A",
               set,
               Term.Pi
                 ( Term.explicit "x",
                   Term.Var 0,
                   Term.App (Term.Def box, Term.Var 1) ) ))
          (Term.Constructor
             {
               Term.datatype = box;
               Term.ordinal = 0;
               Term.parameters = 1;
               Term.fields = 1;
               Term.index_fields = None;
             })
      in
      complete st box [| wrap |] [||];
      let move type_ base =
        let constant body = Term.Lam (Term.explicit "i", body) in
        Eval.eval st []
          (List.fold_left
             (fun fn x -> Term.App (fn, x))
             (Term.Def transp)
             [
               constant (Term.Def Term.level_zero);
               constant (Term.App (Term.Def box, type_));
               Term.Def zero;
               base;
             ])
      in
      let value = Term.App (Term.Con wrap, Term.Def element) in
      let resume meta result solution =
        require
          (match result with
          | Term.VBlocked (id, _, blocker) -> id = transp && blocker = meta
          | _ -> false)
          "transport must track its blocker";
        st.Term.metas.(meta).Term.solution <- Some (Eval.eval st [] solution);
        assert_eq ~expected:value (Eval.quote st 0 result)
      in
      let field = Term.fresh_meta st in
      resume field (move (Term.Meta field) value) (Term.Def data);
      let base = Term.fresh_meta st in
      resume base (move (Term.Def data) (Term.Meta base)) value);
  (* The Kan operations read the types of the heads in a function's domain.
     Each case here keeps a transport stuck, or opens a line whose
     environment holds every kind of value, and checks the result. *)
  it "should keep transp stuck where the sort of a domain is unknown" (fun () ->
      let st = Term.create () in
      let names, transp = transport_fixture st in
      let { Term.interval; Term.endpoints = { Term.zero; Term.one; _ }; _ } =
        names
      in
      let data = add st "D" set (datatype ()) in
      let element = add st "d" (Term.Def data) Term.Axiom in
      let family =
        add st "F" (Term.Pi (Term.explicit "_", set, set)) Term.Axiom
      in
      let path = add st "PathP.apply" set (Term.Primitive Term.Path_apply) in
      let helper =
        add st "f" set
          (Term.Function
             { Term.tree = None; Term.constant = None; Term.builtin = None })
      in
      let constant body = Term.Lam (Term.explicit "i", body) in
      let arrow domain codomain =
        Term.Pi (Term.explicit "_", domain, codomain)
      in
      let level = constant (Term.Def Term.level_zero) in
      let transport ?(env = []) line argument =
        Eval.eval st env
          (Term.App
             ( Term.App
                 ( Term.App
                     ( Term.App
                         (Term.App (Term.Def transp, level), constant line),
                       Term.Def zero ),
                   Term.Def helper ),
               argument ))
      in
      let stuck ?env line =
        match transport ?env line (Term.Def element) with
        | Term.VDef (id, _) | Term.VBlocked (id, _, _) -> id = transp
        | _ -> false
      in
      (* A line that is no lambda. *)
      require
        (match
           Eval.eval st
             (cells [ Term.VRigid (0, []) ])
             (Term.App
                ( Term.App
                    ( Term.App (Term.App (Term.Def transp, level), Term.Var 0),
                      Term.Def zero ),
                  Term.Var 0 ))
         with
        | Term.VDef (id, _) -> id = transp
        | _ -> false)
        "a line that is no lambda is stuck";
      (* Domains whose sort agx cannot read. *)
      require
        (stuck (arrow (Term.Def element) (Term.Def data)))
        "a type of type D";
      require
        (stuck
           (arrow (Term.App (Term.Def data, Term.Def data)) (Term.Def data)))
        "a type applied beyond its telescope";
      require
        (stuck
           (arrow (Term.App (Term.Def helper, Term.Def data)) (Term.Def data)))
        "a stuck function";
      require
        (stuck
           (arrow
              (Term.App
                 ( Term.App
                     ( Term.App
                         ( Term.App
                             ( Term.App
                                 ( Term.App (Term.Def path, level),
                                   constant (Term.Def data) ),
                               Term.Def element ),
                           Term.Def element ),
                       Term.Def element ),
                   Term.Def zero ))
              (Term.Def data)))
        "a path in D";
      require
        (stuck (arrow (Term.App (Term.Def path, level)) (Term.Def data)))
        "a partial path application";
      (* Keep the point neutral so that path application cannot reduce to
         an endpoint before the domain's sort is checked. *)
      let along_path level family endpoint =
        let domain =
          List.fold_left
            (fun fn argument -> Term.App (fn, argument))
            (Term.Def path)
            [
              level; constant family; endpoint; endpoint; Term.Var 2; Term.Var 1;
            ]
        in
        stuck
          ~env:(cells [ Term.VRigid (1, []); Term.VRigid (0, []) ])
          (arrow domain (Term.Def data))
      in
      let zero_level = Term.Def Term.level_zero in
      require
        (along_path zero_level (Term.Def data) (Term.Def element))
        "a path of elements";
      require
        (not
           (along_path
              (Term.App (Term.Def Term.level_suc, zero_level))
              set (Term.Def data)))
        "a path of types";
      require
        (not (stuck (arrow (arrow (Term.Def interval) set) (Term.Def data))))
        "an interval-indexed family";
      require
        (stuck (arrow (arrow (Term.Def data) (Term.Var 1)) (Term.Def data)))
        "a function into a variable";
      require
        (not
           (stuck
              (arrow
                 (arrow (arrow (Term.Def data) (Term.Def data)) (Term.Def data))
                 (Term.Def data))))
        "a function of functions is in a universe";
      require
        (not
           (stuck
              (arrow
                 (Term.App (Term.Def family, Term.Def data))
                 (Term.Def data))))
        "an applied postulate is in a universe";
      st.Term.level_universe <- true;
      require
        (stuck (arrow (Term.Def Term.level_type) (Term.Def data)))
        "Level is outside Set under --level-universe";
      st.level_universe <- false;
      require
        (not (stuck (arrow (Term.Def Term.level_type) (Term.Def data))))
        "Level is in Set otherwise";
      (* The fresh variable is above every rigid variable of the line's
         environment, whatever values hold them. *)
      let env =
        [
          {
            Term.operand_raw =
              Term.VCon (element, [ { Term.operand_raw = Term.VRigid (3, []) } ]);
          };
          {
            Term.operand_raw = Term.VSort (Term.VUniverse (Term.VRigid (5, [])));
          };
          { Term.operand_raw = Term.VLevel (1, [ (Term.VRigid (7, []), 0) ]) };
          { Term.operand_raw = Term.VRigid (2, [ Term.EProj (0, element) ]) };
        ]
      in
      require
        (not (stuck ~env (arrow (Term.Def data) (Term.Def data))))
        "a line with a rich environment still reduces";
      assert_eq ~expected:8
        (Eval.rigid_bound st
           (Term.VLam (Term.explicit "i", { Term.env; Term.body = Term.Var 0 })));
      let rec shared n value =
        if n = 0 then value
        else
          shared (n - 1)
            (Term.VCon
               ( element,
                 [ { Term.operand_raw = value }; { Term.operand_raw = value } ]
               ))
      in
      let bounded = Term.create ~max_steps:4096 () in
      assert_eq ~expected:24
        (Eval.rigid_bound bounded
           (Term.VCon
              ( element,
                [
                  { Term.operand_raw = shared 20 (Term.VRigid (7, [])) };
                  { Term.operand_raw = Term.VRigid (23, []) };
                ] )));
      (* [hcomp] at a function type whose domain sort is unknown. *)
      let hcomp =
        add st "hcomp" set
          (Term.Primitive (Term.Kan (Term.Homogeneous_composition, names)))
      in
      require
        (match
           Eval.eval st []
             (Term.App
                ( Term.App
                    ( Term.App
                        ( Term.App
                            ( Term.App
                                ( Term.App
                                    (Term.Def hcomp, Term.Def Term.level_zero),
                                  arrow (Term.Def element) (Term.Def data) ),
                              Term.Def zero ),
                          Term.Def element ),
                      Term.Def element ),
                  Term.Def element ))
         with
        | Term.VDef (id, _) -> id = hcomp
        | _ -> false)
        "hcomp at a function of unknown domain is stuck";
      (* [comp] is the side at i1 on a total face, and otherwise the [hcomp]
         of forward transports. *)
      let comp =
        add st "comp" set
          (Term.Primitive
             (Term.Kan
                ( Term.Composition { transport = transp; composition = hcomp },
                  names )))
      in
      let compose face extra =
        Eval.eval st
          (cells [ Term.VRigid (0, []) ])
          (List.fold_left
             (fun fn argument -> Term.App (fn, argument))
             (Term.Def comp)
             ([
                level;
                constant (Term.Def data);
                face;
                Term.Lam
                  ( Term.explicit "i",
                    Term.Lam (Term.explicit "o", Term.Def element) );
                Term.Var 0;
              ]
             @ extra))
      in
      assert_eq ~expected:(Term.VDef (element, [])) (compose (Term.Def one) []);
      (match compose (Term.Def zero) [] with
      | Term.VDef (id, [ Term.EApp base; _; Term.EApp face; _; _ ]) ->
          let base = Eval.force_operand st base in
          let face = Eval.force_operand st face in
          assert_eq ~expected:hcomp id;
          assert_eq ~expected:(Term.VDef (zero, [])) face;
          (* The base [transp (λ _ → D) i0 x] is [x]. *)
          assert_eq ~expected:(Term.VRigid (0, [])) base
      | _ -> failwith "comp should unfold to hcomp");
      (* Extra arguments apply the result, and a partial application stays
         as it is. *)
      require
        (match compose (Term.Def one) [ Term.Def element ] with
        | Term.VDef (id, [ Term.EApp _ ]) -> id = element
        | _ -> false)
        "the side is applied to the extra argument";
      (* A stuck union applied to a proof keeps the canonical proof. *)
      let union =
        add st "por" set
          (Term.Primitive (Term.Partial_union names.Term.endpoints))
      in
      let unite extra =
        Eval.eval st
          (cells [ Term.VRigid (0, []) ])
          (List.fold_left
             (fun fn argument -> Term.App (fn, argument))
             (Term.Def union)
             ([
                Term.Def Term.level_zero;
                Term.Var 0;
                Term.Var 0;
                Term.Def data;
                Term.Def element;
                Term.Def element;
              ]
             @ extra))
      in
      require
        (match unite [ Term.Var 0 ] with
        | Term.VDef (id, Term.EApp proof :: _) ->
            let proof = Eval.force_operand st proof in
            id = union && proof = Term.VDef (Term.erased, [])
        | _ -> false)
        "the proof becomes the canonical one";
      require
        (match unite [] with Term.VDef (id, _) -> id = union | _ -> false)
        "a union without a proof stays as it is";
      require
        (match
           Eval.eval st []
             (Term.App
                (Term.App (Term.Def comp, level), constant (Term.Def data)))
         with
        | Term.VDef (id, [ _; _ ]) -> id = comp
        | _ -> false)
        "a partial application of comp is stuck")
