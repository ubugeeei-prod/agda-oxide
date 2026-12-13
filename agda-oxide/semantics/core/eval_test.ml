let describe, require, equal_int = Test.(describe, require, equal_int)
let raises, fail, assert_eq = Test.(raises, fail, assert_eq)

open Term

let () =
  describe "eval" @@ fun it ->
  let set = Sort (Universe (Def level_zero)) in

  let add st name type_ definition =
    add_global st ~name ~type_ ~type_value:(Eval.eval st [] type_) definition
  in

  let datatype ?(record = false) ?(eta = false) ?(parameters = 0) () =
    Datatype
      {
        parameters;
        indices = 0;
        constructors = [||];
        record;
        eta;
        projections = [||];
        transport_parameters = [||];
        irrelevant = [||];
        positive = [||];
        defined = false;
      }
  in

  let complete st data constructors projections =
    match (global st data).definition with
    | Datatype info ->
        info.constructors <- constructors;
        info.projections <- projections;
        info.defined <- true
    | _ -> fail "not a datatype"
  in

  let install st id tree =
    match (global st id).definition with
    | Function fn -> fn.tree <- Some tree
    | _ -> fail "not a function"
  in

  let function_ () =
    Function { tree = None; constant = None; builtin = None }
  in

  (* ℕ with zero and suc, and addition by cases on its first argument. *)
  let naturals st =
    let nat = add st "ℕ" set (datatype ()) in
    let zero =
      add st "zero" (Def nat)
        (Constructor
           {
             datatype = nat;
             ordinal = 0;
             parameters = 0;
             fields = 0;
             index_fields = None;
           })
    in
    let suc =
      add st "suc"
        (Pi (explicit "n", Def nat, Def nat))
        (Constructor
           {
             datatype = nat;
             ordinal = 1;
             parameters = 0;
             fields = 1;
             index_fields = None;
           })
    in
    complete st nat [| zero; suc |] [||];
    let plus =
      add st "_+_"
        (Pi (explicit "m", Def nat, Pi (explicit "n", Def nat, Def nat)))
        (function_ ())
    in
    install st plus
      (Bind
         (Bind
            (Split
               {
                 slot = 0;
                 data = nat;
                 index_refinements = None;
                 branches =
                   [:
                     Some (0, Body (Var 0));
                     Some
                       ( 1,
                         Body
                           (App (Con suc, App (App (Def plus, Var 0), Var 1)))
                       );
                   :];
               })));
    (nat, zero, suc, plus)
  in

  let rec numeral zero suc count =
    if count = 0 then Con zero else App (Con suc, numeral zero suc (count - 1))
  in

  let normal st term = Eval.quote st 0 (Eval.eval st [] term) in

  let booleans st =
    let bool = add st "Bool" set (datatype ()) in
    let constructor name ordinal =
      add st name (Def bool)
        (Constructor
           {
             datatype = bool;
             ordinal;
             parameters = 0;
             fields = 0;
             index_fields = None;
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
        let st = create ~eval_mode:mode () in
        let nat, zero, suc, _ = naturals st in
        bind_naturals st ~zero ~suc;
        let fn = add st "select" set (function_ ()) in
        (* Split on an alias of the first argument. Bind the last argument
         only after the split. The successor field precedes the old slots. *)
        let split yes =
          Bind
            (Bound
               ( Var 0,
                 Bind
                   (Split
                      {
                        slot = 1;
                        data = nat;
                        index_refinements = None;
                        branches =
                          [:
                            Some (0, Bind (Body (Var 0)));
                            Some (1, Bind (Bound (Var 1, Body (Var yes))));
                          :];
                      }) ))
        in
        install st fn (split 0);
        let num n = VLit (Nat n) in
        let apply s x = Eval.apply_global s fn [ x; num 8; num 42 ] in
        let before = remaining_steps st in
        let values =
          List.map (apply st)
            [ num 0; num 18; VCon (suc, [ num 9 ]); VCon (zero, []) ]
        in
        assert_eq ~expected:(List.map num [ 42; 17; 9; 42 ]) values;
        equal_int ~expected:4 (before - remaining_steps st);
        let hits_before = projection_hits st in
        let original = fork st ~fuel:8 in
        equal_int ~expected:0 (projection_hits original);
        install st fn (split 1);
        assert_eq ~expected:(num 42) (apply st (num 18));
        assert_eq ~expected:(num 17) (apply original (num 18));
        let neutral = VRigid (0, []) in
        let misses = [ Eval.apply_global st fn [ num 0 ]; apply st neutral ] in
        equal_int ~expected:(if mode = Projection then 4 else 0) hits_before;
        equal_int
          ~expected:(if mode = Projection then 5 else 0)
          (projection_hits st);
        let call =
          App (App (App (Def fn, Lit (Nat 18)), Lit (Nat 8)), Lit (Nat 42))
        in
        assert_eq ~expected:(num 42) (Eval.eval st [] call);
        equal_int
          ~expected:(if mode = Projection then 6 else 0)
          (projection_hits st);
        st.fuel <- 0;
        raises ~expected:"body step"
          ~matches:(function Resource_exhausted Steps -> true | _ -> false)
          (fun () -> ignore (apply st (num 0)));
        st.depth <- st.max_depth;
        raises ~expected:"call depth"
          ~matches:(function Resource_exhausted Depth -> true | _ -> false)
          (fun () -> ignore (apply st (num 18)));
        misses
      in
      assert_eq ~expected:(trial Reference) (trial Projection));
  it
    "should defer extra arguments, unsolved metas and computed aliases to the \
     evaluator" (fun () ->
      let trial mode =
        let st = create ~eval_mode:mode () in
        let nat, zero, suc, _ = naturals st in
        bind_naturals st ~zero ~suc;
        let fn = add st "pick" set (function_ ()) in
        let g = add st "other" set (function_ ()) in
        install st g (Body (Lit (Nat 19)));
        install st fn
          (Bind
             (Split
                {
                  slot = 0;
                  data = nat;
                  index_refinements = None;
                  branches =
                    [:
                      Some (0, Bind (Body (Var 0)));
                      Some (1, Bound (Def g, Body (Var 0)));
                    :];
                }));
        let num n = VLit (Nat n) in
        let call args = Eval.apply_global st fn args in
        let identity = Eval.eval st [] (Lam (explicit "x", Var 0)) in
        assert_eq ~expected:(num 9) (call [ num 0; identity; num 9 ]);
        let fuel = remaining_steps st in
        assert_eq ~expected:(num 19) (call [ num 2 ]);
        equal_int ~expected:2 (fuel - remaining_steps st);
        let meta = fresh_meta st in
        let blocked = call [ VFlex (meta, []); num 42 ] in
        (match blocked with
        | VBlocked (_, _, m) when m = meta -> ()
        | _ -> fail "expected blocked split");
        st.metas.(meta).solution <- Some (num 0);
        assert_eq ~expected:(num 42) (Eval.force st blocked);
        equal_int ~expected:0 (projection_hits st);
        remaining_steps st
      in
      equal_int ~expected:(trial Reference) (trial Projection));
  it "should fall back beyond the projection plan slot bound" (fun () ->
      let st = create ~eval_mode:Projection () in
      let bool, yes, _ = booleans st in
      let fn = add st "last" set (function_ ()) in
      let call n =
        let leaf = Some (0, Body (Var 0)) in
        let split =
          Split
            {
              slot = 0;
              data = bool;
              index_refinements = None;
              branches = [: leaf; leaf :];
            }
        in
        let args =
          List.init n (function 0 -> VCon (yes, []) | i -> VLit (Nat i))
        in
        install st fn (List.fold_left (fun tree _ -> Bind tree) split args);
        assert_eq ~expected:(VLit (Nat (n - 1))) (Eval.apply_global st fn args)
      in
      call 32;
      call 33;
      equal_int ~expected:1 (projection_hits st));
  let text_primitive st name operation =
    Def (add st name set (Primitive (Text_operation operation)))
  in

  let builtin_function st ~operand ~result ~arity builtin body =
    let rec signature = function
      | 0 -> result
      | arity -> Pi (explicit "_", operand, signature (arity - 1))
    in
    let rec tree = function 0 -> body | arity -> Bind (tree (arity - 1)) in
    let id =
      add st "builtin" (signature arity)
        (Function
           { tree = Some (tree arity); constant = None; builtin = Some builtin })
    in
    fun arguments ->
      List.fold_left (fun fn n -> App (fn, Lit (Nat n))) (Def id) arguments
  in

  let strict_call id input continuation =
    List.fold_left
      (fun fn argument -> App (fn, argument))
      (Def id)
      [ Def level_zero; Def level_zero; set; set; input; continuation ]
  in
  let exhausts_steps action =
    raises ~expected:"step budget"
      ~matches:(function Resource_exhausted Steps -> true | _ -> false)
      action
  in
  it "should ensure that redexes reduce and normal forms are stable" (fun () ->
      let st = create () in
      let identity = Lam (explicit "x", Var 0) in
      require
        (normal st (App (identity, set)) = set)
        "a beta redex did not reduce";
      require (normal st identity = identity) "a normal form changed";
      let constant = Lam (explicit "x", Lam (explicit "y", Var 1)) in
      require
        (normal st (App (App (constant, set), Def level_type)) = set)
        "the wrong variable was returned");
  it "should take curried arguments in order within one binder of depth"
    (fun () ->
      let curried =
        Lam (explicit "x", Lam (explicit "y", Lam (explicit "z", Var 1)))
      in
      let applied =
        App (App (App (curried, Lit (Nat 1)), Lit (Nat 2)), Lit (Nat 3))
      in
      let st = create ~max_depth:1 () in
      assert_eq ~expected:(VLit (Nat 2)) (Eval.eval st [] applied);
      equal_int ~expected:0 (depth st);
      assert_eq
        ~expected:(Lam (explicit "z", Lit (Nat 2)))
        (normal (create ~max_depth:2 ())
           (App (App (curried, Lit (Nat 1)), Lit (Nat 2))));
      raises ~expected:"depth budget"
        ~matches:(function Resource_exhausted Depth -> true | _ -> false)
        (fun () -> ignore (Eval.eval (create ~max_depth:0 ()) [] applied)));
  it "should use the current meta solution on a slice of an open environment"
    (fun () ->
      let check mode =
        let st = create ~eval_mode:mode ~max_depth:1 ~max_steps:0 () in
        let id = fresh_meta st in
        let env = List.init 7 (fun i -> VRigid (i, [])) in
        let captured = [ VLit (Nat 11); VLit (Nat 13) ] in
        let binder = explicit "_" in
        let call = App (App (App (Meta id, Var 4), Var 3), Var 2) in
        let run () = Eval.eval st env call in
        let neutral = run () in
        let supplied = List.map (List.nth env) [ 2; 3; 4 ] in
        assert_eq
          ~expected:(VFlex (id, List.map (fun v -> EApp v) supplied))
          neutral;
        let solve body =
          st.metas.(id).solution <-
            Some
              (Eval.eval st captured
                 (Lam (binder, Lam (binder, Lam (binder, body)))))
        in
        List.iteri
          (fun slot expected ->
            solve (Var slot);
            require (run () == expected) "selected a different value";
            require
              (Eval.force st neutral == expected)
              "replaying the unsolved spine changed its result")
          (supplied @ captured);
        solve (Lam (binder, Var 3));
        (match run () with
        | VLam (_, closure) ->
            assert_eq ~expected:(supplied @ captured) closure.env;
            require
              (Eval.drop_variables closure.env 3 == captured)
              "lost the captured suffix";
            require
              (closure.env != Eval.drop_variables env 2)
              "aliased the caller's bindings"
        | _ -> fail "expected a residual closure");
        st.metas.(id).solution <- None;
        assert_eq ~expected:neutral (run ());
        equal_int ~expected:0 (depth st);
        equal_int ~expected:0 (remaining_steps st)
      in
      List.iter check [ Reference; Cached; Native; Projection ]);
  it "should read unary operands from the supplied slice and its captures"
    (fun () ->
      let st = create ~max_depth:1 ~max_steps:0 () in
      let meta = fresh_meta st in
      let b = explicit "_" in
      let captured = VRigid (7, []) in
      let env =
        [ VLit (Nat 8); VRigid (3, []); VRigid (2, []); VRigid (1, []) ]
      in
      let call = App (App (Meta meta, Var 2), Var 1) in
      let run body =
        st.metas.(meta).solution <-
          Some (Eval.eval st [ captured ] (Lam (b, Lam (b, body))));
        Eval.eval st env call
      in
      List.iteri
        (fun i value ->
          assert_eq ~expected:(VSort (VUniverse value))
            (run (Sort (Universe (Var i))));
          assert_eq
            ~expected:(VLevel (0, [ (value, 1) ]))
            (run (App (Def level_suc, Var i))))
        [ List.nth env 1; List.nth env 2; captured ];
      equal_int ~expected:0 (depth st);
      raises ~expected:"unbound variable"
        ~matches:(function Internal "unbound variable" -> true | _ -> false)
        (fun () -> ignore (run (App (Def level_suc, Var 3)))));
  it "should keep constructor fields in reverse order and force numeral inputs"
    (fun () ->
      let st = create () in
      let _, zero, suc, _ = naturals st in
      let tuple = add st "Tuple" set (datatype ()) in
      let tag =
        add st "tuple" set
          (Constructor
             {
               datatype = tuple;
               ordinal = 0;
               parameters = 0;
               fields = 3;
               index_fields = None;
             })
      in
      let env = [ VLit (Nat 2); VRigid (7, []); VLit (Nat 4) ] in
      let call = App (App (App (Con tag, Var 2), Var 1), Var 0) in
      assert_eq ~expected:(VCon (tag, env)) (Eval.eval st env call);
      st.nat_zero <- zero;
      st.nat_suc <- suc;
      assert_eq ~expected:(VLit (Nat 3))
        (Eval.eval st env (App (Con suc, Var 0)));
      assert_eq
        ~expected:(VCon (suc, [ List.nth env 1 ]))
        (Eval.eval st env (App (Con suc, Var 1))));
  it "should release the meta's depth slot before applying surplus arguments"
    (fun () ->
      let st = create ~max_depth:1 ~max_steps:0 () in
      let binder = explicit "_" in
      let id = fresh_meta st in
      let identity = Eval.eval st [] (Lam (binder, Var 0)) in
      let selected = VRigid (4, []) in
      let env = [ selected; VLit (Nat 8); identity; VLit (Nat 99) ] in
      let term = App (App (App (Meta id, Var 2), Var 1), Var 0) in
      let solve body = st.metas.(id).solution <- Some (Eval.eval st [] body) in
      solve (Lam (binder, Lam (binder, Var 1)));
      require (Eval.eval st env term == selected) "lost the surplus argument";
      equal_int ~expected:0 (depth st);
      solve (Lam (binder, Lam (binder, Lam (binder, Var 3))));
      raises ~expected:"unbound capture"
        ~matches:(function Internal "unbound variable" -> true | _ -> false)
        (fun () -> ignore (Eval.eval st env term)));
  it "should keep the original syntax of a quoted variable run" (fun () ->
      let st = create () in
      let id = add st "quote" set Axiom in
      let env = List.init 4 (fun i -> VRigid (i, [])) in
      let operand = Var 1 in
      let term = App (App (App (Def id, Var 3), Var 2), operand) in
      Eval.with_operand_capture st ~quotation:id ~return:None (fun () ->
          let result = Eval.eval st env term in
          match Eval.captured_operand st result with
          | Some closure ->
              require (closure.env == env) "lost the quotation environment";
              assert_eq ~expected:operand closure.body
          | None -> fail "missing quoted operand"));
  it "should resume an interrupted variable run in the original argument order"
    (fun () ->
      let st = create ~max_steps:0 () in
      let env = List.init 9 (fun i -> VLit (Nat i)) in
      let id = fresh_meta st in
      let apply head args =
        List.fold_left (fun fn arg -> App (fn, arg)) head args
      in
      let check args expected =
        assert_eq
          ~expected:
            (VFlex (id, List.map (fun n -> EApp (VLit (Nat n))) expected))
          (Eval.eval st env (apply (Meta id) args))
      in
      check [ Var 8; Var 2; Var 2; Var 1; Var 0 ] [ 0; 1; 2; 2; 8 ];
      check [ Var 0; Lit (Nat 12); Var 4; Var 3 ] [ 3; 4; 12; 0 ];
      let st = create ~max_depth:0 ~max_steps:0 () in
      let id = fresh_meta st in
      let b = explicit "_" in
      st.metas.(id).solution <- Some (Eval.eval st [] (Lam (b, Lam (b, Var 0))));
      raises ~expected:"unbound argument before binder depth"
        ~matches:(function Internal "unbound variable" -> true | _ -> false)
        (fun () -> ignore (Eval.eval st env (apply (Meta id) [ Var 9; Var 8 ])));
      raises ~expected:"binder depth"
        ~matches:(function Resource_exhausted Depth -> true | _ -> false)
        (fun () -> ignore (Eval.eval st env (apply (Meta id) [ Var 8; Var 7 ]))));
  it
    "should project a solved meta from consecutive variables without allocating"
    (fun () ->
      let st = create ~max_depth:1 ~max_steps:0 () in
      let id = fresh_meta st in
      let b = explicit "_" in
      st.metas.(id).solution <-
        Some (Eval.eval st [] (Lam (b, Lam (b, Lam (b, Var 1)))));
      let env =
        Sys.opaque_identity
          [ VRigid (0, []); VRigid (1, []); VRigid (2, []); VRigid (3, []) ]
      in
      let call = App (App (App (Meta id, Var 3), Var 2), Var 1) in
      let expected = List.nth env 2 in
      let iterations = 100_000 in
      Test.measure_allocation "meta_argument_run" ~iterations
        ~expected:iterations (fun () ->
          let hits = ref 0 in
          for _ = 1 to iterations do
            if Eval.eval st env call == expected then incr hits
          done;
          !hits));
  it "should project a supplied or captured record in a solved meta" (fun () ->
      let st = create ~max_depth:1 ~max_steps:0 () in
      let id = fresh_meta st and pending = fresh_meta st in
      let b = explicit "_" in
      let first = VRigid (12, []) and second = VRigid (15, []) in
      let pair = VCon (0, [ second; first ]) in
      let env = [ VLit (Nat 0); pair; VFlex (pending, []); VLit (Nat 9) ] in
      let captured = [ VCon (0, [ first; second ]) ] in
      let call = App (App (Meta id, Var 2), Var 1) in
      let solve index =
        st.metas.(id).solution <-
          Some
            (Eval.eval st captured (Lam (b, Lam (b, Proj (Var index, 0, id)))))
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
      assert_eq ~expected:(VFlex (pending, [ EProj (0, id) ])) blocked;
      st.metas.(pending).solution <- Some pair;
      require (Eval.force st blocked == first) "lost the projected blocker";
      equal_int ~expected:0 (remaining_steps st);
      equal_int ~expected:0 (depth st);
      solve 3;
      raises ~expected:"unbound captured record"
        ~matches:(function Internal "unbound variable" -> true | _ -> false)
        (fun () -> ignore (Eval.eval st env call)));
  it "should select a record directly from a saturated variable run" (fun () ->
      let iterations = 100_000 in
      let st =
        create ~eval_mode:Native ~max_steps:(iterations + 3) ~max_depth:1 ()
      in
      let id = add st "first" set (function_ ()) in
      let tree = Bind (Bind (Bind (Body (Proj (Var 0, 0, id))))) in
      install st id tree;
      (global st id).call_plan <- compile_call tree;
      let field = VRigid (7, []) in
      let env =
        [
          VLit (Nat 11);
          VCon (0, [ field ]);
          VLit (Nat 2);
          VLit (Nat 3);
          VLit (Nat 4);
        ]
      in
      let call = App (App (App (Def id, Var 3), Var 2), Var 1) in
      Test.measure_allocation "saturated_field_run" ~iterations
        ~expected:iterations (fun () ->
          let hits = ref 0 in
          for _ = 1 to iterations do
            if Eval.eval st env call == field then incr hits
          done;
          !hits);
      equal_int ~expected:3 (remaining_steps st);
      install st id (Bind (Bind (Bind (Body (Var 1)))));
      assert_eq ~expected:(VLit (Nat 2)) (Eval.eval st env call);
      install st id tree;
      require (Eval.eval st env call == field) "lost the restored projection";
      equal_int ~expected:0 (depth st));
  it "should evaluate a selected constructor alias with the original surplus"
    (fun () ->
      let trial mode =
        let store = create ~eval_mode:mode () in
        let n, z, successor, _ = naturals store in
        let head = add store "observe" set (function_ ()) in
        let marker = VRigid (9, []) in
        let identity = Eval.eval store [] (Lam (explicit "x", Var 0)) in
        let check fields body surplus fuel =
          let constructor = if fields = [] then z else successor in
          let env = [ VCon (constructor, fields); marker ] in
          let subtree = Bound (Var 0, Body body) in
          let split =
            Split
              {
                slot = 1;
                data = n;
                branches = [: Some (0, subtree); Some (1, subtree) :];
                index_refinements = None;
              }
          in
          let observe tree env size =
            let state = fork store ~fuel in
            let result =
              try Ok (Eval.run state head tree env size surplus surplus)
              with (Internal _ | Resource_exhausted _) as exn -> Error exn
            in
            (result, remaining_steps state, depth state)
          in
          let expected =
            observe subtree (fields @ env) (2 + List.length fields)
          in
          let actual = observe split env 2 in
          assert_eq ~expected actual;
          let result, _, _ = actual in
          (match (body, result) with
          | Lam _, Ok (VLam (_, closure)) ->
              require
                (Eval.drop_variables closure.env (1 + List.length fields) == env)
                "lost the branch environment suffix";
              require (closure.env != env)
                "reused the outer binding as the alias"
          | _ -> ());
          result
        in
        List.iter
          (fun body ->
            ignore (check [ marker ] body [] 1);
            ignore (check [] body [] 1);
            ignore (check [ marker ] body [] 0))
          [
            Var 0;
            Var 1;
            Var 2;
            Var 7;
            Con z;
            Lit (Nat 5);
            Def erased;
            Lam (explicit "x", Var 2);
          ];
        assert_eq ~expected:(Ok marker)
          (check [ identity ] (Var 0) [ marker ] 1);
        ignore (check [ marker; VLit (Nat 2) ] (Var 3) [] 1)
      in
      List.iter trial [ Reference; Cached; Native; Projection ]);
  it "should return the selected constructor field without a branch environment"
    (fun () ->
      let iterations = 100_000 in
      let st = create ~max_steps:iterations () in
      let nat, _, suc, id = naturals st in
      let value = VRigid (3, []) in
      let env = [ VCon (suc, [ value ]) ] in
      let tree =
        Split
          {
            slot = 0;
            data = nat;
            branches = [: None; Some (1, Bound (Var 0, Body (Var 0))) :];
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
      equal_int ~expected:0 (remaining_steps st));
  it "should dispatch only current Boolean family trees" (fun () ->
      let st = create ~eval_mode:Cached ~max_depth:2 () in
      let bool, first, second = booleans st in
      bind_boolean st ~value:true first;
      bind_boolean st ~value:false second;
      let left = add st "Left" set Axiom in
      let right = add st "Right" set Axiom in
      let type_ = Pi (explicit "b", Def bool, set) in
      let id = add st "F" type_ (function_ ()) in
      let fn = global st id in
      let family a b =
        Bind
          (Split
             {
               slot = 0;
               data = bool;
               index_refinements = None;
               branches = [: Some (0, Body (Def a)); Some (0, Body (Def b)) :];
             })
      in
      let tree = family left right in
      install st id tree;
      let hits state =
        match state.evaluation with Families c -> c.hits | _ -> assert false
      in
      let check state constructor target count =
        let before = remaining_steps state in
        assert_eq
          ~expected:(VDef (target, []))
          (Eval.eval state [] (App (Def id, Con constructor)));
        equal_int ~expected:count (hits state);
        equal_int ~expected:(before - 1) (remaining_steps state);
        equal_int ~expected:0 (depth state)
      in
      check st first left 0;
      fn.call_plan <- compile_call tree;
      check st first left 1;
      check st second right 2;
      check (fork st ~fuel:1) second right 1;
      fn.type_ <- set;
      check st second right 2;
      fn.type_ <- type_;
      install st id (family right left);
      check st second left 2;
      install st id tree;
      fn.call_plan <- compile_call tree;
      check st first left 3;
      let rule =
        add_rewrite_rule st
          {
            proof = id;
            head = first;
            uninvertible = false;
            patterns = [];
            arity = 0;
            variables = 0;
            rhs = Con second;
          }
      in
      activate_rewrite_rules st [ rule ];
      let shallow = fork st ~fuel:2 in
      enter shallow;
      raises ~expected:"rewrite depth"
        ~matches:(function Resource_exhausted Depth -> true | _ -> false)
        (fun () -> ignore (Eval.apply_global shallow id [ VCon (first, []) ]));
      assert_eq
        ~expected:(VDef (right, []))
        (Eval.apply_global st id [ VCon (first, []) ]);
      equal_int ~expected:3 (hits st));
  it
    "should follow visible eta helpers through both projections of a field call"
    (fun () ->
      let run eval_mode =
        let st = create ~eval_mode () in
        let record = add st "Pair" set (datatype ~record:true ~eta:true ()) in
        let ctor =
          add st "pair" set
            (Constructor
               {
                 datatype = record;
                 ordinal = 0;
                 parameters = 0;
                 fields = 2;
                 index_fields = None;
               })
        in
        let fst = add st "fst" set Axiom and snd = add st "snd" set Axiom in
        complete st record [| ctor |] [| fst; snd |];
        let helper name body =
          let id = add st name set (function_ ()) in
          let tree = Bind (Bind (Body body)) in
          install st id tree;
          (id, tree)
        in
        let pair name first second =
          let call id = App (App (Def id, Var 1), Var 0) in
          let id, source =
            helper name (App (App (Con ctor, call first), call second))
          in
          (global st id).call_plan <-
            Pair_call { source; arity = 2; record; first; second };
          id
        in
        let a, _ = helper "a" (Var 1) and b, _ = helper "b" (Var 0) in
        let inner = pair "inner" a b in
        let outer = pair "outer" inner b in
        let x = VLit (Nat 3) and y = VLit (Nat 7) in
        let spine = [ EApp x ] in
        let env = [ VCon (ctor, [ y; VDef (outer, spine) ]); y ] in
        let result = App (Proj (Var 0, 0, fst), Var 1) in
        let left = Proj (result, 0, fst) in
        let observe st i p = Eval.eval st env (Proj (left, i, p)) in
        let before = remaining_steps st in
        assert_eq ~expected:x (observe st 0 fst);
        let spent = before - remaining_steps st in
        assert_eq ~expected:y (observe st 1 snd);
        assert_eq ~expected:y (Eval.eval st env (Proj (result, 1, snd)));
        assert_eq ~expected:(VCon (ctor, [ y; x ])) (Eval.eval st env left);
        equal_int ~expected:0 (depth st);
        let forward head x y = App (App (Def head, Var x), Var y) in
        let wrapper, source = helper "wrapper" (forward outer 1 0) in
        let retained state =
          state.call_inference <- Lossy;
          let call = VCall (wrapper, spine, VDef (outer, spine)) in
          let env = [ VCon (ctor, [ y; call ]); y ] in
          Eval.eval state env (Proj (left, 0, fst))
        in
        let selected = fork st ~fuel:100 in
        let expected = VCall (a, [ EApp y; EApp x ], x) in
        assert_eq ~expected (retained selected);
        equal_int ~expected:0 (depth selected);
        let selected_steps = 100 - remaining_steps selected in
        (global st b).sealed <- true;
        let ordinary = fork st ~fuel:100 in
        assert_eq ~expected (retained ordinary);
        require
          (selected_steps < 100 - remaining_steps ordinary)
          "evaluated the hidden sibling";
        (global st b).sealed <- false;
        let limited = fork st ~fuel:(selected_steps - 1) in
        raises ~expected:"retained helper step budget"
          ~matches:(function Resource_exhausted Steps -> true | _ -> false)
          (fun () -> ignore (retained limited));
        let wrapped st =
          let env = [ VCon (ctor, [ y; VDef (wrapper, spine) ]); y ] in
          Eval.eval st env (Proj (left, 0, fst))
        in
        let before = remaining_steps st in
        assert_eq ~expected:x (wrapped st);
        equal_int ~expected:(spent + 1) (before - remaining_steps st);
        equal_int ~expected:0 (depth st);
        let limited = fork st ~fuel:spent in
        raises ~expected:"wrapper step budget"
          ~matches:(function Resource_exhausted Steps -> true | _ -> false)
          (fun () -> ignore (wrapped limited));
        let captured = remaining_steps st in
        assert_eq ~expected:x
          (Eval.with_operand_capture st ~quotation:erased ~return:None
             (fun () -> wrapped st));
        equal_int ~expected:6 (captured - remaining_steps st);
        (global st wrapper).sealed <- true;
        equal_int ~expected:(-1) (Eval.forwarded_pair st wrapper spine);
        (global st wrapper).sealed <- false;
        equal_int ~expected:(-1) (Eval.forwarded_pair st wrapper []);
        equal_int ~expected:(-1)
          (Eval.forwarded_pair st wrapper [ EProj (0, fst) ]);
        install st wrapper (Bind (Bind (Body (forward outer 0 1))));
        assert_eq ~expected:y (wrapped st);
        install st wrapper source;
        let select = Eval.pair_field st outer in
        equal_int ~expected:(-1) (select [] 0 fst);
        equal_int ~expected:(-1) (select [ EProj (0, fst) ] 0 fst);
        equal_int ~expected:(-1) (select spine 0 snd);
        (global st b).sealed <- true;
        equal_int ~expected:(-1) (select spine 0 fst);
        (global st b).sealed <- false;
        equal_int ~expected:inner (select spine 0 fst);
        let limited = fork st ~fuel:(spent - 1) in
        raises ~expected:"step budget"
          ~matches:(function Resource_exhausted Steps -> true | _ -> false)
          (fun () -> ignore (observe limited 0 fst));
        install st inner
          (Bind (Bind (Body (App (App (Con ctor, Var 0), Var 1)))));
        assert_eq ~expected:y (observe st 0 fst);
        install st outer
          (Bind (Bind (Body (App (App (Con ctor, Var 0), Var 1)))));
        equal_int ~expected:(-1) (select spine 0 fst);
        assert_eq ~expected:y (Eval.eval st env left);
        spent
      in
      List.iter
        (fun mode -> equal_int ~expected:3 (run mode))
        [ Reference; Projection; Cached; Native ]);
  it "should compile only bounded projections of the last parameter" (fun () ->
      let rec bind n body = if n = 0 then body else bind (n - 1) (Bind body) in
      let body = Body (Proj (Var 0, 1, 7)) in
      List.iter
        (fun arity ->
          let tree = bind arity body in
          match (tree, compile_call tree) with
          | Bind next, Field_call plan ->
              require (plan.after_first == next) "lost the installed tree";
              assert_eq
                ~expected:(arity - 1, 1, 7)
                (plan.remaining_binders, plan.field, plan.projection)
          | _ -> fail "missing field call")
        [ 1; 2; 32 ];
      List.iter
        (fun tree -> assert_eq ~expected:Ordinary_call (compile_call tree))
        [
          body;
          bind 33 body;
          bind 2 (Body (Proj (Var 1, 0, 7)));
          bind 2 (Bound (Var 0, body));
        ]);
  it "should agree with the installed projection tree at each call boundary"
    (fun () ->
      let run compiled args fuel depth_limit update =
        let st =
          create ~eval_mode:Native ~max_steps:fuel ~max_depth:depth_limit ()
        in
        let id = add st "project" set (function_ ()) in
        let tree = Bind (Bind (Bind (Body (Proj (Var 0, 0, id))))) in
        install st id tree;
        if compiled then (global st id).call_plan <- compile_call tree;
        update st id;
        let identity = Eval.eval st [] (Lam (explicit "x", Var 0)) in
        let env =
          [
            VLit (Nat 12); VCon (0, [ identity ]); VRigid (7, []); VLit (Nat 4);
          ]
        in
        let call =
          List.fold_left (fun fn index -> App (fn, Var index)) (Def id) args
        in
        let result =
          try Ok (Eval.eval st env call)
          with (Internal _ | Resource_exhausted _) as exn -> Error exn
        in
        (result, remaining_steps st, depth st)
      in
      let unchanged _ _ = () in
      let replace st id = install st id (Bind (Bind (Bind (Body (Var 1))))) in
      let withhold st id =
        match (global st id).definition with
        | Function fn -> fn.tree <- None
        | _ -> fail "expected a projection function"
      in
      let rewrite st id =
        let rule =
          add_rewrite_rule st
            {
              proof = erased;
              head = id;
              uninvertible = true;
              patterns = [ Rewrite_variable 0; Rewrite_variable 1 ];
              arity = 2;
              variables = 2;
              rhs = Lit (Nat 17);
            }
        in
        activate_rewrite_rules st [ rule ]
      in
      let compare args fuel limit update =
        let expected = run false args fuel limit update in
        let actual = run true args fuel limit update in
        assert_eq ~expected actual;
        let value, _, _ = actual in
        value
      in
      (match compare [ 3 ] 0 1 unchanged with
      | Ok (VDef (_, [ EApp (VLit (Nat 4)) ])) -> ()
      | _ -> fail "lost the single argument of a partial projection");
      ignore (compare [ 3; 2 ] 0 1 unchanged);
      assert_eq ~expected:(Ok (VLit (Nat 17))) (compare [ 3; 2 ] 16 3 rewrite);
      (match compare [ 3; 2; 1 ] 0 1 withhold with
      | Ok (VBlocked (id, _, blocker)) when blocker = undefined id -> ()
      | _ -> fail "reduced a withheld projection");
      ignore (compare [ 3; 2; 1 ] 1 1 unchanged);
      assert_eq ~expected:(Ok (VLit (Nat 12)))
        (compare [ 3; 2; 1; 0 ] 1 2 unchanged);
      assert_eq ~expected:(Error (Resource_exhausted Depth))
        (compare [ 3; 2; 1; 0 ] 1 1 unchanged);
      assert_eq ~expected:(Error (Resource_exhausted Steps))
        (compare [ 3; 2; 0 ] 0 1 unchanged);
      assert_eq ~expected:(Error (Internal "unbound variable"))
        (compare [ 4; 2; 1 ] 0 0 unchanged);
      assert_eq
        ~expected:(Ok (VRigid (7, [])))
        (compare [ 3; 2; 1 ] 1 1 replace));
  it "should resume a projection at the caller's first extra argument"
    (fun () ->
      let run mode compiled fuel limit change =
        let st = create ~eval_mode:mode ~max_depth:limit ~max_steps:fuel () in
        let field = add st "field" set (function_ ()) in
        let tree = Bind (Bind (Bind (Body (Proj (Var 0, 0, field))))) in
        install st field tree;
        let global = global st field in
        if compiled then global.call_plan <- compile_call tree;
        let delay = add st "delay" set (function_ ()) in
        install st delay (Bind (Body (Var 0)));
        let identity = Eval.eval st [] (Lam (explicit "x", Var 0)) in
        let record = VCon (0, [ identity ]) in
        let operand = App (Def delay, Lit (Nat 8)) in
        let body left = App (App (Def field, left), operand) in
        let call left args = Eval.case_body st (body left) [] args in
        let invoke () =
          let left = Lit (Nat 1) in
          match change with
          | `Resume -> call left [ record; VLit (Nat 47) ]
          | `Unbound -> call (Var 0) [ record ]
          | `Neutral -> call left [ VFlex (fresh_meta st, []) ]
          | `Captured ->
              Eval.with_operand_capture st ~quotation:field ~return:None
                (fun () -> call left [ record ])
          | `Replace ->
              install st field (Bind (Bind (Bind (Body (Var 1)))));
              call left [ record ]
          | `Withhold ->
              global.sealed <- true;
              (match global.definition with
              | Function fn -> fn.tree <- None
              | _ -> assert false);
              call left [ record ]
          | `Rewrite ->
              let rule =
                add_rewrite_rule st
                  {
                    proof = erased;
                    head = field;
                    uninvertible = true;
                    patterns = [ Rewrite_variable 0; Rewrite_variable 1 ];
                    arity = 2;
                    variables = 2;
                    rhs = Lam (explicit "r", Lit (Nat 9));
                  }
              in
              activate_rewrite_rules st [ rule ];
              call left [ record ]
        in
        let result =
          try Ok (invoke ())
          with (Internal _ | Resource_exhausted _) as exn -> Error exn
        in
        (result, remaining_steps st, depth st)
      in
      let check mode =
        let compare fuel limit change =
          let expected = run mode false fuel limit change in
          let actual = run mode true fuel limit change in
          assert_eq ~expected actual;
          actual
        in
        assert_eq ~expected:(Ok (VLit (Nat 47)), 0, 0) (compare 3 1 `Resume);
        assert_eq
          ~expected:(Error (Internal "unbound variable"), 0, 0)
          (compare 2 1 `Unbound);
        assert_eq ~expected:(Ok (VLit (Nat 8)), 0, 0) (compare 3 1 `Replace);
        let rewritten, _, _ = compare 20 4 `Rewrite in
        assert_eq ~expected:(Ok (VLit (Nat 9))) rewritten;
        List.iter
          (fun change -> ignore (compare 6 3 change))
          [ `Captured; `Withhold; `Neutral ];
        ignore (compare 2 1 `Resume);
        ignore (compare 3 0 `Resume)
      in
      List.iter check [ Reference; Projection; Cached; Native ]);
  it "should avoid constructing a discarded partial field spine" (fun () ->
      let iterations = 100_000 in
      let st = create ~max_steps:(iterations * 2) ~max_depth:1 () in
      let id = add st "field" set (function_ ()) in
      let tree = Bind (Bind (Bind (Body (Proj (Var 0, 0, id))))) in
      install st id tree;
      (global st id).call_plan <- compile_call tree;
      let body = App (App (Def id, Var 1), Var 0) in
      let env = [ VRigid (2, []); VRigid (1, []) ] in
      let result = VRigid (9, []) in
      let args = [ VCon (0, [ result ]) ] in
      Test.measure_allocation "resumed_field" ~iterations ~expected:iterations
        (fun () ->
          let hits = ref 0 in
          for _ = 1 to iterations do
            if Eval.case_body st body env args == result then incr hits
          done;
          !hits);
      equal_int ~expected:0 (depth st);
      equal_int ~expected:0 (remaining_steps st));
  it "should preserve every argument and the captured environment" (fun () ->
      let st = create ~max_depth:1 ~max_steps:0 () in
      let binder = explicit "_" in
      let value i = VLit (Nat i) in
      for count = 1 to 8 do
        let arguments = List.init count (fun i -> value (i + 1)) in
        for index = 0 to count do
          let term =
            List.fold_left
              (fun body _ -> Lam (binder, body))
              (Var index) arguments
          in
          let fn = Eval.eval st [ value 0 ] term in
          let actual = Eval.apply_all st fn arguments in
          assert_eq ~expected:(value (count - index)) actual;
          equal_int ~expected:0 (depth st)
        done
      done);
  it "should index the captured environment beyond the supplied arguments"
    (fun () ->
      let binder = explicit "_" in
      let outer = VRigid (0, []) in
      let select index =
        let st = create ~max_depth:1 ~max_steps:0 () in
        let fn =
          Eval.eval st [ VLit (Nat 1); outer ]
            (Lam (binder, Lam (binder, Var index)))
        in
        Eval.apply_all st fn [ VLit (Nat 2); VLit (Nat 3) ]
      in
      require (select 3 == outer) "lost the captured value";
      List.iter
        (fun index ->
          raises ~expected:"unbound variable"
            ~matches:(function
              | Internal "unbound variable" -> true | _ -> false)
            (fun () -> ignore (select index)))
        [ -1; 4; max_int ]);
  it "should project a neutral argument without allocating an environment"
    (fun () ->
      let st = create ~max_depth:1 ~max_steps:0 () in
      let binder = explicit "_" in
      let fn =
        Eval.eval st [] (Lam (binder, Lam (binder, Lam (binder, Var 1))))
      in
      let selected = VRigid (0, []) in
      let arguments =
        Sys.opaque_identity [ VLit (Nat 1); selected; VLit (Nat 3) ]
      in
      let iterations = 100_000 in
      Test.measure_allocation "curried_projection" ~iterations
        ~expected:iterations (fun () ->
          let hits = ref 0 in
          for _ = 1 to iterations do
            if Eval.apply_all st fn arguments == selected then incr hits
          done;
          !hits);
      equal_int ~expected:0 (depth st);
      equal_int ~expected:0 (remaining_steps st));
  it "should bind only the consumed prefix before applying a computed closure"
    (fun () ->
      let st = create ~max_depth:2 ~max_steps:0 () in
      let binder = explicit "_" in
      let identity = Lam (binder, Var 0) in
      let body = App (identity, Lam (binder, Var 3)) in
      let fn =
        Eval.eval st [] (Lam (binder, Lam (binder, Lam (binder, body))))
      in
      let first = VRigid (0, []) in
      let args = [ first; VLit (Nat 2); VLit (Nat 3); VLit (Nat 4) ] in
      require (Eval.apply_all st fn args == first) "lost the first binder";
      equal_int ~expected:0 (depth st));
  it "should keep the final curried body inside its depth limit" (fun () ->
      let binder = explicit "_" in
      let rec wrap n term =
        if n = 0 then term else wrap (n - 1) (Lam (binder, term))
      in
      let count = 128 in
      let nested = App (Lam (binder, Var count), Var 0) in
      let term = wrap count nested in
      let arguments = List.init count (fun i -> VLit (Nat i)) in
      let run st = Eval.apply_all st (Eval.eval st [] term) arguments in
      raises ~expected:"nested application depth"
        ~matches:(function Resource_exhausted Depth -> true | _ -> false)
        (fun () -> ignore (run (create ~max_depth:1 ())));
      let st = create ~max_depth:2 ~max_steps:0 () in
      assert_eq ~expected:(VLit (Nat 0)) (run st);
      equal_int ~expected:0 (depth st));
  it "should release curried depth before applying surplus arguments" (fun () ->
      let binder = explicit "_" in
      let first = Lam (binder, Lam (binder, Var 1)) in
      let identity = Lam (binder, Var 0) in
      let call = App (App (first, identity), Lit (Nat 5)) in
      let st = create ~max_depth:1 ~max_steps:0 () in
      let result = Eval.eval st [] (App (call, Lit (Nat 13))) in
      assert_eq ~expected:(VLit (Nat 13)) result;
      equal_int ~expected:0 (depth st));
  it "should find the transport parent exactly where readback would" (fun () ->
      let check eval_mode =
        let st = create ~eval_mode () in
        let b = explicit "x" in
        let parent = VRigid (1, []) and other = VRigid (0, []) in
        let meta = fresh_meta st in
        let head = add st "neutral" set Axiom in
        let pending = VFlex (meta, []) in
        let env = [ parent; other ] in
        let run expected value =
          assert_eq ~expected (free_in 0 (Eval.quote st 2 value));
          assert_eq ~expected (Eval.mentions_parent st 1 value);
          equal_int ~expected:0 (depth st)
        in
        let arg = [ EProj (0, head); EApp parent ] in
        run true (VRigid (0, arg));
        run true (VDef (head, arg));
        run true (VFlex (meta, arg));
        run true (VBlocked (head, arg, meta));
        run false (VCon (head, [ other; VLit (Nat 0) ]));
        run true (VCon (head, [ other; parent ]));
        run false (VLam (b, { env; body = Var 0 }));
        run true (VLam (b, { env; body = Lam (b, Var 2) }));
        run false (VPi (b, other, { env; body = Var 2 }));
        run true (VPi (b, parent, { env; body = Var 0 }));
        run true (VPi (b, other, { env; body = Var 1 }));
        let tactic = { b with tactic = Some (Var 0) } in
        run true (VPi (tactic, other, { env; body = Var 0 }));
        let levels = { b with transport_levels = Open_levels (Var 0, Var 0) } in
        run true (VPi (levels, other, { env; body = Var 0 }));
        run false (VLam (tactic, { env; body = Var 0 }));
        let universe = VSort (VUniverse (VLevel (1, [ (pending, 2) ]))) in
        run false universe;
        st.metas.(meta).solution <- Some parent;
        run true universe;
        run true (VSort (VStrict pending));
        run true (VSort (VProposition pending));
        st.metas.(meta).solution <- None;
        run false universe
      in
      List.iter check [ Reference; Projection; Cached; Native ]);
  it "should observe pending solution metas without retaining a previous answer"
    (fun () ->
      let st = create ~eval_mode:Native () in
      let kept = fresh_meta st and hole = fresh_meta st in
      let pending id = id <> kept in
      let query v = Eval.readback_has_meta st 1 pending v in
      let b = { (explicit "x") with tactic = Some (Meta hole) } in
      let head = add st "opaque" set Axiom in
      let arg = VFlex (hole, []) and general = VFlex (kept, []) in
      let body = { env = [ arg ]; body = Var 0 } in
      assert_eq ~expected:false (query (VPi (b, general, body)));
      assert_eq ~expected:true (query (VPi (b, arg, body)));
      assert_eq ~expected:true (query (VLam (b, { body with body = Var 1 })));
      assert_eq ~expected:false (query (VBlocked (head, [], hole)));
      let sort = VSort (VStrict (VLevel (0, [ (arg, 1) ]))) in
      let solution =
        VCon (head, [ general; VDef (head, [ EProj (0, head); EApp sort ]) ])
      in
      assert_eq ~expected:true (query solution);
      st.metas.(hole).solution <- Some general;
      assert_eq ~expected:false (query solution);
      st.metas.(hole).solution <- None;
      assert_eq ~expected:true (query solution);
      equal_int ~expected:0 (depth st));
  it "should find possible calls before reading back a solved argument"
    (fun () ->
      let st = create () in
      let f = add st "f" set Axiom and g = add st "g" set Axiom in
      let hole = fresh_meta st in
      let query = Eval.readback_may_call st 1 (fun id -> id = f) in
      let call = VDef (f, []) and other = VDef (g, []) in
      assert_eq ~expected:true (query call);
      assert_eq ~expected:false (query other);
      assert_eq ~expected:true (query (VBlocked (f, [], hole)));
      assert_eq ~expected:true (query (VDef (g, [ EApp call ])));
      assert_eq ~expected:false (query (VRigid (0, [ EProj (0, f) ])));
      let b = { (explicit "x") with tactic = Some (Def f) } in
      let under value = VLam (b, { env = [ value ]; body = Var 1 }) in
      assert_eq ~expected:true (query (under call));
      assert_eq ~expected:false (query (under other));
      let pending = VFlex (hole, []) in
      assert_eq ~expected:true (query pending);
      st.metas.(hole).solution <- Some other;
      assert_eq ~expected:false (query pending);
      st.metas.(hole).solution <- Some call;
      assert_eq ~expected:true (query pending);
      equal_int ~expected:0 (depth st));
  it "should share completed negative meta queries within one traversal"
    (fun () ->
      let st = create ~eval_mode:Cached () in
      let id = fresh_meta st in
      let calls = ref 0 in
      let pending _ =
        incr calls;
        false
      in
      let arg = VFlex (id, []) in
      let fields = List.init (Eval.Quoted.threshold + 40) (fun _ -> arg) in
      let solution = VCon (0, fields) in
      assert_eq ~expected:false (Eval.readback_has_meta st 0 pending solution);
      equal_int ~expected:Eval.Quoted.threshold !calls;
      assert_eq ~expected:true
        (Eval.readback_has_meta st 0 (fun _ -> true) solution);
      equal_int ~expected:0 (depth st));
  it "should respect readback depth when checking a transport parent" (fun () ->
      let st = create ~eval_mode:Native ~max_depth:1 () in
      raises ~expected:"nested parent query"
        ~matches:(function Resource_exhausted Depth -> true | _ -> false)
        (fun () ->
          ignore
            (Eval.mentions_parent st 1 (VSort (VUniverse (VRigid (1, [])))))));
  it "should quote neutral applications in their original argument order"
    (fun () ->
      let st = create () in
      let binder = explicit "_" in
      let head =
        add st "opaque" (Pi (binder, set, Pi (binder, set, set))) Axiom
      in
      let term = App (App (Def head, Lit (Nat 17)), Lit (Nat 25)) in
      assert_eq ~expected:term (normal st term));
  it "should reuse every environment suffix across variable gaps" (fun () ->
      let reject env n =
        raises ~expected:"unbound variable"
          ~matches:(function Internal "unbound variable" -> true | _ -> false)
          (fun () -> ignore (Eval.drop_variables env n))
      in
      for length = 0 to 17 do
        let env = List.init length (fun i -> VLit (Nat i)) in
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
      let st = create ~max_steps:0 ~max_depth:0 () in
      let env = List.init 80 (fun index -> VLit (Nat (index + 10))) in
      let head = add st "f" set Axiom in
      let apply arguments =
        List.fold_left
          (fun fn argument -> App (fn, argument))
          (Def head) arguments
      in
      let check arguments =
        let expected =
          VDef
            ( head,
              List.rev_map (fun term -> EApp (Eval.eval st env term)) arguments
            )
        in
        assert_eq ~expected (Eval.eval st env (apply arguments))
      in
      check (List.init 80 (fun i -> Var (79 - i)));
      check
        [
          Var 4;
          Var 0;
          Var 79;
          Var 79;
          Var 55;
          apply [ Var 1; Var 0 ];
          Var 20;
          Var 19;
          Var 0;
          Lit (Nat 5);
        ];
      equal_int ~expected:0 (depth st);
      List.iter
        (fun index ->
          raises ~expected:"unbound variable"
            ~matches:(function
              | Internal "unbound variable" -> true | _ -> false)
            (fun () ->
              ignore (Eval.eval st env (apply [ Var index; Var 79; Var 0 ]))))
        [ 80; 100; -1 ]);
  it "should keep captured operand syntax scoped to its original binding"
    (fun () ->
      let st = create () in
      let binder = explicit "_" in
      let id = add st "capture" set (function_ ()) in
      install st id (Bind (Body (Lam (binder, Var 1))));
      let fn = Eval.eval st [] (Lam (binder, Lam (binder, Var 1))) in
      let operand = { env = []; body = Lit (Nat 7) } in
      Eval.with_operand_capture st ~quotation:id ~return:None (fun () ->
          match Eval.apply_with_operand st fn (VLit (Nat 7)) operand with
          | VLam (_, caller) -> (
              assert_eq ~expected:(Some operand)
                (Eval.captured_binding st caller.env);
              match Eval.apply_global st id caller.env with
              | VLam (_, callee) ->
                  assert_eq ~expected:None (Eval.captured_binding st callee.env)
              | _ -> fail "expected the global to return a closure")
          | _ -> fail "expected the continuation to return a closure"));
  it "should preserve the full call spine when a binder prefix gets stuck"
    (fun () ->
      let trial mode =
        let st = create ~eval_mode:mode ~max_depth:1 ~max_steps:0 () in
        let id = add st "choose" set (function_ ()) in
        let meta = fresh_meta st in
        let split =
          Split_literal { slot = 1; cases = [::]; fallback = Body (Var 0) }
        in
        install st id (Bind (Bind (Bind (Bind split))));
        let call args =
          List.fold_left
            (fun head argument -> App (head, argument))
            (Def id) args
        in
        let a, b, c = (Lit (Nat 2), Meta meta, Lit (Nat 5)) in
        let prefix =
          [ EApp (VLit (Nat 5)); EApp (VFlex (meta, [])); EApp (VLit (Nat 2)) ]
        in
        assert_eq
          ~expected:(VDef (id, prefix))
          (Eval.eval st [] (call [ a; b; c ]));
        assert_eq
          ~expected:
            (VBlocked
               (id, EApp (VLit (Nat 11)) :: EApp (VLit (Nat 7)) :: prefix, meta))
          (Eval.eval st [] (call [ a; b; c; Lit (Nat 7); Lit (Nat 11) ]));
        equal_int ~expected:0 (depth st);
        equal_int ~expected:0 (remaining_steps st)
      in
      List.iter trial [ Reference; Cached; Native; Projection ]);
  it "should charge the case body and apply surplus inside the call depth"
    (fun () ->
      let binder = explicit "_" in
      let trial mode max_depth steps =
        let st = create ~eval_mode:mode ~max_depth ~max_steps:steps () in
        let id = add st "first" set (function_ ()) in
        install st id (Bind (Bind (Bind (Body (Lam (binder, Var 3))))));
        let term =
          List.fold_left
            (fun head n -> App (head, Lit (Nat n)))
            (Def id) [ 2; 3; 5; 7 ]
        in
        let result = Eval.eval st [] term in
        equal_int ~expected:0 (depth st);
        equal_int ~expected:0 (remaining_steps st);
        result
      in
      List.iter
        (fun mode ->
          assert_eq ~expected:(VLit (Nat 2)) (trial mode 2 1);
          exhausts_steps (fun () -> ignore (trial mode 1 0));
          raises ~expected:"surplus argument depth"
            ~matches:(function Resource_exhausted Depth -> true | _ -> false)
            (fun () -> ignore (trial mode 1 1)))
        [ Reference; Cached; Native; Projection ]);
  it "should evaluate the rightmost operand before entering a case tree"
    (fun () ->
      let st = create ~max_depth:0 ~max_steps:0 () in
      let id = add st "first" set (function_ ()) in
      install st id (Bind (Bind (Body (Var 1))));
      let bad = App (Lit (Nat 0), Lit (Nat 1)) in
      raises ~expected:"right operand failure"
        ~matches:(function
          | Internal "applied a value that is not a function" -> true
          | _ -> false)
        (fun () -> ignore (Eval.eval st [] (App (App (Def id, Var 2), bad)))));
  it "should reduce only simultaneous predecessor tail calls" (fun () ->
      let run eval_mode =
        let st = create ~eval_mode ~max_steps:1000 ~max_depth:20 () in
        let nat, zero, suc, _ = naturals st in
        bind_naturals st ~zero ~suc;
        let fn = add st "distance" set (function_ ()) in
        let split slot terminal next =
          Split
            {
              slot;
              data = nat;
              index_refinements = None;
              branches =
                [: Some (0, Body terminal); Some (1, Bound (Var 0, next)) :];
            }
        in
        let define first second left right =
          let body = Body (App (App (Def fn, Var first), Var second)) in
          install st fn (Bind (Bind (split 1 left (split 0 right body))))
        in
        let call st m n =
          Eval.eval st [] (App (App (Def fn, Lit (Nat m)), Lit (Nat n)))
        in
        define 0 2 (Var 1) (Var 2);
        List.iter
          (fun (m, n, d) -> assert_eq ~expected:(VLit (Nat d)) (call st m n))
          [
            (0, 3, 3);
            (5, 0, 5);
            (40000, 40000, 0);
            (40000, 40005, 5);
            (50000, 40000, 10000);
          ];
        equal_int ~expected:0 (depth st);
        let limited = fork st ~fuel:1 in
        raises ~expected:"terminal reduction budget"
          ~matches:(function Resource_exhausted Steps -> true | _ -> false)
          (fun () -> ignore (call limited 40000 40000));
        define 0 0 (Var 1) (Var 2);
        assert_eq ~expected:(VLit (Nat 0)) (call st 2 6);
        define 2 0 (Var 1) (Lit (Nat 99));
        assert_eq ~expected:(VLit (Nat 5)) (call st 1 6);
        define 0 2 (Lam (explicit "x", Var 0)) (Lam (explicit "x", Var 3));
        let apply m n =
          Eval.apply_global st fn [ VLit (Nat m); VLit (Nat n); VLit (Nat 7) ]
        in
        assert_eq ~expected:(VLit (Nat 7)) (apply 40000 40000);
        assert_eq ~expected:(VLit (Nat 3)) (apply 40000 40003)
      in
      List.iter run [ Reference; Cached; Projection; Native ]);
  it "should ensure that case trees dispatch on constructors" (fun () ->
      let st = create () in
      let _, zero, suc, plus = naturals st in
      require
        (normal st
           (App (App (Def plus, numeral zero suc 2), numeral zero suc 3))
        = numeral zero suc 5)
        "two plus three is not five";
      (* A function applied to too few arguments waits for the rest. *)
      match Eval.eval st [] (App (Def plus, numeral zero suc 1)) with
      | VDef (id, [ EApp _ ]) -> equal_int ~expected:plus id
      | _ -> fail "a partial application did not wait");
  it "should track new bindings and constructor fields through nested splits"
    (fun () ->
      let st = create ~max_steps:1024 () in
      let nat, zero, suc, _ = naturals st in
      bind_naturals st ~zero ~suc;
      let nat_type = Def nat in
      let nested =
        add st "nested" (Pi (explicit "n", nat_type, nat_type)) (function_ ())
      in
      let split slot branches =
        Split { slot; data = nat; branches; index_refinements = None }
      in
      let compare_predecessor =
        split 2 [: Some (0, Body (Lit (Nat 11))); Some (1, Body (Var 0)) :]
      in
      install st nested
        (Bind
           (Bound
              ( App (Con suc, Var 0),
                split 1 [: None; Some (1, compare_predecessor) :] )));
      let at n = normal st (App (Def nested, Lit (Nat n))) in
      assert_eq ~expected:(Lit (Nat 11)) (at 0);
      assert_eq ~expected:(Lit (Nat 0)) (at 1);
      assert_eq ~expected:(Lit (Nat 6)) (at 7));
  it "should ensure that a match on a variable is stuck for good" (fun () ->
      let st = create () in
      let _, zero, suc, plus = naturals st in
      let variable = VRigid (0, []) in
      (match
         Eval.eval st [ variable ] (App (App (Def plus, Var 0), Con zero))
       with
      | VBlocked (id, _, blocker) ->
          equal_int ~expected:plus id;
          equal_int ~expected:rigid blocker
      | _ -> fail "a match on a variable reduced");
      match
        Eval.eval st [ variable ]
          (App (App (Def plus, numeral zero suc 1), Var 0))
      with
      | VCon (constructor, [ VRigid (0, []) ]) ->
          equal_int ~expected:suc constructor
      | _ -> fail "a match on a constructor did not reduce");
  it "should ensure that a match on a metavariable resumes" (fun () ->
      let st = create () in
      let _, zero, suc, plus = naturals st in
      let meta = fresh_meta st in
      let blocked =
        Eval.eval st [] (App (App (Def plus, Meta meta), Con zero))
      in
      (match blocked with
      | VBlocked (_, _, blocker) -> equal_int ~expected:meta blocker
      | _ -> fail "a match on a metavariable was not blocked");
      require
        (Eval.force st blocked == blocked)
        "an unsolved blocker was retried";
      st.metas.(meta).solution <- Some (Eval.eval st [] (numeral zero suc 1));
      require
        (Eval.quote st 0 blocked = numeral zero suc 1)
        "the match did not resume after the solution");
  it "should ensure that an undefined function blocks until it is defined"
    (fun () ->
      let st = create () in
      let nat, zero, _, _ = naturals st in
      let later =
        add st "later" (Pi (explicit "n", Def nat, Def nat)) (function_ ())
      in
      let waiting = Eval.eval st [] (App (Def later, Con zero)) in
      (match waiting with
      | VBlocked (_, _, blocker) ->
          equal_int ~expected:(undefined later) blocker;
          require (is_undefined blocker)
            "the blocker is not an undefined function";
          equal_int ~expected:later (undefined_function blocker)
      | _ -> fail "an undefined function reduced");
      install st later (Bind (Body (Var 0)));
      require
        (Eval.quote st 0 waiting = Con zero)
        "the definition was not picked up");
  it "should charge for resuming both forms of blocked evaluation" (fun () ->
      let resume_definition steps =
        let st = create ~max_steps:steps () in
        let later = add st "later" set (function_ ()) in
        let waiting = Eval.eval st [] (Def later) in
        install st later (Body set);
        Eval.force st waiting
      in
      let resume_match steps =
        let st = create ~max_steps:steps () in
        let nat, _, _, _ = naturals st in
        let match_ =
          add st "match" (Pi (explicit "n", Def nat, Def nat)) (function_ ())
        in
        install st match_
          (Bind
             (Split_literal
                {
                  slot = 0;
                  cases = [: (Nat 0, Body (Lit (Nat 1))) :];
                  fallback = Body (Lit (Nat 2));
                }));
        let input = fresh_meta st in
        let waiting = Eval.eval st [] (App (Def match_, Meta input)) in
        st.metas.(input).solution <- Some (VLit (Nat 0));
        Eval.force st waiting
      in
      exhausts_steps (fun () -> ignore (resume_definition 1));
      exhausts_steps (fun () -> ignore (resume_match 2));
      assert_eq ~expected:(VSort (VUniverse zero_level)) (resume_definition 2);
      assert_eq ~expected:(VLit (Nat 1)) (resume_match 3));
  (* Repeating a match before its blocker is resolved returns the same value. *)
  it "should ensure that a match waits for the function it is stuck on"
    (fun () ->
      let st = create ~max_steps:1000 () in
      let nat, zero, _, plus = naturals st in
      let later =
        add st "later" (Pi (explicit "n", Def nat, Def nat)) (function_ ())
      in
      let stuck =
        Eval.eval st []
          (App (App (Def plus, App (Def later, Con zero)), Con zero))
      in
      (match stuck with
      | VBlocked (id, _, blocker) ->
          equal_int ~expected:plus id;
          (* The blocker names the undefined function, not the stuck one. *)
          equal_int ~expected:later (undefined_function blocker)
      | _ -> fail "the outer match was not blocked");
      let before = remaining_steps st in
      require (Eval.force st stuck == stuck) "a stuck match was rebuilt";
      equal_int ~expected:before (remaining_steps st);
      (* Nested deeper, the wait is still for the same function. *)
      let nested =
        Eval.eval st []
          (App
             ( App
                 ( Def plus,
                   App (App (Def plus, App (Def later, Con zero)), Con zero) ),
               Con zero ))
      in
      require
        (Eval.force st nested == nested)
        "a nested stuck match was rebuilt";
      install st later (Bind (Body (Var 0)));
      require (Eval.quote st 0 stuck = Con zero) "the match did not resume";
      require
        (Eval.quote st 0 nested = Con zero)
        "the nested match did not resume";
      (* Resuming costs steps, so even a retry is bounded work. *)
      require (remaining_steps st < before) "resuming was free");
  it "should ensure that literals are the canonical naturals" (fun () ->
      let st = create () in
      let _, zero, suc, plus = naturals st in
      bind_naturals st ~zero ~suc;
      require
        (normal st (numeral zero suc 3) = Lit (Nat 3))
        "constructors did not fold";
      require
        (normal st (App (App (Def plus, Lit (Nat 2)), numeral zero suc 3))
        = Lit (Nat 5))
        "the clauses do not compute on literals";
      (match (global st plus).definition with
      | Function fn -> fn.builtin <- Some Nat_plus
      | _ -> fail "not a function");
      require
        (normal st
           (App (App (Def plus, Lit (Nat 1_000_000)), Lit (Nat 1_000_000)))
        = Lit (Nat 2_000_000))
        "the literal fast path disagrees";
      let largest =
        natural_result (Wide.of_digits ~radix:16 (String.make 32 'f'))
      in
      raises ~expected:"literal overflow"
        ~matches:(function Resource_exhausted Literal -> true | _ -> false)
        (fun () ->
          ignore
            (Eval.eval st [] (App (App (Def plus, Lit largest), Lit (Nat 1))))));
  it "should expose one successor of an open literal sum on demand" (fun () ->
      let st = create ~max_depth:16 ~max_steps:256 () in
      let _, zero, suc, plus = naturals st in
      bind_naturals st ~zero ~suc;
      (match (global st plus).definition with
      | Function fn -> fn.builtin <- Some Nat_plus
      | _ -> fail "not a function");
      let sum n = App (App (Def plus, Lit (Nat n)), Var 0) in
      let term = sum 1_000_000_000 in
      let value = Eval.eval st [ VRigid (0, []) ] term in
      assert_eq ~expected:term (Eval.quote st 1 value);
      (match Eval.force st value with
      | VCon (head, [ tail ]) ->
          equal_int ~expected:suc head;
          assert_eq ~expected:(sum 999_999_999) (Eval.quote st 1 tail)
      | _ -> fail "the leading successor did not reduce");
      assert_eq ~expected:(VLit (Nat 1_000_000_007))
        (Eval.eval st [ VLit (Nat 7) ] (Eval.quote st 1 value));
      st.fuel <- 0;
      raises ~expected:"successor step"
        ~matches:(function Resource_exhausted Steps -> true | _ -> false)
        (fun () -> ignore (Eval.force st value)));
  it "should keep right-recursive addition blocked on its open argument"
    (fun () ->
      let st = create ~max_depth:16 ~max_steps:256 () in
      let nat, zero, suc, plus = naturals st in
      bind_naturals st ~zero ~suc;
      (match (global st plus).definition with
      | Function fn -> fn.builtin <- Some Nat_plus
      | _ -> fail "not a function");
      let recursive = App (App (Def plus, Var 2), Var 0) in
      install st plus
        (Bind
           (Bind
              (Split
                 {
                   slot = 1;
                   data = nat;
                   index_refinements = None;
                   branches =
                     [:
                       Some (0, Body (Var 1));
                       Some (1, Body (App (Con suc, recursive)));
                     :];
                 })));
      let term = App (App (Def plus, Lit (Nat 1_000_000_000)), Var 0) in
      match Eval.force st (Eval.eval st [ VRigid (0, []) ] term) with
      | VBlocked (head, _, blocker) ->
          equal_int ~expected:plus head;
          equal_int ~expected:rigid blocker
      | _ -> fail "exposed a successor on the wrong argument");
  it "should convert words exactly and keep the low 64 bits of a Nat" (fun () ->
      let st = create () in
      let from_nat =
        add st "fromNat" set (Primitive (Word_operation Word_from_nat))
      in
      let to_nat =
        add st "toNat" set (Primitive (Word_operation Word_to_nat))
      in
      List.iter
        (fun (number, high, low) ->
          let word = Lit (Word { high; low }) in
          assert_eq ~expected:word
            (normal st (App (Def from_nat, Lit (Nat number))));
          assert_eq ~expected:(Lit (Nat number))
            (normal st (App (Def to_nat, word))))
        [
          (0, 0, 0);
          (0xffff_ffff, 0, 0xffff_ffff);
          (0x1_0000_0000, 1, 0);
          (max_int, max_int lsr 32, 0xffff_ffff);
        ];
      let word = Lit (Word { high = (max_int lsr 32) + 1; low = 0 }) in
      let wide = normal st (App (Def to_nat, word)) in
      assert_eq ~expected:(Lit (natural_add (Nat max_int) (Nat 1))) wide;
      assert_eq ~expected:word (normal st (App (Def from_nat, wide))));
  it "should retry a float primitive blocked on its second operand" (fun () ->
      let st = create () in
      let plus = add st "plus" set (Primitive (Float_operation Float_add)) in
      let id = fresh_meta st in
      let half = Lit (Float 0.5) in
      let stuck = Eval.eval st [] (App (App (Def plus, half), Meta id)) in
      (match stuck with
      | VBlocked (_, _, blocker) -> equal_int ~expected:id blocker
      | _ -> fail "expected a blocked sum");
      st.metas.(id).solution <- Some (VLit (Float 0.25));
      assert_eq ~expected:(VLit (Float 0.75)) (Eval.force st stuck));
  it "should retry word conversion when its input metavariable is solved"
    (fun () ->
      let st = create () in
      let convert =
        add st "fromNat" set (Primitive (Word_operation Word_from_nat))
      in
      let id = fresh_meta st in
      let stuck = Eval.eval st [] (App (Def convert, Meta id)) in
      assert_eq
        ~expected:(VBlocked (convert, [ EApp (VFlex (id, [])) ], id))
        stuck;
      st.metas.(id).solution <- Some (VLit (Nat 42));
      assert_eq
        ~expected:(VLit (Word { high = 0; low = 42 }))
        (Eval.force st stuck));
  it "should resume equality erasure after a nested endpoint meta is solved"
    (fun () ->
      let st = create () in
      let _, refl, suc, _ = naturals st in
      let erase = add st "erase" set (Primitive (Erase_equality refl)) in
      let meta = fresh_meta st in
      let endpoint field = VCon (suc, [ field ]) in
      let left = endpoint (VFlex (meta, [])) in
      let right = endpoint (VLit (Nat 42)) in
      let ignored = VDef (erased, []) in
      let partial =
        List.fold_left (Eval.apply st)
          (VDef (erase, []))
          [ ignored; ignored; left; right ]
      in
      let stuck = Eval.apply st partial ignored in
      (match stuck with
      | VBlocked (id, _, blocker) ->
          equal_int ~expected:erase id;
          equal_int ~expected:meta blocker
      | _ -> fail "the endpoint meta did not block erasure");
      st.metas.(meta).solution <- Some (VLit (Nat 42));
      assert_eq ~expected:(VCon (refl, [])) (Eval.force st stuck));
  it "should charge the equality erasure comparison for nested endpoints"
    (fun () ->
      let st = create ~max_steps:1 () in
      let erase = add st "erase" set (Primitive (Erase_equality erased)) in
      let ignored = VDef (erased, []) in
      let endpoint field = VCon (erased, [ VLit (Nat field) ]) in
      let partial =
        List.fold_left (Eval.apply st)
          (VDef (erase, []))
          [ ignored; ignored; endpoint 1; endpoint 2 ]
      in
      raises ~expected:"step budget"
        ~matches:(function Resource_exhausted Steps -> true | _ -> false)
        (fun () -> ignore (Eval.apply st partial ignored)));
  it "should wait for reflexivity before reducing conversion injectivity"
    (fun () ->
      let st = create () in
      let _, refl, other, _ = naturals st in
      List.iter
        (fun (conversion, input) ->
          let injective =
            add st "injective" set
              (Primitive (Conversion_injective (conversion, refl)))
          in
          let partial =
            Eval.apply st (Eval.apply st (VDef (injective, [])) input) input
          in
          let spine proof = [ EApp proof; EApp input; EApp input ] in
          let refl = VCon (refl, []) in
          assert_eq ~expected:refl (Eval.apply st partial refl);
          List.iter
            (fun proof ->
              assert_eq
                ~expected:(VBlocked (injective, spine proof, rigid))
                (Eval.apply st partial proof))
            [ VRigid (0, []); VCon (other, []) ];
          let id = fresh_meta st in
          let proof = VFlex (id, []) in
          let stuck = Eval.apply st partial proof in
          assert_eq ~expected:(VBlocked (injective, spine proof, id)) stuck;
          st.metas.(id).solution <- Some refl;
          assert_eq ~expected:refl (Eval.force st stuck))
        [
          (Word_to_nat_injective, VLit (Word { high = 1; low = 0 }));
          (Char_to_nat_injective, VLit (Character 0x10ffff));
          (String_to_list_injective, VLit (Term.text "λ"));
          (String_from_list_injective, VCon (other, []));
        ]);
  it "should reduce natural subtraction and multiplication on literals"
    (fun () ->
      let st = create () in
      let nat, _, _, _ = naturals st in
      let binary builtin =
        builtin_function st ~operand:(Def nat) ~result:(Def nat) ~arity:2
          builtin Unreachable
      in
      let minus = binary Nat_minus in
      assert_eq ~expected:(Lit (Nat 2)) (normal st (minus [ 5; 3 ]));
      assert_eq ~expected:(Lit (Nat 0)) (normal st (minus [ 3; 5 ]));
      let times = binary Nat_times in
      assert_eq ~expected:(Lit (Nat 15)) (normal st (times [ 5; 3 ]));
      assert_eq ~expected:(Lit (Nat 0)) (normal st (times [ 0; max_int ]));
      assert_eq
        ~expected:(Lit (natural_add (Nat max_int) (Nat max_int)))
        (normal st (times [ max_int; 2 ])));
  it "should use registered Boolean constructors for natural comparisons"
    (fun () ->
      let st = create () in
      let nat, _, _, _ = naturals st in
      let bool, true_, false_ = booleans st in
      let comparison builtin =
        builtin_function st ~operand:(Def nat) ~result:(Def bool) ~arity:2
          builtin (Body (Con true_))
      in
      let equal = comparison Nat_equal in
      let less = comparison Nat_less in
      assert_eq ~expected:(Con true_) (normal st (equal [ 2; 3 ]));
      bind_boolean st ~value:true true_;
      assert_eq ~expected:(Con true_) (normal st (equal [ 2; 3 ]));
      bind_boolean st ~value:false false_;
      assert_eq ~expected:(Con true_) (normal st (equal [ 2; 2 ]));
      assert_eq ~expected:(Con false_) (normal st (equal [ 2; 3 ]));
      assert_eq ~expected:(Con true_) (normal st (less [ 2; 3 ]));
      assert_eq ~expected:(Con false_) (normal st (less [ 2; 2 ])));
  it "should reduce division and modulo on both sides of the counter boundary"
    (fun () ->
      let st = create () in
      let nat, _, _, _ = naturals st in
      let helper builtin =
        builtin_function st ~operand:(Def nat) ~result:(Def nat) ~arity:4
          builtin Unreachable
      in
      let div = helper Nat_div_helper in
      let modulo = helper Nat_mod_helper in
      assert_eq ~expected:(Lit (Nat 5)) (normal st (div [ 5; 2; 1; 2 ]));
      assert_eq ~expected:(Lit (Nat 5)) (normal st (div [ 5; 2; 2; 2 ]));
      assert_eq ~expected:(Lit (Nat 6)) (normal st (div [ 5; 2; 3; 2 ]));
      assert_eq ~expected:(Lit (Nat 7)) (normal st (div [ 5; 2; 8; 2 ]));
      assert_eq ~expected:(Lit (Nat 6)) (normal st (modulo [ 5; 2; 1; 2 ]));
      assert_eq ~expected:(Lit (Nat 7)) (normal st (modulo [ 5; 2; 2; 2 ]));
      assert_eq ~expected:(Lit (Nat 0)) (normal st (modulo [ 5; 2; 3; 2 ]));
      assert_eq ~expected:(Lit (Nat 2)) (normal st (modulo [ 5; 2; 8; 2 ]));
      assert_eq ~expected:(Lit (Nat 5)) (normal st (div [ 5; max_int; 2; 2 ]));
      assert_eq ~expected:(Lit (Nat 6))
        (normal st (div [ 5; max_int - 1; 2; 0 ]));
      assert_eq
        ~expected:(Lit (natural_add (Nat max_int) (Nat 1)))
        (normal st (div [ max_int; 2; 3; 2 ]));
      assert_eq
        ~expected:(Lit (natural_add (Nat max_int) (Nat 2)))
        (normal st (modulo [ max_int; 2; 2; 2 ])));
  it "should ensure that an eta record split never blocks" (fun () ->
      let st = create () in
      let pair = add st "Pair" set (datatype ~record:true ~eta:true ()) in
      let field_type = set in
      let mk =
        add st "_,_"
          (Pi (explicit "a", field_type, Pi (explicit "b", field_type, Def pair)))
          (Constructor
             {
               datatype = pair;
               ordinal = 0;
               parameters = 0;
               fields = 2;
               index_fields = None;
             })
      in
      let fst =
        add st "fst" (Pi (explicit "p", Def pair, field_type)) (function_ ())
      in
      let snd =
        add st "snd" (Pi (explicit "p", Def pair, field_type)) (function_ ())
      in
      install st fst (Bind (Body (Proj (Var 0, 0, fst))));
      install st snd (Bind (Body (Proj (Var 0, 1, snd))));
      complete st pair [| mk |] [| fst; snd |];
      let values = App (App (Con mk, Def pair), Def level_type) in
      assert_eq ~expected:(Def pair) (normal st (App (Def fst, values)));
      assert_eq ~expected:(Def level_type) (normal st (App (Def snd, values)));
      let swap =
        add st "swap" (Pi (explicit "p", Def pair, Def pair)) (function_ ())
      in
      (* swap (a , b) = b , a *)
      install st swap
        (Bind
           (Split
              {
                slot = 0;
                data = pair;
                index_refinements = None;
                branches =
                  [: Some (2, Body (App (App (Con mk, Var 0), Var 1))) :];
              }));
      let variable = VRigid (0, []) in
      (match Eval.eval st [ variable ] (App (Def swap, Var 0)) with
      | VCon
          ( constructor,
            [ VRigid (0, [ EProj (0, _) ]); VRigid (0, [ EProj (1, _) ]) ] ) ->
          equal_int ~expected:mk constructor
      | _ -> fail "a split on a variable of an eta record did not project");
      (* An irrelevant field holds the one erased value, so nothing is projected
     for it. *)
      (match (global st pair).definition with
      | Datatype info -> info.irrelevant <- [| false; true |]
      | _ -> fail "not a datatype");
      match Eval.eval st [ variable ] (App (Def swap, Var 0)) with
      | VCon (_, [ VRigid (0, [ EProj (0, _) ]); VDef (value, []) ]) ->
          equal_int ~expected:erased value
      | _ -> fail "an irrelevant field was projected");
  it "should ensure that levels evaluate to maxima" (fun () ->
      let st = create () in
      let a = VRigid (0, []) in
      let b = VRigid (1, []) in
      let quote = Eval.quote st 2 in
      let ( ||| ) = Eval.level_maximum st in
      let suc = Eval.level_successor st in
      require (quote (a ||| a) = Var 1) "⊔ is not idempotent";
      require (quote (zero_level ||| a) = Var 1) "lzero is not neutral";
      require (quote (a ||| suc a) = quote (suc a)) "a smaller offset survived";
      require
        (quote (suc (a ||| b)) = quote (suc a ||| suc b))
        "suc does not distribute";
      require
        (quote (suc (suc zero_level))
        = App (Def level_suc, App (Def level_suc, Def level_zero)))
        "a closed level is not a numeral";
      let max = App (App (Def level_max, Var 1), App (Def level_suc, Var 0)) in
      require
        (Eval.quote st 2 (Eval.eval st [ b; a ] max) = max)
        "a normal maximum changed");
  it "should quote level maxima in order with only meaningful components"
    (fun () ->
      let st = create () in
      let a = VRigid (0, []) and b = VRigid (1, []) in
      let zero = Def level_zero in
      let suc level = App (Def level_suc, level) in
      let maximum left right = App (App (Def level_max, left), right) in
      let quote constant atoms = Eval.quote st 2 (VLevel (constant, atoms)) in
      assert_eq ~expected:zero (quote 0 []);
      assert_eq ~expected:(suc (suc zero)) (quote 2 []);
      assert_eq ~expected:(suc (Var 1)) (quote 0 [ (a, 1) ]);
      assert_eq
        ~expected:(maximum (suc (Var 1)) (Var 0))
        (quote 0 [ (a, 1); (b, 0) ]);
      assert_eq
        ~expected:(maximum (maximum (suc (suc zero)) (suc (Var 1))) (Var 0))
        (quote 2 [ (a, 1); (b, 0) ]));
  it "should share an independent maximum and merge repeated atoms" (fun () ->
      let st = create () in
      let a = VRigid (0, []) and b = VRigid (1, []) and c = VRigid (2, []) in
      let ( ||| ) = Eval.level_maximum st in
      let suc = Eval.level_successor st in
      let tail = b ||| c in
      (match (a ||| tail, tail) with
      | VLevel (0, _ :: rest), VLevel (0, atoms) -> assert (rest == atoms)
      | _ -> fail "expected a maximum of distinct variables");
      let same_a = VRigid (0, []) in
      assert (
        Eval.quote st 3 (a ||| (b ||| suc same_a))
        = Eval.quote st 3 (suc a ||| b)));
  it "should charge level comparison when atom identity does not settle it"
    (fun () ->
      let st = create ~max_steps:0 () in
      let atom () = VRigid (Sys.opaque_identity 0, []) in
      let a = atom () and b = atom () in
      assert_eq ~expected:a (Eval.level_maximum st a a);
      exhausts_steps (fun () -> ignore (Eval.level_maximum st a b));
      let st = create ~max_steps:2 () in
      assert_eq ~expected:a (Eval.level_maximum st a b));
  it "should wait for strict inputs and retain subsequent applications"
    (fun () ->
      let st = create () in
      let nat, zero, _, _ = naturals st in
      let force = add st "primForce" set (Primitive (Strict Force)) in
      let identity = Lam (explicit "n", Var 0) in
      let neutral = strict_call force (Var 0) identity in
      let rigid_value = VRigid (0, []) in
      let stuck = Eval.eval st [ rigid_value ] neutral in
      (match stuck with
      | VBlocked (_, _, blocker) -> equal_int ~expected:rigid blocker
      | _ -> fail "strict application reduced on a neutral input");
      require (Eval.quote st 1 stuck = neutral) "a stuck application changed";
      let meta = fresh_meta st in
      let waiting = Eval.eval st [] (strict_call force (Meta meta) identity) in
      (match waiting with
      | VBlocked (_, _, blocker) -> equal_int ~expected:meta blocker
      | _ -> fail "strict application did not remember its blocker");
      let before = remaining_steps st in
      require
        (Eval.force st waiting == waiting)
        "the unresolved input was retried";
      equal_int ~expected:before (remaining_steps st);
      st.metas.(meta).solution <- Some (VCon (zero, []));
      require
        (Eval.quote st 0 waiting = Con zero)
        "the solved input did not resume";
      let opaque = add st "opaque" (Def nat) Axiom in
      (match Eval.eval st [] (strict_call force (Def opaque) identity) with
      | VBlocked (_, _, blocker) -> equal_int ~expected:rigid blocker
      | _ -> fail "strict application reduced on an opaque input");
      require
        (Eval.quote st 0
           (Eval.eval st [] (strict_call force (Def nat) identity))
        = Def nat)
        "a datatype head did not reduce";
      let constant = Lam (explicit "x", Lam (explicit "y", Var 1)) in
      let overapplied = App (strict_call force (Con zero) constant, Def nat) in
      require
        (Eval.quote st 0 (Eval.eval st [] overapplied) = Con zero)
        "strict application discarded a later argument";
      let lemma =
        add st "primForceLemma" set (Primitive (Strict (Force_lemma zero)))
      in
      require
        (Eval.quote st 0
           (Eval.eval st [] (strict_call lemma (Con zero) identity))
        = Con zero)
        "the lemma did not use its stored constructor";
      let st = create ~max_steps:0 () in
      let force = add st "primForce" set (Primitive (Strict Force)) in
      raises ~expected:"step budget"
        ~matches:(function Resource_exhausted Steps -> true | _ -> false)
        (fun () -> ignore (Eval.eval st [] (strict_call force set identity))));
  it "should classify characters at the ASCII and Latin-1 boundaries" (fun () ->
      let st = create () in
      let _, true_, false_ = booleans st in
      bind_boolean st ~value:true true_;
      bind_boolean st ~value:false false_;
      let check property name ~yes ~no =
        let primitive = text_primitive st name (Char_property property) in
        let expect constructor scalar =
          assert_eq ~expected:(Con constructor)
            (normal st (App (primitive, Lit (Character scalar))))
        in
        List.iter (expect true_) yes;
        List.iter (expect false_) no
      in
      check Digit "primIsDigit" ~yes:[ 0x30; 0x39 ] ~no:[ 0x2f; 0x3a; 0x661 ];
      check Hex_digit "primIsHexDigit"
        ~yes:[ 0x30; 0x39; 0x41; 0x46; 0x61; 0x66 ]
        ~no:[ 0x2f; 0x3a; 0x40; 0x47; 0x60; 0x67; 0x661 ];
      check Ascii "primIsAscii" ~yes:[ 0x7f ] ~no:[ 0x80 ];
      check Latin1 "primIsLatin1" ~yes:[ 0xff ] ~no:[ 0x100 ]);
  it "should count strict evaluation against the depth budget" (fun () ->
      let run max_depth =
        let st = create ~max_depth () in
        let nat, zero, _, _ = naturals st in
        let lemma =
          add st "primForceLemma" set (Primitive (Strict (Force_lemma zero)))
        in
        Eval.eval st []
          (strict_call lemma (Con zero) (Lam (explicit "n", Def nat)))
      in
      raises ~expected:"depth budget"
        ~matches:(function Resource_exhausted Depth -> true | _ -> false)
        (fun () -> ignore (run 0));
      match run 1 with
      | VCon (_, []) -> ()
      | _ -> fail "the strict lemma did not run within its depth budget");
  it "should wrap natural character codes and replace surrogates" (fun () ->
      let st = create () in
      let char = text_primitive st "primNatToChar" Nat_to_char in
      List.iter
        (fun (code, scalar) ->
          assert_eq ~expected:(Lit (Character scalar))
            (normal st (App (char, Lit (Nat code)))))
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
      let st = create () in
      let show = text_primitive st "primShowChar" Show_char in
      List.iter
        (fun (scalar, quoted) ->
          assert_eq
            ~expected:(Lit (text quoted))
            (normal st (App (show, Lit (Character scalar)))))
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
      let st = create () in
      let show = text_primitive st "primShowString" Show_string in
      List.iter
        (fun (bytes, start, quoted) ->
          assert_eq
            ~expected:(Lit (text quoted))
            (normal st (App (show, Lit (Text (bytes, start))))))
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
        let st = create ~max_steps:steps () in
        let show = text_primitive st "primShowString" Show_string in
        normal st (App (show, Lit (text "\t")))
      in
      raises ~expected:"step budget"
        ~matches:(function Resource_exhausted Steps -> true | _ -> false)
        (fun () -> ignore (show 4));
      assert_eq ~expected:(Lit (text "\"\\t\"")) (show 5));
  it "should convert a string suffix to ordered Unicode scalars and back"
    (fun () ->
      let st = create () in
      let nil = add st "nil" set Axiom and cons = add st "cons" set Axiom in
      let to_list =
        text_primitive st "primStringToList" (String_to_list { nil; cons })
      in
      let from_list =
        text_primitive st "primStringFromList" (String_from_list { nil; cons })
      in
      let suffix = "a\u{0080}\u{0800}\u{10000}z" in
      let characters =
        List.fold_right
          (fun scalar tail ->
            App (App (Con cons, Lit (Character scalar)), tail))
          [ 0x61; 0x80; 0x0800; 0x10000; 0x7a ]
          (Con nil)
      in
      assert_eq ~expected:(Con nil) (normal st (App (to_list, Lit (text ""))));
      assert_eq ~expected:characters
        (normal st (App (to_list, Lit (Text ("xx" ^ suffix, 2)))));
      assert_eq
        ~expected:(Lit (text suffix))
        (normal st (App (from_list, characters))));
  it "should concatenate and compare strings using only their visible bytes"
    (fun () ->
      let st = create () in
      let _, true_, false_ = booleans st in
      bind_boolean st ~value:true true_;
      bind_boolean st ~value:false false_;
      let append = text_primitive st "primStringAppend" String_append in
      let equal = text_primitive st "primStringEquality" String_equal in
      let call primitive left right =
        normal st (App (App (primitive, Lit left), Lit right))
      in
      let left = Text ("xx猫", 2) and right = Text ("y😀", 1) in
      assert_eq ~expected:(Lit (text "猫😀")) (call append left right);
      assert_eq ~expected:(Lit (text "猫😀")) (call append (text "猫") (text "😀"));
      assert_eq ~expected:(Con true_) (call equal left (Text ("z猫", 1)));
      assert_eq ~expected:(Con false_) (call equal left (text "犬"));
      assert_eq ~expected:(Con false_) (call equal left (text "猫x"));
      let bytes = "x猫" in
      assert_eq ~expected:(Con true_)
        (call equal (Text (bytes, 1)) (Text (bytes, 1)));
      assert_eq ~expected:(Con false_)
        (call equal (Text (bytes, 0)) (Text (bytes, 1))));
  it "should charge append for copied bytes and equality for inspected bytes"
    (fun () ->
      let call ~steps operation left right =
        let st = create ~max_steps:steps () in
        let _, true_, false_ = booleans st in
        bind_boolean st ~value:true true_;
        bind_boolean st ~value:false false_;
        let primitive = text_primitive st "string operation" operation in
        (true_, normal st (App (App (primitive, Lit left), Lit right)))
      in
      let append ~steps left right =
        snd (call ~steps String_append left right)
      in
      let cat = text "猫" and tail = Text ("xc", 1) in
      assert_eq ~expected:(Lit (text "c猫")) (append ~steps:5 tail cat);
      assert_eq ~expected:(Lit (text "猫c")) (append ~steps:5 cat tail);
      exhausts_steps (fun () -> ignore (append ~steps:4 tail cat));
      assert_eq ~expected:(Lit tail) (append ~steps:1 (text "") tail);
      assert_eq ~expected:(Lit tail) (append ~steps:1 tail (text ""));
      let same_suffix = Text ("x猫", 1) in
      let true_, actual = call ~steps:1 String_equal same_suffix same_suffix in
      assert_eq ~expected:(Con true_) actual;
      let separate = Text ("yz猫", 2) in
      let true_, actual = call ~steps:4 String_equal same_suffix separate in
      assert_eq ~expected:(Con true_) actual;
      exhausts_steps (fun () ->
          ignore (call ~steps:3 String_equal same_suffix separate)));
  it "should show positive and negative integers at the machine limit"
    (fun () ->
      let st = create () in
      let nat, _, _, _ = naturals st in
      let int = add st "Int" set (datatype ()) in
      let constructor name ordinal =
        add st name
          (Pi (explicit "n", Def nat, Def int))
          (Constructor
             {
               datatype = int;
               ordinal;
               parameters = 0;
               fields = 1;
               index_fields = None;
             })
      in
      let positive = constructor "pos" 0
      and negative = constructor "negsuc" 1 in
      complete st int [| positive; negative |] [||];
      let show =
        text_primitive st "primShowInteger" (Show_int { positive; negative })
      in
      let call constructor magnitude =
        App (show, App (Con constructor, magnitude))
      in
      List.iter
        (fun (constructor, magnitude, expected) ->
          assert_eq
            ~expected:(Lit (text expected))
            (normal st (call constructor (Lit (Nat magnitude)))))
        [
          (positive, 0, "0");
          (positive, max_int, string_of_int max_int);
          (negative, 0, "-1");
          (negative, 2, "-3");
          (negative, max_int, string_of_int min_int);
        ];
      let meta = fresh_meta st in
      let awaiting = Eval.eval st [] (call negative (Meta meta)) in
      (match awaiting with
      | VBlocked (_, _, blocker) -> equal_int ~expected:meta blocker
      | _ -> fail "the integer did not wait for its magnitude");
      st.metas.(meta).solution <- Some (VLit (Nat 3));
      assert_eq ~expected:(VLit (text "-4")) (Eval.force st awaiting));
  it "should dispatch text literal cases by their visible length and bytes"
    (fun () ->
      let st = create () in
      let nat, _, _, _ = naturals st in
      let string = add st "String" set (Primitive (Text_type String_type)) in
      let match_ =
        add st "classify"
          (Pi (explicit "input", Def string, Def nat))
          (function_ ())
      in
      let branch n = Body (Lit (Nat n)) in
      install st match_
        (Bind
           (Split_literal
              {
                slot = 0;
                cases =
                  [:
                    (text "z", branch 1);
                    (text "aa", branch 2);
                    (text "猫", branch 3);
                  :];
                fallback = branch 0;
              }));
      List.iter
        (fun (literal, expected) ->
          assert_eq ~expected:(Lit (Nat expected))
            (normal st (App (Def match_, Lit literal))))
        [
          (text "", 0);
          (Text ("x猫z", 4), 1);
          (Text ("preaa", 3), 2);
          (text "ab", 0);
          (Text ("xx猫", 2), 3);
          (text "犬", 0);
          (text "猫a", 0);
        ]);
  it "should find every present natural literal case at every table size"
    (fun () ->
      (* Conformance with `table-complete` and `search-sound` in eval.agda:
         each present literal selects its own branch and each absent one
         falls back, for tables whose search takes every midpoint shape. *)
      for size = 0 to 17 do
        let st = create () in
        let nat, _, _, _ = naturals st in
        let match_ =
          add st "classify" (Pi (explicit "n", Def nat, Def nat)) (function_ ())
        in
        install st match_
          (Bind
             (Split_literal
                {
                  slot = 0;
                  cases =
                    Iarray.of_list
                      (List.init size (fun index ->
                           (Nat (2 * index), Body (Lit (Nat (index + 1))))));
                  fallback = Body (Lit (Nat 0));
                }));
        for literal = 0 to (2 * size) + 1 do
          let expected =
            if literal mod 2 = 0 && literal < 2 * size then (literal / 2) + 1
            else 0
          in
          assert_eq ~expected:(Lit (Nat expected))
            (normal st (App (Def match_, Lit (Nat literal))))
        done
      done);
  it "should charge text pattern matching at the long comparison boundary"
    (fun () ->
      let run ~steps ~input ~pattern =
        let st = create ~max_steps:steps () in
        let nat, _, _, _ = naturals st in
        let string = add st "String" set (Primitive (Text_type String_type)) in
        let match_ =
          add st "matches"
            (Pi (explicit "input", Def string, Def nat))
            (function_ ())
        in
        install st match_
          (Bind
             (Split_literal
                {
                  slot = 0;
                  cases = [: (pattern, Body (Lit (Nat 1))) :];
                  fallback = Body (Lit (Nat 0));
                }));
        normal st (App (Def match_, Lit input))
      in
      let sample prefix count =
        Text (prefix ^ String.make count 'a', String.length prefix)
      in
      let same ~steps count =
        run ~steps ~input:(sample "left" count) ~pattern:(sample "r" count)
      in
      let exhaust count steps =
        raises ~expected:"step budget"
          ~matches:(function Resource_exhausted Steps -> true | _ -> false)
          (fun () -> ignore (same ~steps count))
      in
      assert_eq ~expected:(Lit (Nat 1)) (same ~steps:2 63);
      assert_eq ~expected:(Lit (Nat 1)) (same ~steps:3 64);
      assert_eq ~expected:(Lit (Nat 1)) (same ~steps:4 128);
      exhaust 64 2;
      exhaust 128 3;
      assert_eq ~expected:(Lit (Nat 0))
        (run ~steps:2 ~input:(sample "left" 64) ~pattern:(sample "r" 65)));
  it
    "should dispatch the last of many literal cases within a logarithmic budget"
    (fun () ->
      let st = create ~max_steps:9 () in
      let nat, _, _, _ = naturals st in
      let match_ =
        add st "lookup" (Pi (explicit "n", Def nat, Def nat)) (function_ ())
      in
      let cases =
        Iarray.init 256 (fun n -> (Nat n, Body (Lit (Nat (n + 1)))))
      in
      install st match_
        (Bind (Split_literal { slot = 0; cases; fallback = Body (Lit (Nat 0)) }));
      assert_eq ~expected:(Lit (Nat 256))
        (normal st (App (Def match_, Lit (Nat 255)))));
  it "should expose a rigid list tail beyond an unknown character" (fun () ->
      let st = create () in
      let nil = add st "nil" set Axiom and cons = add st "cons" set Axiom in
      let from_list =
        add st "primStringFromList" set
          (Primitive (Text_operation (String_from_list { nil; cons })))
      in
      let head = fresh_meta st in
      let prepend tail = VCon (cons, [ tail; VFlex (head, []) ]) in
      let check expected tail =
        let input = prepend (prepend tail) in
        assert_eq
          ~expected:(VBlocked (from_list, [ EApp input ], expected))
          (Eval.apply st (VDef (from_list, [])) input)
      in
      let pending = add st "pending" set (function_ ()) in
      check rigid (VRigid (0, []));
      check rigid (VBlocked (pending, [], rigid));
      check head (VBlocked (pending, [], undefined pending));
      check head (VFlex (fresh_meta st, []));
      check head (VCon (nil, []));
      let rec repeat n xs = if n = 0 then xs else repeat (n - 1) (prepend xs) in
      st.fuel <- 10;
      exhausts_steps (fun () -> check rigid (repeat 16 (VRigid (0, [])))));
  it "should retry list-to-string conversion after a blocked tail or head"
    (fun () ->
      let st = create () in
      let nil = add st "nil" set Axiom and cons = add st "cons" set Axiom in
      let from_list =
        add st "primStringFromList" set
          (Primitive (Text_operation (String_from_list { nil; cons })))
      in
      let head = fresh_meta st and tail = fresh_meta st in
      let input = App (App (Con cons, Meta head), Meta tail) in
      let blocked = Eval.eval st [] (App (Def from_list, input)) in
      let blocker = function VBlocked (_, _, meta) -> meta | _ -> -1 in
      equal_int ~expected:head (blocker blocked);
      st.metas.(head).solution <- Some (VLit (Character 0x1f600));
      let blocked = Eval.force st blocked in
      equal_int ~expected:tail (blocker blocked);
      st.metas.(tail).solution <- Some (VCon (nil, []));
      assert_eq ~expected:(VLit (text "😀")) (Eval.force st blocked));
  it "should charge for constructing the character list" (fun () ->
      let run steps =
        let st = create ~max_steps:steps () in
        let nil = add st "nil" set Axiom and cons = add st "cons" set Axiom in
        let to_list =
          text_primitive st "primStringToList" (String_to_list { nil; cons })
        in
        let expected = App (App (Con cons, Lit (Character 0x41)), Con nil) in
        assert_eq ~expected (normal st (App (to_list, Lit (text "A"))))
      in
      exhausts_steps (fun () -> run 17);
      run 18);
  it "should charge for decoding a list into a string" (fun () ->
      let run steps =
        let st = create ~max_steps:steps () in
        let nil = add st "nil" set Axiom and cons = add st "cons" set Axiom in
        let from_list =
          text_primitive st "primStringFromList"
            (String_from_list { nil; cons })
        in
        let input = App (App (Con cons, Lit (Character 0x1f600)), Con nil) in
        normal st (App (from_list, input))
      in
      exhausts_steps (fun () -> ignore (run 6));
      assert_eq ~expected:(Lit (text "😀")) (run 7));
  it "should share string tails until half the backing bytes are consumed"
    (fun () ->
      let st = create () in
      let nothing = add st "nothing" set Axiom in
      let just = add st "just" set Axiom and pair = add st "pair" set Axiom in
      let split =
        add st "primStringUncons" set
          (Primitive (Text_operation (String_uncons { nothing; just; pair })))
      in
      let input = "a猫bcdef" in
      let next value =
        match Eval.apply st (VDef (split, [])) value with
        | VCon (outer, [ VCon (inner, [ tail; _ ]) ])
          when outer = just && inner = pair ->
            tail
        | _ -> fail "expected a character and a suffix"
      in
      let tail = next (VLit (text input)) in
      (match tail with
      | VLit (Text (bytes, start)) ->
          require (bytes == input) "the suffix did not share the backing bytes";
          equal_int ~expected:1 start
      | _ -> fail "expected a string literal");
      let short = next (next tail) in
      assert_eq ~expected:(VLit (text "cdef")) short;
      assert_eq ~expected:(VLit (text "b")) (next (VLit (text "ab"))));
  it "should ensure that evaluation is bounded" (fun () ->
      let st = create ~max_steps:3 () in
      let _, zero, suc, plus = naturals st in
      raises ~expected:"step budget"
        ~matches:(function Resource_exhausted Steps -> true | _ -> false)
        (fun () ->
          ignore
            (Eval.eval st []
               (App (App (Def plus, numeral zero suc 50), Con zero))));
      let st = create ~max_depth:8 () in
      let _, zero, suc, plus = naturals st in
      raises ~expected:"depth budget"
        ~matches:(function Resource_exhausted Depth -> true | _ -> false)
        (fun () ->
          ignore
            (Eval.eval st []
               (App (App (Def plus, numeral zero suc 50), Con zero)))));
  it "should count nested quotation against the depth budget" (fun () ->
      let identity = Lam (explicit "x", Var 0) in
      let run limit =
        let st = create ~max_depth:limit () in
        let quoted = normal st identity in
        assert_eq ~expected:identity quoted;
        equal_int ~expected:0 (depth st)
      in
      raises ~expected:"depth budget"
        ~matches:(function Resource_exhausted Depth -> true | _ -> false)
        (fun () -> run 1);
      run 2);
  it "should reduce rewritten nullary constructors during quotation" (fun () ->
      let st = create ~max_depth:8 () in
      let _, source, target = booleans st in
      let saved = Eval.eval st [] (Con source) in
      let rule =
        add_rewrite_rule st
          {
            proof = erased;
            head = source;
            uninvertible = true;
            patterns = [];
            arity = 0;
            variables = 0;
            rhs = Con target;
          }
      in
      assert_eq ~expected:(Con source) (Eval.quote st 0 saved);
      activate_rewrite_rules st [ rule ];
      assert_eq ~expected:(VCon (target, [])) (Eval.force st saved);
      assert_eq ~expected:(Con target) (Eval.quote st 0 saved);
      let head = add st "neutral" set Axiom in
      let nested = VDef (head, [ EApp saved; EApp (VCon (target, [])) ]) in
      assert_eq
        ~expected:(App (App (Def head, Con target), Con target))
        (Eval.quote st 0 nested);
      let loop =
        add_rewrite_rule st { (rewrite_rule st rule) with rhs = Con source }
      in
      activate_rewrite_rules st [ loop ];
      raises ~expected:"depth budget"
        ~matches:(function Resource_exhausted Depth -> true | _ -> false)
        (fun () -> ignore (Eval.quote st 0 saved)));
  it "should reuse a repeated binary operand only within its application"
    (fun () ->
      let st = create () in
      let fn = add st "binary" set Axiom in
      let arg = App (Def fn, Var 0) in
      let check point arg' shared =
        let result =
          Eval.eval st [ VLit (Nat point) ] (App (App (Def fn, arg), arg'))
        in
        match result with
        | VDef (id, [ EApp last; EApp first ]) ->
            equal_int ~expected:fn id;
            assert_eq ~expected:shared (first == last);
            assert_eq ~expected:(VDef (fn, [ EApp (VLit (Nat point)) ])) first;
            assert_eq ~expected:(Eval.eval st [ VLit (Nat point) ] arg') last
        | _ -> fail "missing operands"
      in
      check 3 arg true;
      check 7 arg true;
      check 7 (App (Def fn, Lit (Nat 9))) false;
      Eval.with_operand_capture st ~quotation:erased ~return:None (fun () ->
          check 7 arg false);
      let _, source, target = booleans st in
      let rule =
        add_rewrite_rule st
          {
            proof = erased;
            head = source;
            uninvertible = true;
            patterns = [];
            arity = 0;
            variables = 0;
            rhs = Con target;
          }
      in
      activate_rewrite_rules st [ rule ];
      check 7 arg false);
  it "should finish colliding negative reads before visiting another branch"
    (fun () ->
      let st = create () in
      let fn = add st "binary" set Axiom in
      st.faces <- { st.faces with path = fn };
      let rec grow n child =
        if n = 0 then child
        else grow (n - 1) (VDef (fn, [ EApp child; EApp child ]))
      in
      let shared = grow 18 (VRigid (0, [])) in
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
      | App (App (_, a), b) -> require (a == b) "lost the shared subtree"
      | _ -> fail "missing applications");
      let hole = fresh_meta st in
      let both = VDef (fn, [ EApp shared; EApp (VFlex (hole, [])) ]) in
      assert_eq ~expected:true (Eval.readback_has_meta st 1 (( = ) hole) both);
      st.metas.(hole).solution <- Some (VLit (Nat 0));
      assert_eq ~expected:false (Eval.readback_has_meta st 1 (( = ) hole) both);
      equal_int ~expected:0 st.depth);
  it "should read a repeated value back once as a shared subterm" (fun () ->
      let st = create () in
      let pair = add st "pair" set Axiom in
      (* Each value holds its predecessor twice: the tree doubles per step,
         the graph grows by one node. The step's literal sets apart values
         whose shapes the structural hash would otherwise see as equal. *)
      let rec graph step =
        if step = 0 then VLit (Nat 0)
        else
          let inner = graph (step - 1) in
          VDef (pair, [ EApp inner; EApp inner; EApp (VLit (Nat step)) ])
      in
      let rec tree step =
        if step = 0 then Lit (Nat 0)
        else
          let inner = tree (step - 1) in
          App (App (App (Def pair, Lit (Nat step)), inner), inner)
      in
      assert_eq ~expected:(tree 14) (Eval.quote st 0 (graph 14));
      match Eval.quote st 0 (graph 48) with
      | App (App (_, left), right) ->
          require (left == right) "a repeated value was read back twice"
      | _ -> fail "expected an application of the pair");
  it "should share completed projected reads only within one binder level"
    (fun () ->
      let binder = explicit "i" in
      let rec graph n =
        if n = 0 then VRigid (0, [])
        else
          let child = graph (n - 1) in
          VDef (erased, [ EApp child; EApp child; EApp (VLit (Nat n)) ])
      in
      let value = graph 14 in
      let under = VLam (binder, { env = [ value ]; body = Var 1 }) in
      let input = VDef (erased, [ EApp under; EApp value; EApp value ]) in
      let expected = Eval.quote_line (create ()) 1 input in
      let shared = function
        | App (App (App (_, first), second), Lam (_, third)) ->
            require (first != third) "reused a quotation under another binder";
            first == second
        | _ -> fail "missing projected fields"
      in
      List.iter
        (fun eval_mode ->
          let st = create ~eval_mode () in
          let result = Eval.quote_line st 1 input in
          assert_eq ~expected result;
          assert_eq ~expected:true (shared result);
          equal_int ~expected:0 (depth st);
          let captured =
            Eval.with_operand_capture st ~quotation:erased ~return:None
              (fun () -> Eval.quote_line st 1 input)
          in
          require (not (shared captured)) "shared a captured operand")
        [ Reference; Projection; Cached; Native ];
      let limited = create ~eval_mode:Native ~max_depth:8 () in
      raises ~expected:"depth budget"
        ~matches:(function Resource_exhausted Depth -> true | _ -> false)
        (fun () -> ignore (Eval.quote_line limited 1 input)));
  it "should reuse rebuilt lambdas only with the same captures and code"
    (fun () ->
      let binder = explicit "i" and body = Var 1 in
      let rec graph n =
        if n = 0 then VRigid (0, [])
        else
          let child = graph (n - 1) in
          VDef (erased, [ EApp child; EApp child ])
      in
      let env = [ graph 14 ] in
      let close env = VLam (binder, { env; body }) in
      let first = close env and second = close (Sys.opaque_identity env) in
      require (first != second) "expected independent wrappers";
      let pair v = VDef (erased, [ EApp v; EApp first ]) in
      let shared = function
        | App (App (_, a), b) -> a == b
        | _ -> fail "missing lambda pair"
      in
      let st = create () in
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
      miss (close [ VRigid (1, []) ]);
      miss (VLam (explicit "j", { env; body }));
      miss (VLam (binder, { env; body = Var 0 }));
      st.faces <- { st.faces with path = 0 };
      let meta = fresh_meta st in
      let solution v = Eval.quote_full_solution st meta 1 (pair v) in
      (match solution second with
      | This term -> require (shared term) "duplicated a checked solution"
      | Null -> fail "missing solution");
      let blocked v =
        match solution (close [ v ]) with
        | Null -> ()
        | This _ -> fail "skipped a scope or occurrence check"
      in
      blocked (VFlex (meta, []));
      blocked (VRigid (2, []));
      equal_int ~expected:0 (depth st));
  it "should replace colliding recent reads without trusting their hash"
    (fun () ->
      let table = Eval.Recent.create () in
      Eval.Recent.start table;
      let values = Array.init (Eval.Recent.ways + 1) (fun i -> VLit (Nat i)) in
      Array.iteri
        (fun i value -> Eval.Recent.remember table 0 1 value (Var i))
        values;
      let found i level =
        match Eval.Recent.find table 0 level values.(i) with
        | This term ->
            assert_eq ~expected:(Var i) term;
            true
        | Null -> false
      in
      require (not (found 0 1)) "retained an evicted value";
      require (not (found 1 2)) "ignored the binder level";
      require (found 1 1 && found Eval.Recent.ways 1) "lost a recent value");
  it "should keep primary reads when a face quotation rotates its collisions"
    (fun () ->
      let open Eval.Quoted in
      let values =
        Array.init (max_probes + Eval.Recent.ways + 1) (fun i -> VRigid (i, []))
      in
      let fill faces =
        let table = create ~policy:(if faces then Faces else Primary) () in
        Array.iteri (fun i v -> add table ~hash:0 v 1 (Var i)) values;
        table
      in
      let ordinary = fill false and faces = fill true in
      let present table i =
        match find table ~hash:0 values.(i) 1 with
        | This term ->
            assert_eq ~expected:(Var i) term;
            true
        | Null -> false
      in
      let last = Array.length values - 1 in
      for i = 0 to max_probes - 1 do
        require (present ordinary i && present faces i) "lost a primary read"
      done;
      require (not (present ordinary last)) "rotated an ordinary read";
      require (not (present faces max_probes)) "kept an expired collision";
      require (present faces last) "dropped the most recent read";
      let miss v level =
        match find faces ~hash:0 v level with
        | Null -> ()
        | This _ -> fail "shared a different value or binder level"
      in
      miss values.(last) 2;
      miss (VRigid (last, [])) 1);
  it "should keep a quotation table's entries as it grows" (fun () ->
      let table = Eval.Quoted.create () in
      let count = 3 * Eval.Quoted.initial_capacity in
      let values = Array.init count (fun step -> VLit (Nat step)) in
      let terms = Array.init count (fun step -> Lit (Nat step)) in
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
      let copy = VLit (Nat 0) in
      match Eval.Quoted.find table ~hash:(hash copy) copy 0 with
      | This _ -> fail "a structurally equal value found an entry"
      | Null -> ());
  it "should read a chain deeper than the sharing threshold back whole"
    (fun () ->
      let st = create () in
      let pair = add st "pair" set Axiom in
      (* The table starts partway down the chain, so most levels are looked up
         in it, and a missed lookup reads the level back again. *)
      let depth = 6000 in
      let rec graph step inner =
        if step > depth then inner
        else
          graph (step + 1)
            (VDef (pair, [ EApp inner; EApp inner; EApp (VLit (Nat step)) ]))
      in
      let rec check step term =
        match term with
        | Lit (Nat 0) -> equal_int ~expected:0 step
        | App (App (App (Def head, Lit (Nat found)), left), _) ->
            require
              (head = pair && found = step)
              "a level of the chain was read back wrongly";
            check (step - 1) left
        | _ -> fail "expected an application of the pair"
      in
      check depth (Eval.quote st 0 (graph 1 (VLit (Nat 0)))));
  it "should charge list conversion only for the visible text suffix" (fun () ->
      let run steps =
        let st = create ~max_steps:steps () in
        let nil = add st "nil" set Axiom and cons = add st "cons" set Axiom in
        let to_list =
          text_primitive st "primStringToList" (String_to_list { nil; cons })
        in
        let expected = App (App (Con cons, Lit (Character 0x732b)), Con nil) in
        assert_eq ~expected (normal st (App (to_list, Lit (Text ("xx猫", 2)))))
      in
      exhausts_steps (fun () -> run 19);
      run 20);
  it "should charge for a compacted string suffix" (fun () ->
      let run steps =
        let st = create ~max_steps:steps () in
        let nothing = add st "nothing" set Axiom in
        let just = add st "just" set Axiom and pair = add st "pair" set Axiom in
        let split =
          text_primitive st "primStringUncons"
            (String_uncons { nothing; just; pair })
        in
        let expected =
          App
            ( Con just,
              App (App (Con pair, Lit (Character 0x62)), Lit (text "cd")) )
        in
        assert_eq ~expected (normal st (App (split, Lit (Text ("abcd", 1)))))
      in
      exhausts_steps (fun () -> run 2);
      run 3);
  it "should retry a binary text operation with either argument blocked"
    (fun () ->
      let st = create () in
      let append = text_primitive st "primStringAppend" String_append in
      let left = fresh_meta st and right = fresh_meta st in
      let input = App (App (append, Meta left), Meta right) in
      let blocker = function VBlocked (_, _, meta) -> meta | _ -> rigid in
      let delayed = Eval.eval st [] input in
      equal_int ~expected:left (blocker delayed);
      st.metas.(left).solution <- Some (VLit (text "左"));
      let delayed = Eval.force st delayed in
      equal_int ~expected:right (blocker delayed);
      st.metas.(right).solution <- Some (VLit (text "右"));
      assert_eq ~expected:(VLit (text "左右")) (Eval.force st delayed));
  it "should release the depth budget after a strict primitive returns"
    (fun () ->
      let st = create ~max_depth:1 () in
      let nat, zero, _, _ = naturals st in
      let lemma =
        add st "primForceLemma" set (Primitive (Strict (Force_lemma zero)))
      in
      let call = strict_call lemma (Con zero) (Lam (explicit "n", Def nat)) in
      let run () =
        assert_eq ~expected:(VCon (zero, [])) (Eval.eval st [] call)
      in
      run ();
      run ();
      equal_int ~expected:0 (depth st));
  it "should charge a maximum for comparing unlike universe atoms" (fun () ->
      let run steps =
        let st = create ~max_steps:steps () in
        let rigid = VRigid (0, []) and flex = VFlex (fresh_meta st, []) in
        assert_eq
          ~expected:(VLevel (0, [ (rigid, 0); (flex, 0) ]))
          (Eval.level_maximum st rigid flex)
      in
      exhausts_steps (fun () -> run 0);
      run 1);
  it "should quote the control characters using their canonical escapes"
    (fun () ->
      let st = create () in
      let show = text_primitive st "primShowChar" Show_char in
      List.iter
        (fun (scalar, spelling) ->
          assert_eq
            ~expected:(Lit (text spelling))
            (normal st (App (show, Lit (Character scalar)))))
        [
          (7, "'\\a'"); (8, "'\\b'"); (11, "'\\v'"); (12, "'\\f'"); (13, "'\\r'");
        ]);
  it "should preserve propositions and reuse checked constant definitions"
    (fun () ->
      let st = create () in
      let proposition =
        Sort (Proposition (App (Def level_suc, Def level_zero)))
      in
      assert_eq ~expected:proposition (normal st proposition);
      let constant = VLit (Nat 42) in
      let id =
        add st "constant" set
          (Function { tree = None; constant = Some constant; builtin = None })
      in
      assert_eq ~expected:constant (Eval.eval st [] (Def id)));
  it "should preserve partial primitive calls as neutral applications"
    (fun () ->
      let st = create () in
      let suffix = App (Def level_max, Def level_zero) in
      assert_eq ~expected:suffix (normal st suffix);
      let equality = text_primitive st "primStringEquality" String_equal in
      let partial = App (equality, Lit (text "x")) in
      assert_eq ~expected:partial (normal st partial));
  it "should fail explicitly when invalid eliminations reach the kernel"
    (fun () ->
      let st = create () in
      let literal = VLit (Nat 0) in
      let rejects expected action =
        raises ~expected
          ~matches:(function
            | Internal actual -> actual = expected | _ -> false)
          action
      in
      rejects "applied a value that is not a function" (fun () ->
          ignore (Eval.apply st literal literal));
      rejects "projected a value that is not a record" (fun () ->
          ignore (Eval.project st literal 0 erased));
      rejects "projection in an argument spine" (fun () ->
          ignore
            (Eval.apply st (VDef (level_suc, [ EProj (0, erased) ])) literal));
      let _, zero, _, _ = naturals st in
      rejects "constructor used as a definition" (fun () ->
          ignore (Eval.eval st [] (App (Def zero, Lit (Nat 0))))));
  it "should compare level atoms of any shape by their normal forms" (fun () ->
      let st = create () in
      let _, zero, _, _ = naturals st in
      let binder = explicit "x" in
      (* Without --level-universe, LevelUniv is Set; with it, the two
         differ. *)
      require
        (Eval.same_atom st (VSort VLevel_universe) set_zero)
        "LevelUniv is Set by default";
      st.level_universe <- true;
      (* Each value is built twice so that only normal forms can agree. *)
      let shapes =
        [
          (fun () -> VSort (VUniverse (VLevel (0, []))));
          (fun () -> VSort (VProposition (VLevel (1, []))));
          (fun () -> VSort (VOmega 2));
          (fun () -> VSort (VStrict (VLevel (0, []))));
          (fun () -> VSort (VStrict_omega 1));
          (fun () -> VSort (VProposition_omega 0));
          (fun () -> VSort VInterval_universe);
          (fun () -> VSort VLevel_universe);
          (fun () -> VLit (Nat 3));
          (fun () -> VCon (zero, []));
          (fun () ->
            VPi
              ( binder,
                VSort (VUniverse (VLevel (0, []))),
                { env = []; body = Var 0 } ));
          (fun () -> VLam (binder, { env = []; body = Var 0 }));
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
          let meta = fresh_meta st in
          let pending = VFlex (meta, []) in
          assert_eq ~expected:(Meta meta) (Eval.quote st 0 pending);
          st.metas.(meta).solution <- Some value;
          assert_eq ~expected:term (Eval.quote st 0 pending))
        [
          (VSort (VOmega 2), Sort (Omega 2));
          (VSort (VStrict_omega 1), Sort (Strict_omega 1));
          (VSort (VProposition_omega 0), Sort (Proposition_omega 0));
          (VSort VInterval_universe, Sort Interval_universe);
          (VSort VLevel_universe, Sort Level_universe);
          (VSort VSize_universe, Sort Size_universe);
        ]);
  let transport_fixture st =
    let interval = add st "I" set (Primitive Interval_type) in
    let zero = add st "i0" (Def interval) (Primitive Interval_zero) in
    let one = add st "i1" (Def interval) (Primitive Interval_one) in
    let min = add st "min" set (Primitive Interval_min) in
    let max = add st "max" set (Primitive Interval_max) in
    let endpoints = { zero; one; min; max } in
    let negation = add st "neg" set (Primitive (Interval_negation endpoints)) in
    let names = { interval; endpoints; negation } in
    let transp = add st "transp" set (Primitive (Kan (Transport, names))) in
    (names, transp)
  in
  it "should keep only in-scope family calls in a lossy signature" (fun () ->
      let st = create () in
      let id = add st "constant" set (function_ ()) in
      install st id (Bind (Body (Lit (Nat 4))));
      let call = VCall (id, [ EApp (VRigid (0, [])) ], VLit (Nat 4)) in
      let ordinary = Lit (Nat 4) in
      assert_eq ~expected:ordinary (Eval.quote_signature st 1 call);
      st.call_inference <- Lossy;
      assert_eq ~expected:(App (Def id, Var 0)) (Eval.quote_signature st 1 call);
      assert_eq ~expected:ordinary (Eval.quote st 1 call);
      assert_eq ~expected:ordinary (Eval.quote_signature st 0 call);
      equal_int ~expected:0 (depth st);
      let limited = fork st ~fuel:0 in
      raises ~expected:"signature quotation budget"
        ~matches:(function Resource_exhausted Steps -> true | _ -> false)
        (fun () -> ignore (Eval.quote_signature limited 1 call)));
  it "should share transported domains and codomains at their own binder levels"
    (fun () ->
      let check eval_mode =
        let st = create ~eval_mode () in
        let names, _ = transport_fixture st in
        (* Keep the transport neutral so both abstracted lines are observable. *)
        let observe = add st "observe" set Axiom in
        let rec graph n =
          if n = 0 then VRigid (0, [])
          else
            let child = graph (n - 1) in
            VDef (observe, [ EApp child; EApp child; EApp (VLit (Nat n)) ])
        in
        let value = graph 14 in
        let codomain = { env = [ value ]; body = Var 1 } in
        let identity = Eval.eval st [] (Lam (explicit "f", Var 0)) in
        let face = VDef (names.endpoints.zero, []) in
        let read st =
          Eval.transport_function st observe names 0 zero_level Unknown_levels
            face identity (`Fibrant value) codomain face
        in
        let line shared level = function
          | App (App (_, l), r) as body ->
              assert_eq ~expected:shared (l == r);
              assert_eq ~expected:(Eval.quote st level value) body
          | _ -> fail "missing repeated argument"
        in
        let check_lines shared = function
          | VDef (_, [ _; _; EApp (VLam (_, family)); _ ]) -> (
              match (family.env, family.body) with
              | ( [ VLam (_, { env = [ VLam (_, domain); _; _; _ ]; _ }) ],
                  App (Lam (_, body), _) ) ->
                  line shared 1 domain.body;
                  line shared 2 body
              | _ -> fail "missing transport filler")
          | _ -> fail "lost the transport"
        in
        check_lines true (read st);
        check_lines false
          (Eval.with_operand_capture st ~quotation:erased ~return:None
             (fun () -> read st));
        equal_int ~expected:0 (depth st)
      in
      List.iter check [ Reference; Cached; Projection; Native ]);
  it
    "should replay a transported function when forcing or projecting its result"
    (fun () ->
      let check pair eval_mode =
        let st = create ~eval_mode () in
        let names, transp = transport_fixture st in
        let record = add st "R" set (datatype ~record:true ()) in
        let field = add st "run" set Axiom in
        complete st record [||] [| field |];
        let binder = explicit "i" in
        let result = add st "Pair" set (datatype ~record:true ~eta:true ()) in
        let fst = add st "fst" set Axiom and snd = add st "snd" set Axiom in
        let mk =
          add st "mk" set
            (Constructor
               {
                 datatype = result;
                 ordinal = 0;
                 parameters = 0;
                 fields = 2;
                 index_fields = None;
               })
        in
        complete st result [| mk |] [| fst; snd |];
        let codomain = if pair then Def result else set in
        let domain =
          Pi
            ( binder,
              Def names.interval,
              Pi (binder, Def names.interval, codomain) )
        in
        let plan = Function_field { level = Def level_zero; domain } in
        (match (global st record).definition with
        | Datatype info -> info.transport_parameters <- [| plan |]
        | _ -> fail "missing record");
        let constant term = Eval.eval st [] (Lam (binder, term)) in
        let base = VRigid (0, [])
        and i = VRigid (1, [])
        and j = VRigid (2, []) in
        let args =
          [
            constant (Def level_zero);
            constant (Def record);
            VDef (names.endpoints.zero, []);
            base;
          ]
        in
        let moved = Eval.apply_global st transp args in
        let fn = Eval.project st moved 0 field in
        let before = remaining_steps st in
        let applied = Eval.apply st (Eval.apply st fn i) j in
        equal_int ~expected:0 (before - remaining_steps st);
        let suffix = [ EApp j; EApp i; EProj (0, field) ] in
        let spine = suffix @ spine_of args in
        assert_eq ~expected:(VField_transport (transp, spine)) applied;
        assert_eq
          ~expected:(Eval.quote st 3 (VDef (transp, spine)))
          (Eval.quote st 3 applied);
        equal_int ~expected:3 (Eval.rigid_bound st applied);
        let forced = Eval.force st applied in
        if not pair then assert_eq ~expected:(VRigid (0, suffix)) forced
        else
          List.iteri
            (fun index projection ->
              let expected = Eval.project st forced index projection in
              let before = remaining_steps st in
              let observed = Eval.project st applied index projection in
              equal_int ~expected:0 (before - remaining_steps st);
              assert_eq
                ~expected:
                  (VField_transport (transp, EProj (index, projection) :: spine))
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
        let wrap value = VDef (transp, EApp value :: List.tl (spine_of args)) in
        let rec chain n arg = if n = 0 then arg else chain (n - 1) (wrap arg) in
        let ready arg =
          Eval.constructor_argument st transp (EApp arg :: spine)
        in
        let pair_value = VCon (mk, [ i; j ]) in
        assert_eq ~expected:true (ready pair_value);
        assert_eq ~expected:true (ready (chain 8 pair_value));
        assert_eq ~expected:false (ready (chain 9 pair_value));
        assert_eq ~expected:false (ready (wrap (VFlex (fresh_meta st, []))));
        let exhausted = fork st ~fuel:0 in
        raises ~expected:"projection step limit"
          ~matches:(function Resource_exhausted Steps -> true | _ -> false)
          (fun () ->
            ignore
              (Eval.constructor_argument exhausted transp
                 (EApp (wrap pair_value) :: spine)));
        equal_int ~expected:0 (depth st)
      in
      List.iter
        (fun mode ->
          check false mode;
          check true mode)
        [ Reference; Cached; Projection; Native ]);
  it
    "should keep both projections if the field type or its level needs the \
     parent" (fun () ->
      let check eval_mode =
        let st = create ~eval_mode () in
        let names, transp = transport_fixture st in
        let record name n =
          add st name set (datatype ~record:true ~eta:true ~parameters:n ())
        in
        let outer = record "Outer" 0 and inner = record "Inner" 1 in
        let b = explicit "x" in
        let fst =
          add st "first" (Pi (b, Def outer, App (Def inner, Var 0))) Axiom
        in
        let snd = add st "second" set Axiom in
        let field id projection plan =
          complete st id [||] [| projection |];
          match (global st id).definition with
          | Datatype info -> info.transport_parameters <- [| plan |]
          | _ -> fail "missing record"
        in
        field outer fst Needs_filler;
        let const body = Eval.eval st [] (Lam (b, body)) in
        let base = VRigid (0, []) in
        let spine =
          [
            EProj (0, fst);
            EApp base;
            EApp (VDef (names.endpoints.zero, []));
            EApp (const (Def outer));
            EApp (const (Def level_zero));
          ]
        in
        let run level domain =
          field inner snd (Independent_field { level; domain });
          Eval.project st (VDef (transp, spine)) 0 snd
        in
        let expected = VDef (transp, EProj (0, snd) :: spine) in
        assert_eq ~expected (run (Var 1) set);
        assert_eq ~expected (run (Def level_zero) (Var 1));
        assert_eq
          ~expected:(VRigid (0, [ EProj (0, snd); EProj (0, fst) ]))
          (run (Def level_zero) set);
        equal_int ~expected:0 (depth st)
      in
      List.iter check [ Reference; Projection; Cached; Native ]);
  it
    "should leave path transport and composition under the eliminator until \
     conversion" (fun () ->
      let check eval_mode =
        let st = create ~eval_mode () in
        let names, transp = transport_fixture st in
        let path = add st "PathP" set Axiom in
        let path_elim = add st "apply" set (Primitive Path_apply) in
        let union =
          add st "por" set (Primitive (Partial_union names.endpoints))
        in
        let hcomp =
          add st "hcomp" set (Primitive (Kan (Homogeneous_composition, names)))
        in
        st.faces <-
          {
            st.faces with
            path;
            path_elim;
            union;
            hcomp;
            endpoints = names.endpoints;
          };
        let level = VLevel (0, []) in
        let constant v = VLam (explicit "i", { env = [ v ]; body = Var 1 }) in
        let family = constant (VRigid (0, [])) in
        let x = VRigid (1, []) and y = VRigid (2, []) in
        let line =
          constant (VDef (path, [ EApp y; EApp x; EApp family; EApp level ]))
        in
        let moved =
          Eval.apply_global st transp
            [
              constant level;
              line;
              VDef (names.endpoints.zero, []);
              VRigid (3, []);
            ]
        in
        let at = VRigid (4, []) in
        let field = add st "fst" set Axiom in
        let carrier = Eval.apply st line at in
        let composed =
          Eval.apply_global st hcomp
            [ level; carrier; VRigid (5, []); VRigid (6, []); VRigid (7, []) ]
        in
        let observe path point =
          Eval.apply_global st path_elim [ level; family; x; y; path; point ]
        in
        List.iter
          (fun path ->
            let before = remaining_steps st in
            let result = observe path at in
            equal_int ~expected:1 (before - remaining_steps st);
            let spine = spine_of [ level; family; x; y; path; at ] in
            assert_eq ~expected:(VDef (path_elim, spine)) result;
            let before = remaining_steps st in
            let projected = Eval.project st result 0 field in
            equal_int ~expected:0 (before - remaining_steps st);
            assert_eq
              ~expected:(VDef (path_elim, EProj (0, field) :: spine))
              projected;
            assert_eq ~expected:x
              (observe path (VDef (names.endpoints.zero, [])));
            assert_eq ~expected:y
              (observe path (VDef (names.endpoints.one, []))))
          [ moved; composed ];
        (* Demanding the interior still composes the walls and the base. *)
        (match Eval.apply st composed at with
        | VDef (op, [ EApp base; EApp (VLam _); _; EApp fibre; _ ]) ->
            equal_int ~expected:hcomp op;
            assert_eq ~expected:(VRigid (0, [])) fibre;
            assert_eq ~expected:(observe (VRigid (7, [])) at) base
        | _ -> fail "composition did not compute at the requested point");
        equal_int ~expected:0 (depth st)
      in
      List.iter check [ Reference; Cached; Native; Projection ]);
  let path_fixture st =
    let names, _ = transport_fixture st in
    let id = add st "apply" set (Primitive Path_apply) in
    st.faces <- { st.faces with path = id; endpoints = names.endpoints };
    let call l a x y p r =
      List.fold_left (fun f t -> App (f, t)) (Def id) [ l; a; x; y; p; r ]
    in
    (id, call, Def names.endpoints.zero, Def names.endpoints.one)
  in
  it "should skip a path point only when the family ignores it" (fun () ->
      let check eval_mode =
        let st = create ~eval_mode () in
        let path_elim, call, zero, _ = path_fixture st in
        st.faces <- { st.faces with path_elim };
        let b = explicit "x" in
        let left = Lit (Nat 41) and right = Lit (Nat 17) in
        let point = call set set left right (Lam (b, left)) zero in
        let run fn = Eval.eval st [ fn ] (App (Var 0, point)) in
        let constant = VLam (b, { env = [ VLit (Nat 13) ]; body = Var 1 }) in
        let meta = fresh_meta st in
        let pending = VFlex (meta, []) in
        let selected = VLit (Nat 41) in
        assert_eq ~expected:(VFlex (meta, [ EApp selected ])) (run pending);
        st.metas.(meta).solution <- Some constant;
        let before = remaining_steps st in
        assert_eq ~expected:(VLit (Nat 13)) (run pending);
        equal_int ~expected:0 (before - remaining_steps st);
        let dependent = Eval.eval st [] (Lam (b, Lam (b, Var 1))) in
        assert_eq ~expected:selected (Eval.apply st (run dependent) constant);
        let before = remaining_steps st in
        Eval.with_operand_capture st ~quotation:erased ~return:None (fun () ->
            assert_eq ~expected:(VLit (Nat 13)) (run constant));
        require (remaining_steps st < before) "lost operand evaluation";
        st.call_inference <- Lossy;
        let id = add st "family" set (function_ ()) in
        assert_eq
          ~expected:(VCall (id, [ EApp selected ], VLit (Nat 13)))
          (run (VCall (id, [], constant)));
        equal_int ~expected:0 (depth st)
      in
      List.iter check [ Reference; Projection; Cached; Native ]);
  it "should select the endpoint before building the path or its family"
    (fun () ->
      let check eval_mode =
        let st = create ~eval_mode () in
        let _, call, zero, one = path_fixture st in
        let delay = add st "delay" set (function_ ()) in
        install st delay (Bind (Body (Var 0)));
        let costly = App (Def delay, Lit (Nat 41)) in
        let run point left right =
          let before = remaining_steps st in
          let value =
            Eval.eval st [] (call costly costly left right costly point)
          in
          assert_eq ~expected:(VLit (Nat 13)) value;
          equal_int ~expected:0 (depth st);
          before - remaining_steps st
        in
        let selected = Lit (Nat 13) in
        equal_int ~expected:1 (run zero selected costly);
        equal_int ~expected:1 (run one costly selected);
        equal_int ~expected:5
          (Eval.with_operand_capture st ~quotation:erased ~return:None
             (fun () -> run zero selected costly));
        let rule =
          add_rewrite_rule st
            {
              proof = erased;
              head = delay;
              uninvertible = true;
              patterns = [ Rewrite_variable 0 ];
              arity = 1;
              variables = 1;
              rhs = Lit (Nat 5);
            }
        in
        activate_rewrite_rules st [ rule ];
        equal_int ~expected:5 (run one costly selected)
      in
      List.iter check [ Reference; Projection; Cached; Native ]);
  it
    "should use a path body at a neutral point and keep blocked inputs for \
     retry" (fun () ->
      let check eval_mode =
        let st = create ~eval_mode () in
        let id, call, zero, one = path_fixture st in
        let b = explicit "i" in
        let delay = add st "delay" set (function_ ()) in
        install st delay (Bind (Body (Var 0)));
        let costly = App (Def delay, Lit (Nat 19)) in
        let at p = call costly costly costly costly p (Var 0) in
        let env = [ VRigid (0, []) ] in
        let test path =
          let before = remaining_steps st in
          assert_eq ~expected:(List.hd env) (Eval.eval st env (at path));
          before - remaining_steps st
        in
        equal_int ~expected:1 (test (Lam (b, Var 0)));
        equal_int ~expected:2 (test (Def delay));
        let hole = fresh_meta st in
        let path = VRigid (0, []) in
        let term = call (Def level_zero) set zero one (Var 1) (Meta hole) in
        let blocked = Eval.eval st [ VRigid (1, []); path ] term in
        (match blocked with
        | VBlocked
            ( head,
              [ EApp (VFlex (meta, [])); EApp original; _; _; _; _ ],
              blocker )
          when head = id && meta = hole && blocker = hole && original == path ->
            ()
        | _ -> fail "lost path spine or blocker");
        assert_eq ~expected:term (Eval.quote st 2 blocked);
        st.metas.(hole).solution <- Some (Eval.eval st [] one);
        assert_eq ~expected:(Eval.eval st [] one) (Eval.force st blocked);
        st.metas.(hole).solution <- None;
        assert_eq ~expected:term (Eval.quote st 2 blocked);
        equal_int ~expected:0 (depth st)
      in
      List.iter check [ Reference; Projection; Cached; Native ]);
  it "should expose the constructor of a solved path to a split" (fun () ->
      let check eval_mode =
        let st = create ~eval_mode () in
        let _, call, zero, one = path_fixture st in
        let hole = fresh_meta st in
        let point = VRigid (0, []) in
        let term = call (Def level_zero) set zero one (Meta hole) (Var 0) in
        let blocked = Eval.eval st [ point ] term in
        let data = add st "D" set (datatype ()) in
        let line =
          add st "line" set
            (Constructor
               {
                 datatype = data;
                 ordinal = 0;
                 parameters = 0;
                 fields = 1;
                 index_fields = None;
               })
        in
        complete st data [| line |] [||];
        let payload = VLit (Nat 7) in
        st.metas.(hole).solution <- Some (VCon (line, [ payload ]));
        let actual = Eval.path_constructor st (Eval.force st blocked) in
        let endpoints =
          Eval.Line_faces (point, Eval.eval st [] zero, Eval.eval st [] one)
        in
        let expected = Some (line, [ point; payload ], endpoints) in
        assert_eq ~expected actual;
        (* A retained application can expose the constructor immediately,
           before the interval eliminator has ever blocked. *)
        let result = VCon (line, [ payload ]) in
        let wrapped = VCall (line, [ EApp payload ], result) in
        let apply = call (Def level_zero) set zero one (Var 1) (Var 0) in
        let interior = Eval.eval st [ point; wrapped ] apply in
        assert_eq ~expected (Eval.path_constructor st interior);
        st.metas.(hole).solution <- None;
        assert_eq ~expected:term (Eval.quote st 1 blocked)
      in
      List.iter check [ Reference; Projection; Cached; Native ]);
  it "should open a transport above the live levels of nested closures"
    (fun () ->
      let st = create ~eval_mode:Native () in
      let binder = explicit "i" in
      let env = [ VRigid (2, []); VRigid (17, []); VRigid (5, []) ] in
      let family body = VLam (binder, { env; body }) in
      let body =
        Pi (binder, Sort (Universe (Var 1)), Lam (binder, App (Var 5, Var 0)))
      in
      let line = family body in
      equal_int ~expected:18 (Eval.rigid_bound st line);
      List.iter
        (fun eval_mode ->
          let st = create ~eval_mode () in
          equal_int ~expected:6 (Eval.transport_bound st line);
          equal_int ~expected:18
            (Eval.with_operand_capture st ~quotation:erased ~return:None
               (fun () -> Eval.transport_bound st line)))
        [ Reference; Projection; Cached; Native ];
      equal_int ~expected:0 (Eval.transport_bound st (family (Var 0)));
      let use = App (Meta (fresh_meta st), Proj (Var 2, 0, 0)) in
      equal_int ~expected:18 (Eval.transport_bound st (family use));
      let levels =
        { binder with transport_levels = Open_levels (Var 1, Var 2) }
      in
      equal_int ~expected:18
        (Eval.transport_bound st (family (Pi (levels, set, set))));
      equal_int ~expected:18
        (Eval.transport_bound st
           (VPi (levels, Eval.eval st [] set, { env; body = Var 0 })));
      let tactic = { binder with tactic = Some (Var 2) } in
      equal_int ~expected:18
        (Eval.transport_bound st (family (Pi (tactic, set, set))));
      equal_int ~expected:18
        (Eval.transport_bound st
           (VPi (tactic, Eval.eval st [] set, { env; body = Var 0 })));
      let rec nest n term =
        if n = 0 then term else nest (n - 1) (Lam (binder, term))
      in
      equal_int ~expected:0 (Eval.transport_bound st (family (nest 63 (Var 0))));
      equal_int ~expected:18
        (Eval.transport_bound st (family (nest 64 (Var 0))));
      let long = List.init Sys.int_size (fun level -> VRigid (level, [])) in
      let distant = VLam (binder, { env = long; body = Var Sys.int_size }) in
      equal_int ~expected:Sys.int_size (Eval.transport_bound st distant);
      equal_int ~expected:0 (depth st));
  it "should keep a dependent function base neutral under universe transport"
    (fun () ->
      let st = create () in
      let names, transp = transport_fixture st in
      st.transp_proof <- true;
      let hcomp =
        add st "hcomp" set (Primitive (Kan (Homogeneous_composition, names)))
      in
      let a = add st "A" set Axiom in
      let b = add st "B" (Pi (explicit "_", Def a, set)) Axiom in
      let point = Var 0 in
      let face =
        App
          (App (Def names.endpoints.max, point), App (Def names.negation, point))
      in
      let constant body = Lam (explicit "i", body) in
      let applied id = List.fold_left (fun f x -> App (f, x)) (Def id) in
      let move codomain =
        let fn = Pi (explicit "x", Def a, codomain) in
        let value = add st "f" fn Axiom in
        let family =
          applied hcomp
            [
              App (Def level_suc, Def level_zero);
              set;
              face;
              constant (constant fn);
              fn;
            ]
        in
        Eval.eval st []
          (applied transp
             [
               constant (Def level_zero);
               constant family;
               Def names.endpoints.zero;
               Def value;
             ])
      in
      require
        (match move (App (Def b, Var 0)) with
        | VDef (id, _) -> id = transp
        | _ -> false)
        "the dependent transport must retain its shared family";
      require
        (match move (Def a) with VLam _ -> true | _ -> false)
        "a nondependent function should still transport");
  it "should resume constructor transport when the field type or base is solved"
    (fun () ->
      let st = create () in
      let names, transp = transport_fixture st in
      let zero = names.endpoints.zero in
      let data = add st "D" set (datatype ()) in
      let element = add st "d" (Def data) Axiom in
      let box =
        add st "Box" (Pi (explicit "A", set, set)) (datatype ~parameters:1 ())
      in
      let wrap =
        add st "wrap"
          (Pi (explicit "A", set, Pi (explicit "x", Var 0, App (Def box, Var 1))))
          (Constructor
             {
               datatype = box;
               ordinal = 0;
               parameters = 1;
               fields = 1;
               index_fields = None;
             })
      in
      complete st box [| wrap |] [||];
      let move type_ base =
        let constant body = Lam (explicit "i", body) in
        Eval.eval st []
          (List.fold_left
             (fun fn x -> App (fn, x))
             (Def transp)
             [
               constant (Def level_zero);
               constant (App (Def box, type_));
               Def zero;
               base;
             ])
      in
      let value = App (Con wrap, Def element) in
      let resume meta result solution =
        require
          (match result with
          | VBlocked (id, _, blocker) -> id = transp && blocker = meta
          | _ -> false)
          "transport must track its blocker";
        st.metas.(meta).solution <- Some (Eval.eval st [] solution);
        assert_eq ~expected:value (Eval.quote st 0 result)
      in
      let field = fresh_meta st in
      resume field (move (Meta field) value) (Def data);
      let base = fresh_meta st in
      resume base (move (Def data) (Meta base)) value);
  (* The Kan operations read the types of the heads in a function's domain.
     Each case here keeps a transport stuck, or opens a line whose
     environment holds every kind of value, and checks the result. *)
  it "should keep transp stuck where the sort of a domain is unknown" (fun () ->
      let st = create () in
      let names, transp = transport_fixture st in
      let { interval; endpoints = { zero; one; _ }; _ } = names in
      let data = add st "D" set (datatype ()) in
      let element = add st "d" (Def data) Axiom in
      let family = add st "F" (Pi (explicit "_", set, set)) Axiom in
      let path = add st "PathP.apply" set (Primitive Path_apply) in
      let helper =
        add st "f" set
          (Function { tree = None; constant = None; builtin = None })
      in
      let constant body = Lam (explicit "i", body) in
      let arrow domain codomain = Pi (explicit "_", domain, codomain) in
      let level = constant (Def level_zero) in
      let transport ?(env = []) line argument =
        Eval.eval st env
          (App
             ( App
                 ( App (App (App (Def transp, level), constant line), Def zero),
                   Def helper ),
               argument ))
      in
      let stuck ?env line =
        match transport ?env line (Def element) with
        | VDef (id, _) | VBlocked (id, _, _) -> id = transp
        | _ -> false
      in
      (* A line that is no lambda. *)
      require
        (match
           Eval.eval st
             [ VRigid (0, []) ]
             (App (App (App (App (Def transp, level), Var 0), Def zero), Var 0))
         with
        | VDef (id, _) -> id = transp
        | _ -> false)
        "a line that is no lambda is stuck";
      (* Domains whose sort agx cannot read. *)
      require (stuck (arrow (Def element) (Def data))) "a type of type D";
      require
        (stuck (arrow (App (Def data, Def data)) (Def data)))
        "a type applied beyond its telescope";
      require
        (stuck (arrow (App (Def helper, Def data)) (Def data)))
        "a stuck function";
      require
        (stuck
           (arrow
              (App
                 ( App
                     ( App
                         ( App
                             ( App (App (Def path, level), constant (Def data)),
                               Def element ),
                           Def element ),
                       Def element ),
                   Def zero ))
              (Def data)))
        "a path in D";
      require
        (stuck (arrow (App (Def path, level)) (Def data)))
        "a partial path application";
      (* Keep the point neutral so that path application cannot reduce to
         an endpoint before the domain's sort is checked. *)
      let along_path level family endpoint =
        let domain =
          List.fold_left
            (fun fn argument -> App (fn, argument))
            (Def path)
            [ level; constant family; endpoint; endpoint; Var 2; Var 1 ]
        in
        stuck ~env:[ VRigid (1, []); VRigid (0, []) ] (arrow domain (Def data))
      in
      let zero_level = Def level_zero in
      require
        (along_path zero_level (Def data) (Def element))
        "a path of elements";
      require
        (not (along_path (App (Def level_suc, zero_level)) set (Def data)))
        "a path of types";
      require
        (not (stuck (arrow (arrow (Def interval) set) (Def data))))
        "an interval-indexed family";
      require
        (stuck (arrow (arrow (Def data) (Var 1)) (Def data)))
        "a function into a variable";
      require
        (not
           (stuck
              (arrow
                 (arrow (arrow (Def data) (Def data)) (Def data))
                 (Def data))))
        "a function of functions is in a universe";
      require
        (not (stuck (arrow (App (Def family, Def data)) (Def data))))
        "an applied postulate is in a universe";
      st.level_universe <- true;
      require
        (stuck (arrow (Def level_type) (Def data)))
        "Level is outside Set under --level-universe";
      st.level_universe <- false;
      require
        (not (stuck (arrow (Def level_type) (Def data))))
        "Level is in Set otherwise";
      (* The fresh variable is above every rigid variable of the line's
         environment, whatever values hold them. *)
      let env =
        [
          VCon (element, [ VRigid (3, []) ]);
          VSort (VUniverse (VRigid (5, [])));
          VLevel (1, [ (VRigid (7, []), 0) ]);
          VRigid (2, [ EProj (0, element) ]);
        ]
      in
      require
        (not (stuck ~env (arrow (Def data) (Def data))))
        "a line with a rich environment still reduces";
      assert_eq ~expected:8
        (Eval.rigid_bound st (VLam (explicit "i", { env; body = Var 0 })));
      let rec shared n value =
        if n = 0 then value
        else shared (n - 1) (VCon (element, [ value; value ]))
      in
      let bounded = create ~max_steps:4096 () in
      assert_eq ~expected:24
        (Eval.rigid_bound bounded
           (VCon (element, [ shared 20 (VRigid (7, [])); VRigid (23, []) ])));
      (* [hcomp] at a function type whose domain sort is unknown. *)
      let hcomp =
        add st "hcomp" set (Primitive (Kan (Homogeneous_composition, names)))
      in
      require
        (match
           Eval.eval st []
             (App
                ( App
                    ( App
                        ( App
                            ( App
                                ( App (Def hcomp, Def level_zero),
                                  arrow (Def element) (Def data) ),
                              Def zero ),
                          Def element ),
                      Def element ),
                  Def element ))
         with
        | VDef (id, _) -> id = hcomp
        | _ -> false)
        "hcomp at a function of unknown domain is stuck";
      (* [comp] is the side at i1 on a total face, and otherwise the [hcomp]
         of forward transports. *)
      let comp =
        add st "comp" set
          (Primitive
             (Kan
                (Composition { transport = transp; composition = hcomp }, names)))
      in
      let compose face extra =
        Eval.eval st
          [ VRigid (0, []) ]
          (List.fold_left
             (fun fn argument -> App (fn, argument))
             (Def comp)
             ([
                level;
                constant (Def data);
                face;
                Lam (explicit "i", Lam (explicit "o", Def element));
                Var 0;
              ]
             @ extra))
      in
      assert_eq ~expected:(VDef (element, [])) (compose (Def one) []);
      (match compose (Def zero) [] with
      | VDef (id, [ EApp base; _; EApp face; _; _ ]) ->
          assert_eq ~expected:hcomp id;
          assert_eq ~expected:(VDef (zero, [])) face;
          (* The base [transp (λ _ → D) i0 x] is [x]. *)
          assert_eq ~expected:(VRigid (0, [])) base
      | _ -> failwith "comp should unfold to hcomp");
      (* Extra arguments apply the result, and a partial application stays
         as it is. *)
      require
        (match compose (Def one) [ Def element ] with
        | VDef (id, [ EApp _ ]) -> id = element
        | _ -> false)
        "the side is applied to the extra argument";
      (* A stuck union applied to a proof keeps the canonical proof. *)
      let union =
        add st "por" set (Primitive (Partial_union names.endpoints))
      in
      let unite extra =
        Eval.eval st
          [ VRigid (0, []) ]
          (List.fold_left
             (fun fn argument -> App (fn, argument))
             (Def union)
             ([
                Def level_zero; Var 0; Var 0; Def data; Def element; Def element;
              ]
             @ extra))
      in
      require
        (match unite [ Var 0 ] with
        | VDef (id, EApp proof :: _) -> id = union && proof = VDef (erased, [])
        | _ -> false)
        "the proof becomes the canonical one";
      require
        (match unite [] with VDef (id, _) -> id = union | _ -> false)
        "a union without a proof stays as it is";
      require
        (match
           Eval.eval st [] (App (App (Def comp, level), constant (Def data)))
         with
        | VDef (id, [ _; _ ]) -> id = comp
        | _ -> false)
        "a partial application of comp is stuck")
