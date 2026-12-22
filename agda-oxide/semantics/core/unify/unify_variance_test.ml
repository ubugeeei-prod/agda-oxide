let require, equal_int, raises, assert_eq =
  Test.(require, equal_int, raises, assert_eq)

let set, eval, variable = Unify_fixture_test.(set, eval, variable)

let selection, datatype_family, naturals, addition, pair =
  Unify_fixture_test.(selection, datatype_family, naturals, addition, pair)

let register it =
  it "should reuse branch analysis while checking each capture position"
    (fun () ->
      let check eval_mode =
        let st = Term.create ~eval_mode () in
        let nat, _, _ = naturals st in
        let n = Term.Def nat in
        let arrow result = Term.Pi (Term.explicit "x", n, result) in
        let define name tree =
          Unify_fixture_test.function_of st name (arrow (arrow (arrow n))) tree
        in
        let repeated slot fallback last =
          let cases =
            Iarray.init 32 (fun i ->
                (Term.Nat i, if i = 31 then last else fallback))
          in
          Term.Split_literal { slot; cases; fallback }
        in
        let result = Term.Body (Term.Var 1) in
        let branches =
          [:
            Some (0, repeated 1 result result); Some (1, Term.Body (Term.Var 2));
          :]
        in
        let split =
          Term.Split
            { slot = 2; data = nat; branches; index_refinements = None }
        in
        let branch =
          define "branch" (Term.Bind (Term.Bind (Term.Bind split)))
        in
        let call x y =
          Term.Body
            (Term.App (Term.App (Term.Def branch, Term.Var x), Term.Var y))
        in
        let verify expected last =
          let tree = Term.Bind (Term.Bind (repeated 1 (call 1 0) last)) in
          let owner = define "owner" tree in
          let before = st.fuel in
          equal_int ~expected (Unify.nonvariant_arguments st owner);
          require (before - st.fuel < 220) "reanalyzed every branch"
        in
        verify 1 (call 1 0);
        verify 0 (call 0 1)
      in
      List.iter check
        [ Term.Reference; Term.Cached; Term.Native; Term.Projection ]);
  it "should count shared applications under their own binders and slots"
    (fun () ->
      let check eval_mode =
        let st = Term.create ~eval_mode () in
        let x = Term.explicit "x" in
        let arrow a b = Term.Pi (x, a, b) in
        let fn = arrow set (arrow set set) in
        let join =
          Unify_fixture_test.function_of st "join" fn
            (Term.Bind (Term.Bind (Term.Body (arrow (Term.Var 1) (Term.Var 1)))))
        in
        let rec alternating depth a b =
          if depth = 0 then a
          else
            let node a b = Term.App (Term.App (Term.Def join, a), b) in
            alternating (depth - 1) (node a b) (node b a)
        in
        let tree = alternating 21 (Term.Var 0) (Term.Var 2) in
        let owner =
          Unify_fixture_test.function_of st "alternating" (arrow set fn)
            (Term.Bind (Term.Bind (Term.Bind (Term.Body tree))))
        in
        let before = st.fuel in
        equal_int ~expected:0b010 (Unify.nonvariant_arguments st owner);
        require (before - st.fuel < 80000) "evicted alternating applications";
        let previous = st.call_inference in
        st.call_inference <- Term.Lossy;
        let cost () =
          let before = st.fuel in
          equal_int ~expected:0b010 (Unify.nonvariant_arguments st owner);
          before - st.fuel
        in
        let cold () = require (cost () > 65536) "reused an unverified mask" in
        cold ();
        st.scope.completed_globals <- Term.global_count st;
        cold ();
        equal_int ~expected:1 (cost ());
        Term.withhold_definitions st;
        cold ();
        equal_int ~expected:1 (cost ());
        st.scope.reading_line <- true;
        cold ();
        st.scope.reading_line <- false;
        equal_int ~expected:1 (cost ());
        st.call_inference <- previous;
        let rec duplicate = function
          | 0 -> Term.Var 1
          | n ->
              let arg = duplicate (n - 1) in
              Term.App (Term.App (Term.Def join, arg), arg)
        in
        let shared = duplicate 14 in
        let mask name tree =
          let id =
            Unify_fixture_test.function_of st name (arrow set fn)
              (Term.Bind (Term.Bind (Term.Bind tree)))
          in
          let before = st.fuel in
          let result = Unify.nonvariant_arguments st id in
          require (before - st.fuel < 12000) "expanded shared applications";
          result
        in
        equal_int ~expected:0b001
          (mask "domain" (Term.Body (arrow shared shared)));
        equal_int ~expected:0b011
          (mask "binding" (Term.Bound (shared, Term.Body shared)));
        equal_int ~expected:0b101 (mask "single" (Term.Body shared))
      in
      List.iter check
        [ Term.Reference; Term.Cached; Term.Native; Term.Projection ]);
  it "should reuse only completed field groups until evidence is withdrawn"
    (fun () ->
      let st = Term.create () in
      let nat, _, _ = naturals st in
      let constructor, _, _ = pair st ~irrelevant:false in
      let record = (Term.constructor_info st constructor).Term.datatype in
      let arrow result = Term.Pi (Term.explicit "x", Term.Def nat, result) in
      let definition tree =
        Term.Function
          {
            tree = Some (Term.Bind (Term.Bind tree));
            constant = None;
            builtin = None;
          }
      in
      let define name result tree =
        let type_ = arrow (arrow (Term.Def result)) in
        Term.add_global st ~name ~type_ ~type_value:(eval st [] type_)
          (definition tree)
      in
      let same = Term.Body (Term.Var 0) in
      let cases = Iarray.init 80 (fun i -> (Term.Nat i, same)) in
      let split = Term.Split_literal { slot = 1; cases; fallback = same } in
      let first = define "first" nat split
      and second = define "second" nat same in
      let owner =
        define "owner" record
          (Term.Copattern { record; fields = [: first; second :] })
      in
      let check () =
        let before = st.fuel in
        equal_int ~expected:1 (Unify.nonvariant_arguments st owner);
        before - st.fuel
      in
      require (check () > 64) "missing cold walk";
      require (check () > 64) "reused an incomplete group";
      st.scope.completed_globals <- Term.global_count st;
      require (check () > 64) "published before completion";
      require (check () < 64) "did not reuse completed fields";
      Term.withhold_definitions st;
      (Term.global st second).definition <- definition (Term.Body (Term.Var 1));
      equal_int ~expected:0 (Unify.nonvariant_arguments st owner));
  it "should require a stable shared prefix across visible lazy fields"
    (fun () ->
      let st = Term.create () in
      let nat, _, _ = naturals st in
      let constructor, _, _ = pair st ~irrelevant:false in
      let record = (Term.constructor_info st constructor).Term.datatype in
      let arrow result = Term.Pi (Term.explicit "x", Term.Def nat, result) in
      let define name result body =
        let type_ = arrow (arrow result) in
        let tree = Option.map (fun tree -> Term.Bind (Term.Bind tree)) body in
        Term.add_global st ~name ~type_ ~type_value:(eval st [] type_)
          (Term.Function { tree; constant = None; builtin = None })
      in
      let use = define "use" (Term.Def nat) (Some (Term.Body (Term.Var 0))) in
      let forward a b =
        let call = Term.App (Term.App (Term.Def use, Term.Var a), Term.Var b) in
        define "forward" (Term.Def nat) (Some (Term.Body call))
      in
      let mask field =
        let tree = Term.Copattern { record; fields = [: field; use :] } in
        let owner = define "owner" (Term.Def record) (Some tree) in
        Unify.nonvariant_arguments st owner
      in
      let direct = forward 1 0 in
      equal_int ~expected:1 (mask direct);
      equal_int ~expected:0 (mask (forward 0 1));
      equal_int ~expected:0 (mask (define "pending" (Term.Def nat) None));
      (Term.global st use).sealed <- true;
      equal_int ~expected:0 (mask direct));
  it "should find the arguments that upstream polarity makes nonvariant"
    (fun () ->
      let st = Term.create () in
      let nat, _, _ = naturals st in
      let constructor, _, _ = pair st ~irrelevant:false in
      let record = (Term.constructor_info st constructor).Term.datatype in
      let n = Term.Def nat in
      let rec arrows count =
        if count = 0 then n
        else Term.Pi (Term.explicit "x", n, arrows (count - 1))
      in
      let nonvariant ?(type_ = arrows 2) tree =
        let id =
          Term.add_global st ~name:"f" ~type_ ~type_value:(eval st [] type_)
            (Term.Function
               {
                 Term.tree = Some tree;
                 Term.constant = None;
                 Term.builtin = None;
               })
        in
        Unify.nonvariant_arguments st id
      in
      let split data branches =
        Term.Split { slot = 0; data; branches; index_refinements = None }
      in
      (* Uses under binders, a projection, and a sort count; a bound
         variable does not. *)
      equal_int ~expected:0b1000
        (nonvariant ~type_:(arrows 4)
           (Term.Bind
              (Term.Bind
                 (Term.Bind
                    (Term.Bind
                       (Term.Body
                          (Term.Lam
                             ( Term.explicit "y",
                               Term.Pi
                                 ( Term.explicit "z",
                                   Term.Var 2,
                                   Term.Proj
                                     ( Term.App
                                         ( Term.App (Term.Var 0, Term.Var 4),
                                           Term.Sort
                                             (Term.Universe (Term.Var 5)) ),
                                       0,
                                       0 ) ) ))))))));
      (* A match uses its argument; a split field uses the argument it came
         from. Matching an eta record alone does not. *)
      equal_int ~expected:0b10
        (nonvariant
           (Term.Bind
              (Term.Bind
                 (split nat
                    [: None; Some (1, Term.Body (Term.Lit (Term.Nat 0))) :]))));
      equal_int ~expected:0b10
        (nonvariant
           (Term.Bind
              (Term.Bind (split record [: Some (2, Term.Body (Term.Var 0)) :]))));
      equal_int ~expected:0b11
        (nonvariant
           (Term.Bind
              (Term.Bind
                 (split record
                    [: Some (2, Term.Body (Term.Lit (Term.Nat 0))) :]))));
      equal_int ~expected:0b1
        (nonvariant
           (Term.Bind
              (Term.Bind
                 (Term.Split_literal
                    {
                      slot = 1;
                      cases = [: (Term.Nat 0, Term.Body (Term.Var 0)) :];
                      fallback = Term.Body (Term.Lit (Term.Nat 1));
                    }))));
      (* A computed value uses what it mentions when it is used. *)
      equal_int ~expected:0b10
        (nonvariant
           (Term.Bind
              (Term.Bind (Term.Bound (Term.Var 1, Term.Body (Term.Var 0))))));
      (* Empty copatterns use every argument. Without a reachable clause or
         past the end of the type nothing is skipped. *)
      equal_int ~expected:0
        (nonvariant (Term.Bind (Term.Copattern { record; fields = [::] })));
      equal_int ~expected:0 (nonvariant (Term.Bind Term.Unreachable));
      equal_int ~expected:0
        (nonvariant ~type_:n (Term.Bind (Term.Body (Term.Lit (Term.Nat 0)))));
      equal_int ~expected:0 (nonvariant (Term.Bind (Term.Body (Term.Var 3))));
      (* Upstream [dependentPolarity]: the result or a used argument's type
         may need an unused argument; a skipped argument's type may not. *)
      let dependent = Term.App (Term.Def nat, Term.Var 0) in
      equal_int ~expected:0
        (nonvariant
           ~type_:
             (Term.Pi
                ( Term.explicit "a",
                  n,
                  Term.Pi
                    (Term.explicit "b", n, Term.App (Term.Def nat, Term.Var 1))
                ))
           (Term.Bind (Term.Bind (Term.Body (Term.Var 0)))));
      equal_int ~expected:0
        (nonvariant
           ~type_:
             (Term.Pi
                (Term.explicit "a", n, Term.Pi (Term.explicit "b", dependent, n)))
           (Term.Bind (Term.Bind (Term.Body (Term.Var 0)))));
      equal_int ~expected:0b11
        (nonvariant
           ~type_:
             (Term.Pi
                (Term.explicit "a", n, Term.Pi (Term.explicit "b", dependent, n)))
           (Term.Bind (Term.Bind (Term.Body (Term.Lit (Term.Nat 0)))))));
  it "should require the same capture position on both sides of a branch"
    (fun () ->
      let mask ~outward ~back ~sealed =
        let st = Term.create () in
        let nat, _, _ = naturals st in
        let n = Term.Def nat in
        let arrow result = Term.Pi (Term.explicit "x", n, result) in
        let type_ = arrow (arrow (arrow n)) in
        let define name tree =
          Term.add_global st ~name ~type_ ~type_value:(eval st [] type_)
            (Term.Function { tree; constant = None; builtin = None })
        in
        let owner = define "owner" None in
        let prefix id swap offset =
          let a = Term.Var (offset + 1) and b = Term.Var offset in
          let x, y = if swap then (b, a) else (a, b) in
          Term.App (Term.App (Term.Def id, x), y)
        in
        let call = Term.App (prefix owner back 2, Term.Var 0) in
        let branches =
          [: Some (0, Term.Body (Term.Var 1)); Some (1, Term.Body call) :]
        in
        let split =
          Term.Split
            { slot = 2; data = nat; branches; index_refinements = None }
        in
        let branch =
          define "branch" (Some (Term.Bind (Term.Bind (Term.Bind split))))
        in
        (Term.global st branch).sealed <- sealed;
        let tree =
          Term.Bind (Term.Bind (Term.Body (prefix branch outward 0)))
        in
        (Term.global st owner).definition <-
          Term.Function { tree = Some tree; constant = None; builtin = None };
        Unify.nonvariant_arguments st owner
      in
      equal_int ~expected:1 (mask ~outward:false ~back:false ~sealed:false);
      equal_int ~expected:0 (mask ~outward:true ~back:false ~sealed:false);
      equal_int ~expected:0 (mask ~outward:false ~back:true ~sealed:false);
      equal_int ~expected:0 (mask ~outward:false ~back:false ~sealed:true));
  it "should expose only visible aliases when computing argument polarity"
    (fun () ->
      let st = Term.create () in
      let define name type_ tree =
        Term.add_global st ~name ~type_ ~type_value:(eval st [] type_)
          (Term.Function
             {
               Term.tree = Some tree;
               Term.constant = None;
               Term.builtin = None;
             })
      in
      let arrow =
        define "Arrow" set (Term.Body (Term.Pi (Term.explicit "X", set, set)))
      in
      let alias = define "Alias" set (Term.Body (Term.Def arrow)) in
      let id =
        define "constant"
          (Term.Pi (Term.explicit "A", set, Term.Def alias))
          (Term.Bind (Term.Bind (Term.Body (Term.Var 1))))
      in
      equal_int ~expected:0b10 (Unify.nonvariant_arguments st id);
      equal_int ~expected:0 (Term.depth st);
      let limited = Term.fork st ~fuel:2 in
      raises ~expected:"step budget"
        ~matches:(function
          | Term.Resource_exhausted Term.Steps -> true | _ -> false)
        (fun () -> ignore (Unify.nonvariant_arguments limited id));
      (Term.global st arrow).Term.sealed <- true;
      equal_int ~expected:0 (Unify.nonvariant_arguments st id));
  it "should track domain and result dependencies through applied aliases"
    (fun () ->
      let st = Term.create () in
      let define name type_ tree =
        Term.add_global st ~name ~type_ ~type_value:(eval st [] type_)
          (Term.Function
             {
               Term.tree = Some tree;
               Term.constant = None;
               Term.builtin = None;
             })
      in
      let pi name body = Term.Pi (Term.explicit name, set, body) in
      (* Arrow X Y = Y → X. Under A and B, Arrow B A therefore
         needs B for its result and A only if the last argument is used. *)
      let arrow =
        define "Arrow"
          (pi "X" (pi "Y" set))
          (Term.Bind
             (Term.Bind
                (Term.Body (Term.Pi (Term.explicit "y", Term.Var 0, Term.Var 2)))))
      in
      let mask application result =
        let id =
          define "f"
            (pi "A" (pi "B" application))
            (Term.Bind (Term.Bind (Term.Bind (Term.Body result))))
        in
        Unify.nonvariant_arguments st id
      in
      let partial = Term.App (Term.Def arrow, Term.Var 0) in
      let applied = Term.App (partial, Term.Var 1) in
      equal_int ~expected:0b101 (mask applied (Term.Lit (Term.Nat 0)));
      equal_int ~expected:0 (mask applied (Term.Var 0));
      equal_int ~expected:0b001
        (mask (Term.App (partial, Term.Var 0)) (Term.Var 0));
      let lambda =
        define "Endo" (pi "X" set)
          (Term.Body
             (Term.Lam
                ( Term.explicit "X",
                  Term.App (Term.App (Term.Def arrow, Term.Var 0), Term.Var 0)
                )))
      in
      equal_int ~expected:0b001
        (mask (Term.App (Term.Def lambda, Term.Var 0)) (Term.Var 0));
      equal_int ~expected:0 (mask partial (Term.Lit (Term.Nat 0)));
      equal_int ~expected:0
        (mask (Term.App (applied, Term.Var 0)) (Term.Lit (Term.Nat 0)));
      (Term.global st arrow).Term.sealed <- true;
      equal_int ~expected:0 (mask applied (Term.Lit (Term.Nat 0))));
  it "should compare stuck calls on a frozen metavariable by their arguments"
    (fun () ->
      (* A generalized variable becomes a bound variable, so [m + ?k] and
         [m + n] are stuck on it for good, as in Agda 2.8.0. *)
      let st = Term.create () in
      let nat, _, suc = naturals st in
      let plus = addition st ~name:"plus" ~builtin:None nat suc in
      let frozen = Term.fresh_meta st and meta = Term.fresh_meta st in
      Term.freeze_meta st frozen;
      Unify.equate st 1
        (plus
           (Term.VFlex (frozen, []))
           (Term.VFlex (meta, [ Term.EApp { Term.operand_raw = variable 0 } ])))
        (plus (Term.VFlex (frozen, [])) (variable 0));
      require (Term.meta_solved st meta) "the blocked calls were not compared";
      assert_eq ~expected:[] (Term.postponed st));
  it "should keep a stuck primitive argument because it can be matched"
    (fun () ->
      (* Upstream binds the natural number builtins as primitives. Agda
         2.8.0 leaves [?m (n + d) = t] unsolved instead of pruning. *)
      let check builtin ~expected =
        let st = Term.create () in
        let nat, _, suc = naturals st in
        let plus = addition st ~name:"_+_" ~builtin nat suc in
        let sum = plus (variable 0) (variable 1) and result = variable 2 in
        let meta = Term.fresh_meta st in
        let left =
          Term.VFlex
            ( meta,
              [
                Term.EApp { Term.operand_raw = sum };
                Term.EApp { Term.operand_raw = result };
              ] )
        in
        Unify.equate st 3 left result;
        assert_eq ~expected:None (Unify.retry st);
        assert_eq ~expected (Term.meta_solved st meta);
        assert_eq ~expected (Term.postponed st = [])
      in
      check None ~expected:true;
      check (Some Term.Nat_plus) ~expected:false);
  it
    "should preserve finally stuck arguments whose heads all occur in the \
     result" (fun () ->
      let st = Term.create () in
      let select, _ = selection ~result_type:(fun id -> Term.Def id) st in
      let stuck = select (variable 0) (variable 1) in
      let meta = Term.fresh_meta st in
      Unify.equate st 2
        (Term.VFlex (meta, [ Term.EApp { Term.operand_raw = stuck } ]))
        stuck;
      require
        (not (Term.meta_solved st meta))
        "a mentioned argument was removed";
      equal_int ~expected:1 (List.length (Term.postponed st)));
  it "should preserve dependencies when a neighbour may still reduce" (fun () ->
      let st = Term.create () in
      let select, chosen = selection ~result_type:(fun id -> Term.Def id) st in
      let input = variable 0 and result = variable 1 in
      let stuck = select input input in
      let waits = select (Term.VFlex (Term.fresh_meta st, [])) input in
      let check neighbour =
        let meta = Term.fresh_meta st in
        let left =
          Term.VFlex
            ( meta,
              [
                Term.EApp { Term.operand_raw = stuck };
                Term.EApp { Term.operand_raw = neighbour };
                Term.EApp { Term.operand_raw = result };
              ] )
        in
        Unify.equate st 2 left result;
        require
          (not (Term.meta_solved st meta))
          "a matchable neighbour was ignored"
      in
      check chosen;
      check waits;
      equal_int ~expected:2 (List.length (Term.postponed st)));
  it "should prune a projection of a finally stuck call" (fun () ->
      (* Agda 2.8.0 solves [cong _ e] for [e : value (select x y) ≡ …]. *)
      let st = Term.create () in
      let constructor, field, _ = pair st ~irrelevant:false in
      let record = (Term.constructor_info st constructor).Term.datatype in
      (Term.datatype_info st record).Term.eta <- false;
      let select, _ = selection ~result_type:(fun _ -> Term.Def record) st in
      let projected =
        Eval.project st (select (variable 0) (variable 1)) 0 field
      in
      let result = variable 2 and meta = Term.fresh_meta st in
      Unify.equate st 3
        (Term.VFlex
           ( meta,
             [
               Term.EApp { Term.operand_raw = projected };
               Term.EApp { Term.operand_raw = result };
             ] ))
        result;
      assert_eq ~expected:None (Unify.retry st);
      require (Term.meta_solved st meta) "the projected call kept its argument";
      assert_eq ~expected:[] (Term.postponed st));
  it "should infer a datatype and keep its parameter in scope" (fun () ->
      let st = Term.create () in
      let pair = datatype_family st in
      let scope = variable 0 and later = variable 1 in
      let inferred_type =
        Term.VFlex
          (Term.fresh_meta st, [ Term.EApp { Term.operand_raw = scope } ])
      in
      let parameter =
        Term.VFlex
          ( Term.fresh_meta st,
            [
              Term.EApp { Term.operand_raw = later };
              Term.EApp { Term.operand_raw = scope };
            ] )
      in
      let found =
        Term.VDef
          ( pair,
            [
              Term.EApp { Term.operand_raw = scope };
              Term.EApp { Term.operand_raw = parameter };
            ] )
      in
      require
        (Unify.try_equate st 2 inferred_type found)
        "the type stayed blocked";
      Unify.equate st 2 parameter scope;
      require
        (Unify.convertible st 2 inferred_type
           (Term.VDef
              ( pair,
                [
                  Term.EApp { Term.operand_raw = scope };
                  Term.EApp { Term.operand_raw = scope };
                ] )))
        "the inferred type was not updated with its parameter");
  it "should restrict a successor under addition stuck on a variable" (fun () ->
      let st = Term.create ~max_steps:4096 () in
      let datatype, _, suc = naturals st in
      let add =
        addition st ~name:"_+_" ~builtin:(Some Term.Nat_plus) datatype suc
      in
      let m = variable 0 and later = variable 1 in
      let inferred =
        Term.VFlex (Term.fresh_meta st, [ Term.EApp { Term.operand_raw = m } ])
      in
      let argument =
        Term.VFlex
          ( Term.fresh_meta st,
            [
              Term.EApp { Term.operand_raw = later };
              Term.EApp { Term.operand_raw = m };
            ] )
      in
      let sum left value =
        add left (Term.VCon (suc, [ { Term.operand_raw = value } ]))
      in
      let prefix =
        Term.VFlex (Term.fresh_meta st, [ Term.EApp { Term.operand_raw = m } ])
      in
      Unify.equate st 2 inferred (sum prefix argument);
      assert_eq ~expected:3 (Term.meta_count st);
      equal_int ~expected:1 (List.length (Term.postponed st));
      Unify.equate st 2 prefix m;
      assert_eq ~expected:None (Unify.retry st);
      assert_eq ~expected:[] (Term.postponed st);
      assert_eq ~expected:false (Unify.try_equate st 2 argument later);
      assert_eq ~expected:true (Unify.try_equate st 2 argument m);
      assert_eq ~expected:true (Unify.convertible st 2 inferred (sum m m)));
  it "should restrict the scope of an argument under a rigid variable"
    (fun () ->
      let st = Term.create ~max_steps:4096 () in
      let f = variable 0 and x = variable 1 and later = variable 2 in
      let inferred =
        Term.VFlex
          ( Term.fresh_meta st,
            [
              Term.EApp { Term.operand_raw = x };
              Term.EApp { Term.operand_raw = f };
            ] )
      in
      let argument =
        Term.VFlex
          ( Term.fresh_meta st,
            [
              Term.EApp { Term.operand_raw = later };
              Term.EApp { Term.operand_raw = x };
              Term.EApp { Term.operand_raw = f };
            ] )
      in
      let apply value =
        Term.VRigid
          ( 0,
            [
              Term.EApp { Term.operand_raw = value };
              Term.EApp { Term.operand_raw = x };
            ] )
      in
      assert_eq ~expected:true (Unify.try_equate st 3 inferred (apply argument));
      assert_eq ~expected:false (Unify.try_equate st 3 argument later);
      assert_eq ~expected:true (Unify.try_equate st 3 argument x);
      assert_eq ~expected:true (Unify.convertible st 3 inferred (apply x));
      assert_eq ~expected:[] (Term.postponed st));
  it "should not restrict arguments under an unavailable or projected head"
    (fun () ->
      let check head spine =
        let st = Term.create ~max_steps:4096 () in
        let f = variable 0 and later = variable 1 in
        let meta = Term.fresh_meta st in
        let argument =
          Term.VFlex
            ( meta,
              [
                Term.EApp { Term.operand_raw = later };
                Term.EApp { Term.operand_raw = f };
              ] )
        in
        let inferred =
          Term.VFlex (Term.fresh_meta st, [ Term.EApp { Term.operand_raw = f } ])
        in
        Unify.equate st 2 inferred
          (Term.VRigid (head, Term.EApp { Term.operand_raw = argument } :: spine));
        assert_eq ~expected:false (Term.meta_solved st meta);
        equal_int ~expected:2 (Term.meta_count st);
        equal_int ~expected:1 (List.length (Term.postponed st))
      in
      check 1 [];
      check 0 [ Term.EProj (0, 0) ])
