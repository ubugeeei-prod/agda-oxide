let assert_eq, equal_int = Test.(assert_eq, equal_int)

let set, eval, variable, cells, pair, function_of =
  Unify_fixture_test.(set, eval, variable, cells, pair, function_of)

let token st =
  let add name type_ definition =
    Term.add_global st ~name ~type_ ~type_value:(eval st [] type_) definition
  in
  let info =
    {
      Term.parameters = 0;
      indices = 0;
      constructors = [||];
      record = false;
      eta = false;
      projections = [||];
      transport_parameters = [||];
      irrelevant = [||];
      positive = [||];
      defined = true;
    }
  in
  let datatype = add "Token" set (Term.Datatype info) in
  let c =
    add "token" (Term.Def datatype)
      (Term.Constructor
         {
           Term.datatype;
           ordinal = 0;
           parameters = 0;
           fields = 0;
           index_fields = None;
         })
  in
  info.constructors <- [| c |];
  (datatype, c)

let register it =
  it "should inspect every argument of a wrapped record builder" (fun () ->
      let check eval_mode =
        let st = Term.create ~eval_mode () in
        st.call_inference <- Term.Lossy;
        st.retain_calls <- true;
        let arrow result = Term.Pi (Term.explicit "x", set, result) in
        let field name = (name, false, fun _ -> set) in
        let data, make =
          Unify_fixture_test.record_fixture st ~name:"Triple" ~parameters:0 set
            (fun id -> arrow (arrow (arrow (Term.Def id))))
            [ field "fst"; field "snd"; field "third" ]
        in
        let apply fn args =
          List.fold_left (fun f x -> Term.App (f, x)) fn args
        in
        let define name body =
          function_of st name
            (arrow (arrow (arrow (arrow (Term.Def data)))))
            (Term.Bind (Term.Bind (Term.Bind (Term.Bind (Term.Body body)))))
        in
        let triple =
          define "triple"
            (apply (Term.Con make) [ Term.Var 3; Term.Var 2; Term.Var 1 ])
        in
        let swap =
          define "swap"
            (apply (Term.Def triple)
               [ Term.Var 2; Term.Var 3; Term.Var 1; Term.Var 0 ])
        in
        let x = variable 0 and y = variable 1 in
        let args a b last = Term.spine_of [ a; b; x; last ] in
        let left = args x y x and right = args y x x in
        let same = Unify.ProjectedCalls.same_builder Unify.engine st 2 in
        st.scope.completed_globals <- swap;
        assert_eq ~expected:false (same swap left triple right);
        st.scope.completed_globals <- Term.global_count st;
        assert_eq ~expected:true (same swap left triple right);
        assert_eq ~expected:true (same triple right swap left);
        assert_eq ~expected:false (same swap left triple left);
        assert_eq ~expected:false (same swap left triple (args y x y));
        let m = Term.fresh_meta st in
        let unknown = args y x (Term.VFlex (m, [])) in
        assert_eq ~expected:false (same swap left triple unknown);
        assert_eq ~expected:false (Term.meta_solved st m);
        assert_eq ~expected:[] st.postponed;
        equal_int ~expected:0 st.argument_depth;
        equal_int ~expected:0 st.depth
      in
      List.iter check
        [ Term.Reference; Term.Cached; Term.Projection; Term.Native ]);
  it "should retain the whole pair when its carrier shares an open section"
    (fun () ->
      let check eval_mode reverse conflict =
        let st = Term.create ~eval_mode () in
        st.call_inference <- Term.Lossy;
        st.retain_calls <- true;
        let level = Term.Def Term.level_type in
        let arrow domain t = Term.Pi (Term.explicit "_", domain, t) in
        let pair name a b =
          let data, make =
            Unify_fixture_test.record_fixture st ~name ~parameters:0 set
              (fun data -> arrow a (arrow b (Term.Def data)))
              [
                (name ^ ".fst", false, fun _ -> a);
                (name ^ ".snd", false, fun _ -> b);
              ]
          in
          (Term.Def data, fun x y -> Term.App (Term.App (Term.Con make, x), y))
        in
        let levels, carrier = pair "Levels" level level in
        let witness, make = pair "Witness" levels level in
        let body = make (carrier (Term.Var 3) (Term.Var 2)) (Term.Var 1) in
        let build =
          function_of st "build"
            (arrow level (arrow level (arrow level (arrow levels witness))))
            (Term.Bind (Term.Bind (Term.Bind (Term.Bind (Term.Body body)))))
        in
        st.scope.completed_globals <- Term.global_count st;
        let i = variable 0 and j = variable 1 in
        let arg = eval st [ j; i ] (carrier (Term.Var 1) (Term.Var 0)) in
        let call a b last =
          let args = [ a; b; last; arg ] in
          Term.VCall
            ( build,
              Term.spine_of args,
              Eval.force st (Eval.apply_global st build args) )
        in
        let fresh () =
          Term.VFlex (Term.fresh_meta st, Term.spine_of [ i; j ])
        in
        let m = Term.fresh_meta st in
        let section x = Term.VFlex (m, Term.spine_of [ i; j; x ]) in
        let unknown = fresh () and alias = fresh () and second = fresh () in
        Unify.equate st 2 alias
          (call i (section arg) (if conflict then j else i));
        let direct = call (Eval.level_maximum st unknown i) second i in
        let left, right =
          if reverse then (alias, direct) else (direct, alias)
        in
        Unify.undo_on_error st (fun () -> Unify.equate st 2 left right);
        let retained () =
          Test.require
            (List.exists
               (fun (q : Term.postponed) -> q.left == left && q.right == right)
               st.postponed)
            "lost the dependent field of the pair"
        in
        retained ();
        assert_eq ~expected:true (Unify.convertible st 2 second (section arg));
        assert_eq ~expected:None (Unify.retry st);
        retained ();
        Unify.equate st 2 unknown i;
        Unify.equate st 3 (section (variable 2)) j;
        assert_eq ~expected:conflict (Option.is_some (Unify.retry st));
        assert_eq ~expected:[] st.postponed
      in
      List.iter
        (fun mode ->
          check mode false false;
          check mode true false;
          check mode false true;
          check mode true true)
        [ Term.Reference; Term.Cached; Term.Native; Term.Projection ]);
  it "should retry a section level applied to a record after a call trial"
    (fun () ->
      let check eval_mode reverse conflict =
        let st = Term.create ~eval_mode () in
        st.call_inference <- Term.Lossy;
        st.retain_calls <- true;
        let level = Term.Def Term.level_type in
        let arrow domain t = Term.Pi (Term.explicit "_", domain, t) in
        let field name = (name, false, fun _ -> level) in
        let record, constructor =
          Unify_fixture_test.record_fixture st ~name:"Pair" ~parameters:0 set
            (fun data -> arrow level (arrow level (Term.Def data)))
            [ field "fst"; field "snd" ]
        in
        let pair_type = Term.Def record in
        let body =
          Term.App (Term.App (Term.Con constructor, Term.Var 3), Term.Var 2)
        in
        let build =
          function_of st "build"
            (arrow level
               (arrow level (arrow pair_type (arrow pair_type pair_type))))
            (Term.Bind (Term.Bind (Term.Bind (Term.Bind (Term.Body body)))))
        in
        let seed =
          function_of st "seed" (arrow level pair_type)
            (Term.Bind
               (Term.Body
                  (Term.App
                     (Term.App (Term.Con constructor, Term.Var 0), Term.Var 0))))
        in
        st.scope.completed_globals <- Term.global_count st;
        let i = variable 0 and j = variable 1 in
        let apply id args =
          Term.VCall
            ( id,
              Term.spine_of args,
              Eval.force st (Eval.apply_global st id args) )
        in
        let value = apply seed [ i ] in
        let call x y = apply build [ i; x; y; value ] in
        let argument = call i value in
        let fresh () =
          Term.VFlex (Term.fresh_meta st, Term.spine_of [ i; j ])
        in
        let m = Term.fresh_meta st in
        let section x = Term.VFlex (m, Term.spine_of [ i; j; x ]) in
        let level_alias = fresh () and record_alias = fresh () in
        Unify.equate st 2 level_alias (section argument);
        Unify.equate st 2 record_alias (call i argument);
        let direct = call level_alias argument in
        let left, right =
          if reverse then (record_alias, direct) else (direct, record_alias)
        in
        Unify.undo_on_error st (fun () -> Unify.equate st 2 left right);
        assert_eq ~expected:None (Unify.retry st);
        (match st.postponed with
        | [ q ] -> assert_eq ~expected:true (q.left == left && q.right == right)
        | _ -> Test.fail "expected a single postponed record equation");
        Unify.equate st 3 (section (variable 2)) (if conflict then j else i);
        assert_eq ~expected:conflict (Option.is_some (Unify.retry st));
        assert_eq ~expected:[] st.postponed
      in
      List.iter
        (fun mode ->
          check mode false false;
          check mode true false;
          check mode false true;
          check mode true true)
        [ Term.Reference; Term.Cached; Term.Native; Term.Projection ]);
  let check_projection ~constructor eval_mode =
    let module F = Unify_fixture_test in
    let st = Term.create ~eval_mode ~max_steps:32768 () in
    st.call_inference <- Term.Lossy;
    st.retain_calls <- true;
    let arrow a b = Term.Pi (Term.explicit "_", a, b) in
    let inner, _, _ = pair st ~irrelevant:false in
    let payload =
      if constructor then Term.Def (Term.constructor_info st inner).datatype
      else set
    in
    let data, make =
      F.record_fixture st ~name:"Witness" ~parameters:0 set
        (fun id -> arrow payload (arrow set (Term.Def id)))
        [
          ("value", false, fun id -> arrow (Term.Def id) payload);
          ("proof", false, fun id -> arrow (Term.Def id) set);
        ]
    in
    let box, _ =
      F.record_fixture st ~name:"Box" ~parameters:1 (arrow set set)
        (fun id -> arrow set (Term.App (Term.Def id, Term.Var 0)))
        []
    in
    let build name =
      let field =
        if constructor then
          Term.App (Term.App (Term.Con inner, Term.Def data), Term.Var 1)
        else Term.App (Term.Def box, Term.Var 1)
      in
      let result = Term.App (Term.App (Term.Con make, field), Term.Var 0) in
      function_of st name
        (arrow set (arrow set (Term.Def data)))
        (Term.Bind (Term.Bind (Term.Body result)))
    in
    let f = build "left" and g = build "right" in
    let select =
      let ty = arrow set (arrow (Term.Def data) payload) in
      let tree =
        Term.Bind
          (Term.Bind
             (Term.Split
                {
                  slot = (if constructor then 2 else 1);
                  data;
                  branches = [: Some (2, Term.Body (Term.Var 1)) :];
                  index_refinements = None;
                }))
      in
      if constructor then
        function_of st "select" (arrow set ty) (Term.Bind tree)
      else function_of st "select" ty tree
    in
    st.scope.completed_globals <- Term.global_count st;
    let project name index =
      let rec tree depth =
        if depth = 0 then variable 0
        else
          let child = tree (depth - 1) in
          Term.VRigid (2, Term.spine_of [ child; variable 0; child ])
      in
      let record = Eval.apply_global st name [ variable index; tree 16 ] in
      let args = [ variable 0; record ] in
      Eval.apply_global st select
        (if constructor then variable 1 :: args else args)
    in
    let left = project f 0 in
    Unify.equate st 3 left (project g 0);
    F.mismatch (fun () -> Unify.equate st 3 left (project g 1));
    assert_eq ~expected:[] st.postponed;
    assert_eq ~expected:0 st.argument_depth
  in
  let modes = [ Term.Reference; Term.Cached; Term.Projection; Term.Native ] in
  it "should compare projected record types before discarded proof trees"
    (fun () -> List.iter (check_projection ~constructor:false) modes);
  it "should reject different fields in a projected constructor" (fun () ->
      List.iter (check_projection ~constructor:true) modes);
  it "should restore section parameters without permuting the operands"
    (fun () ->
      let st = Term.create () in
      let arrow codomain = Term.Pi (Term.explicit "_", set, codomain) in
      let ty = arrow (arrow (arrow (arrow set))) in
      let target =
        function_of st "operation" ty
          (Term.Bind
             (Term.Bind (Term.Bind (Term.Bind (Term.Body (Term.Var 0))))))
      in
      let alias =
        function_of st "section" ty
          (Term.Bind
             (Term.Bind
                (Term.Body
                   (Term.App (Term.App (Term.Def target, Term.Var 0), Term.Var 1)))))
      in
      st.scope.completed_globals <- Term.global_count st;
      let args = Term.spine_of (List.init 4 variable) in
      let image = variable 3 in
      let recover args id =
        match Unify.ProjectedCalls.pair_alias st alias args image id with
        | Null -> None
        | This call -> Some call
      in
      assert_eq
        ~expected:
          (Some
             (Term.VCall
                ( target,
                  Term.spine_of
                    [ variable 1; variable 0; variable 2; variable 3 ],
                  image )))
        (recover args target);
      assert_eq ~expected:None (recover args alias);
      assert_eq ~expected:None (recover (List.tl args) target);
      assert_eq ~expected:None
        (recover (Term.spine_of (List.init 33 variable)) target));
  it "should commit a packed argument only after checking the original images"
    (fun () ->
      let check eval_mode =
        let st = Term.create ~eval_mode () in
        let make, _, _ = pair st ~irrelevant:false in
        let data = Term.Def (Term.constructor_info st make).datatype in
        let arrow a b = Term.Pi (Term.explicit "_", a, b) in
        let bind3 t = Term.Bind (Term.Bind (Term.Bind (Term.Body t))) in
        let packed =
          Term.App (Term.App (Term.Con make, Term.Var 1), Term.Var 0)
        in
        let ty = arrow (arrow data data) (arrow set (arrow set data)) in
        let pack =
          function_of st "pack" ty (bind3 (Term.App (Term.Var 2, packed)))
        in
        let forward x y =
          bind3
            (Term.App
               ( Term.App (Term.App (Term.Def pack, Term.Var 2), Term.Var x),
                 Term.Var y ))
        in
        let notation = function_of st "notation" ty (forward 1 0) in
        let swapped = function_of st "swapped" ty (forward 0 1) in
        let apply =
          function_of st "apply"
            (arrow (arrow data data) (arrow data data))
            (Term.Bind
               (Term.Bind (Term.Body (Term.App (Term.Var 1, Term.Var 0)))))
        in
        st.scope.completed_globals <- Term.global_count st;
        let identity = eval st [] (Term.Lam (Term.explicit "x", Term.Var 0)) in
        let m = Term.fresh_meta st in
        let input = Term.VFlex (m, []) in
        let result x = Term.VCon (make, cells [ variable 0; x ]) in
        let witness = eval st [] data in
        let output = result witness in
        let lhs =
          Term.VCall (apply, Term.spine_of [ identity; output ], output)
        in
        let test id image =
          let rhs =
            Term.VCall (id, Term.spine_of [ identity; input; variable 0 ], image)
          in
          Unify.ProjectedCalls.paired_notation Unify.engine st 1 lhs rhs
        in
        assert_eq ~expected:false (test notation (result input));
        st.call_inference <- Term.Lossy;
        assert_eq ~expected:false (test swapped (result input));
        assert_eq ~expected:false (test notation (result (variable 0)));
        assert_eq ~expected:false (Term.meta_solved st m);
        assert_eq ~expected:true (test notation (result input));
        assert_eq ~expected:witness (Eval.force st input);
        assert_eq ~expected:[] st.postponed
      in
      List.iter check
        [ Term.Reference; Term.Cached; Term.Projection; Term.Native ]);
  it "should verify a forwarded first projection before committing an inverse"
    (fun () ->
      let check eval_mode =
        let st = Term.create ~eval_mode () in
        let data, constructor = token st in
        let make, first, second = pair st ~irrelevant:false in
        let record = Term.Def (Term.constructor_info st make).datatype in
        let body = Term.Body (Term.Var 0) in
        let split =
          Term.Split
            {
              slot = 0;
              data;
              branches = [: Some (0, body) :];
              index_refinements = None;
            }
        in
        let arrow d c = Term.Pi (Term.explicit "_", d, c) in
        let pass =
          function_of st "pass"
            (arrow (Term.Def data) (arrow record record))
            (Term.Bind (Term.Bind split))
        in
        let hole = Term.fresh_meta st in
        let witness = Term.VFlex (hole, []) in
        let source = Term.VCon (make, cells [ variable 1; variable 0 ]) in
        let run index field other =
          let spine =
            Term.EProj (index, field) :: Term.spine_of [ witness; source ]
          in
          Unify.use_injectivity st 2 pass spine hole other
        in
        let try_first () = run 0 first (variable 0) in
        assert_eq ~expected:false (try_first ());
        st.call_inference <- Term.Lossy;
        assert_eq ~expected:false (run 1 second (variable 1));
        assert_eq ~expected:false (run 0 second (variable 0));
        assert_eq ~expected:false (run 0 first (variable 1));
        st.inversion_depth <- st.max_inversion_depth;
        assert_eq ~expected:false (try_first ());
        st.inversion_depth <- 0;
        assert_eq ~expected:false
          (Eval.with_operand_capture st ~quotation:Term.erased ~return:None
             try_first);
        assert_eq ~expected:false (Term.meta_solved st hole);
        assert_eq ~expected:Unify.Fits
          (Unify.trial ~commit:false st (fun () ->
               assert_eq ~expected:true (try_first ())));
        assert_eq ~expected:false (Term.meta_solved st hole);
        assert_eq ~expected:true (try_first ());
        assert_eq
          ~expected:(Term.VCon (constructor, []))
          (Eval.force st witness);
        equal_int ~expected:0 st.inversion_depth;
        assert_eq ~expected:[] st.postponed
      in
      List.iter check
        [ Term.Reference; Term.Cached; Term.Native; Term.Projection ])
