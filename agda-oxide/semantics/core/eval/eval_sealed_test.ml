let require, equal_int, raises, fail, assert_eq =
  Test.(require, equal_int, raises, fail, assert_eq)

let set, add, datatype, complete, install =
  Eval_fixture_test.(set, add, datatype, complete, install)

let function_ = Eval_fixture_test.function_

let register it =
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
        ])
