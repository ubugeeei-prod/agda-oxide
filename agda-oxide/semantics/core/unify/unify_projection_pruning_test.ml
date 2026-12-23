let assert_eq = Test.assert_eq
let set, eval, variable = Unify_fixture_test.(set, eval, variable)

let record_fixture, function_of =
  Unify_fixture_test.(record_fixture, function_of)

let naturals, pair = Unify_fixture_test.(naturals, pair)

let register it =
  it "should drop an input of a discarding family when that leaves a pattern"
    (fun () ->
      let check used eval_mode =
        let st = Term.create ~eval_mode () in
        st.call_inference <- Term.Lossy;
        st.retain_calls <- true;
        let x = Term.explicit "x" in
        let make, _, _ = Unify_fixture_test.pair st ~irrelevant:false in
        let family =
          function_of st "family"
            (Term.Pi (x, set, Term.Pi (x, set, set)))
            (Term.Bind (Term.Bind (Term.Body (Term.Var 1))))
        in
        st.scope.completed_globals <- Term.global_count st;
        let image = Term.VRigid (0, Term.spine_of [ variable 1 ]) in
        let call =
          Term.VCall (family, Term.spine_of [ variable 2; image ], variable 2)
        in
        let second = if used then image else variable 2 in
        let value =
          Term.VCon (make, Unify_fixture_test.cells [ call; second ])
        in
        let spine = Term.spine_of [ variable 2; image ] in
        let m = Term.fresh_meta st in
        Unify.Metavariables.prune st 3 m spine value;
        match Eval.force st (Term.VFlex (m, spine)) with
        | Term.VFlex (n, [ Term.EApp argument ]) when n <> m ->
            assert_eq ~expected:false used;
            assert_eq ~expected:(variable 2) argument.operand_raw
        | Term.VFlex (n, [ _; _ ]) ->
            assert_eq ~expected:true used;
            assert_eq ~expected:m n
        | _ -> Test.fail "changed the pruned application"
      in
      List.iter
        (fun mode ->
          check false mode;
          check true mode)
        [ Term.Reference; Term.Cached; Term.Projection; Term.Native ]);
  it "should drop a field application only when its argument escapes" (fun () ->
      let check reverse escaping =
        let st = Term.create () in
        let _, first, second = pair st ~irrelevant:false in
        let app operand_raw = Term.EApp { Term.operand_raw } in
        let field arg =
          Term.VRigid (0, [ app arg; app (variable 1); Term.EProj (1, second) ])
        in
        let target =
          Term.VRigid (0, [ app (variable 1); Term.EProj (0, first) ])
        in
        let argument = field (variable (if escaping then 2 else 1)) in
        let m = Term.fresh_meta st in
        let infer x =
          Term.VFlex (m, Term.spine_of [ variable 0; variable 1; x ])
        in
        let left = infer argument in
        if reverse then Unify.equate st 3 target left
        else Unify.equate st 3 left target;
        assert_eq ~expected:escaping (Term.meta_solved st m);
        if escaping then (
          assert_eq ~expected:None (Unify.retry st);
          assert_eq ~expected:[] (Term.postponed st);
          assert_eq ~expected:target (Eval.force st (infer (variable 2))))
      in
      List.iter
        (fun reverse ->
          check reverse true;
          check reverse false)
        [ false; true ]);
  it "should restrict arguments applied to a known relevant projection"
    (fun () ->
      let check ?(eta = true) ?(irrelevant = false) ?(wrong = false)
          ?(inside = false) ?(hidden = false) expected =
        let st = Term.create ~max_steps:4096 () in
        let constructor, first, second = pair st ~irrelevant in
        let data = (Term.constructor_info st constructor).Term.datatype in
        (Term.datatype_info st data).Term.eta <- eta;
        let projection id = if id = second then Some (data, 1) else None in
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
        let left =
          Term.VFlex (Term.fresh_meta st, [ Term.EApp { Term.operand_raw = f } ])
        in
        let field = Term.EProj (1, if wrong then first else second) in
        let args =
          if inside then
            [
              Term.EApp { Term.operand_raw = f };
              field;
              Term.EApp { Term.operand_raw = argument };
            ]
          else [ Term.EApp { Term.operand_raw = argument }; field ]
        in
        let right = Term.VRigid ((if hidden then 1 else 0), args) in
        Unify.equate st 2 left right;
        assert_eq ~expected:false (Term.meta_solved st meta);
        assert_eq ~expected (Unify.try_stuck_family ~projection st);
        assert_eq ~expected (Term.meta_solved st meta);
        if expected then (
          assert_eq ~expected:false (Unify.try_equate st 2 argument later);
          assert_eq ~expected:true (Unify.try_equate st 2 argument f);
          assert_eq ~expected:None (Unify.retry st);
          assert_eq ~expected:true (Unify.convertible st 2 left right))
      in
      check true;
      check ~hidden:true false;
      check ~wrong:true false;
      check ~inside:true false;
      check ~eta:false false;
      check ~irrelevant:true false);
  it "should restrict a fully applied family field without record eta"
    (fun () ->
      let check ?(irrelevant = false) ?(sealed = false) ?(partial = false)
          ?(wrong = false) ?(wrapped = false) ?(nested = false)
          ?(hidden = false) ?(blocked = false) expected =
        let st = Term.create ~max_steps:4096 () in
        let binder = { (Term.explicit "x") with Term.irrelevant } in
        let family =
          Term.Pi (Term.explicit "a", set, Term.Pi (binder, set, set))
        in
        let data, _ =
          record_fixture st ~name:"R" ~parameters:0 set
            (fun id -> Term.Pi (Term.explicit "F", family, Term.Def id))
            [
              ( "F",
                false,
                fun id -> Term.Pi (Term.explicit "r", Term.Def id, family) );
            ]
        in
        let info = Term.datatype_info st data in
        info.Term.eta <- false;
        let id = info.projections.(0) in
        (Term.global st id).Term.sealed <- sealed;
        let outer, _ =
          record_fixture st ~name:"Outer" ~parameters:0 set
            (fun t -> Term.Pi (Term.explicit "r", Term.Def data, Term.Def t))
            [
              ( "r",
                hidden,
                fun t -> Term.Pi (Term.explicit "o", Term.Def t, Term.Def data)
              );
            ]
        in
        let inner = (Term.datatype_info st outer).projections.(0) in
        let projection name =
          if name = id then Some (data, if wrong then 1 else 0)
          else if name = inner then Some (outer, 0)
          else None
        in
        let receiver = variable 0 and x = variable 1 and later = variable 2 in
        let meta = Term.fresh_meta st in
        let argument =
          Term.VFlex
            ( meta,
              [
                Term.EApp { Term.operand_raw = later };
                Term.EApp { Term.operand_raw = x };
                Term.EApp { Term.operand_raw = receiver };
              ] )
        in
        let left =
          Term.VFlex
            ( Term.fresh_meta st,
              [
                Term.EApp { Term.operand_raw = x };
                Term.EApp { Term.operand_raw = receiver };
              ] )
        in
        let rest =
          if nested then
            let index =
              if blocked then Term.VFlex (Term.fresh_meta st, []) else x
            in
            [
              Term.EProj (0, id);
              Term.EProj (0, inner);
              Term.EApp { Term.operand_raw = index };
            ]
          else [ Term.EProj (0, id) ]
        in
        let right =
          Term.VRigid
            ( 0,
              Term.EApp { Term.operand_raw = argument }
              ::
              (if partial then rest
               else Term.EApp { Term.operand_raw = x } :: rest) )
        in
        let right =
          if not wrapped then right
          else
            let type_ = Term.Pi (Term.explicit "A", set, set) in
            let wrap =
              Term.add_global st ~name:"Wrap" ~type_
                ~type_value:(eval st [] type_) Term.Axiom
            in
            Term.VDef (wrap, [ Term.EApp { Term.operand_raw = right } ])
        in
        Unify.equate st 3 left right;
        assert_eq ~expected:false (Term.meta_solved st meta);
        assert_eq ~expected (Unify.try_stuck_family ~projection st);
        assert_eq ~expected (Term.meta_solved st meta);
        if expected then (
          assert_eq ~expected:false (Unify.try_equate st 3 argument later);
          assert_eq ~expected:true (Unify.try_equate st 3 argument x);
          assert_eq ~expected:None (Unify.retry st);
          assert_eq ~expected:true (Unify.convertible st 3 left right))
      in
      List.iter
        (fun wrapped ->
          check ~wrapped true;
          check ~wrapped ~nested:true true;
          check ~wrapped ~nested:true ~hidden:true false;
          check ~wrapped ~nested:true ~blocked:true false;
          check ~wrapped ~nested:true ~sealed:true false;
          check ~wrapped ~nested:true ~partial:true false;
          check ~wrapped ~irrelevant:true false;
          check ~wrapped ~partial:true false;
          check ~wrapped ~sealed:true false;
          check ~wrapped ~wrong:true false)
        [ false; true ]);
  it "should prune a projected call only outside the shared argument scope"
    (fun () ->
      let check ?(escape = false) ?(partial = false) ?(irrelevant = false)
          ?(sealed = false) ?(wrong = false) ?(inside = false)
          ?(reverse = false) expected =
        let st = Term.create ~max_steps:4096 () in
        let nat, _, _ = naturals st in
        let family = Term.Pi (Term.explicit "n", Term.Def nat, set) in
        let binder = { (Term.explicit "p") with Term.irrelevant } in
        let method_ =
          Term.Pi
            ( Term.explicit "P",
              family,
              Term.Pi
                ( Term.explicit "n",
                  Term.Def nat,
                  Term.Pi
                    ( binder,
                      Term.App (Term.Var 1, Term.Var 0),
                      Term.App (Term.Var 2, Term.Var 1) ) ) )
        in
        let data, _ =
          record_fixture st ~name:"Operations" ~parameters:0 set
            (fun id -> Term.Pi (Term.explicit "apply", method_, Term.Def id))
            [
              ( "apply",
                false,
                fun id -> Term.Pi (Term.explicit "r", Term.Def id, method_) );
            ]
        in
        let info = Term.datatype_info st data in
        info.Term.eta <- false;
        let id = info.projections.(0) in
        (Term.global st id).Term.sealed <- sealed;
        let projection name =
          if name = id then Some (data, if wrong then 1 else 0) else None
        in
        let app operand_raw = Term.EApp { Term.operand_raw } in
        let receiver = variable 0 and x = variable 1 and later = variable 2 in
        let outer = [ app x; app receiver ] in
        let extended = app later :: outer in
        let f = Term.fresh_meta st
        and argument = Term.fresh_meta st
        and inner = Term.fresh_meta st in
        let hole = Term.VFlex (argument, if escape then extended else outer) in
        let left = Term.VFlex (f, app hole :: outer) in
        let nested = Term.VFlex (inner, extended) in
        let field = Term.EProj (0, id) in
        let tail = [ field; app (if inside then nested else x) ] in
        let constant =
          eval st [] (Term.Lam (Term.explicit "n", Term.Def nat))
        in
        let args = if partial then tail else app x :: app constant :: tail in
        let right =
          Term.VRigid (0, app (if inside then x else nested) :: args)
        in
        if reverse then Unify.equate st 3 right left
        else Unify.equate st 3 left right;
        assert_eq ~expected:false (Term.meta_solved st inner);
        assert_eq ~expected (Unify.try_stuck_family ~projection st);
        assert_eq ~expected (Term.meta_solved st inner);
        assert_eq ~expected:false (Term.meta_solved st argument);
        assert_eq ~expected:false (Term.meta_solved st f);
        if expected then (
          assert_eq ~expected:false (Unify.try_equate st 3 nested later);
          assert_eq ~expected:true (Unify.try_equate st 3 nested x);
          Unify.equate st 3 (Term.VFlex (f, extended)) right;
          assert_eq ~expected:None (Unify.retry st);
          assert_eq ~expected:true (Unify.convertible st 3 left right))
      in
      check true;
      check ~reverse:true true;
      check ~escape:true false;
      check ~partial:true false;
      check ~irrelevant:true false;
      check ~wrong:true false;
      check ~inside:true false;
      check ~sealed:true false)
