let assert_eq = Test.assert_eq
let cells, spine, set_value = Rename_fixture_test.(cells, spine, set_value)
let pair = Rename_fixture_test.pair

let register it =
  it "should recheck a complete pair family under a single bounded inverse"
    (fun () ->
      let variable, escapes, mismatch =
        Rename_fixture_test.(variable, escapes, mismatch)
      in
      let st = Term.create () in
      st.call_inference <- Term.Lossy;
      let original, _, first, _ = pair st in
      let info = { original with Term.parameters = 4 } in
      let data =
        Term.add_global st ~name:"Family"
          ~type_:(Term.Sort (Term.Universe (Term.Def Term.level_zero)))
          ~type_value:set_value (Term.Datatype info)
      in
      let target = Term.fresh_meta st in
      let call result = Term.VCall (first, spine [ variable 0 ], result) in
      let relation x y = call (Term.VRigid (1, spine [ x; y ])) in
      let next x = call (Term.VLevel (0, [ (x, 1) ])) in
      let p = Term.explicit "x" in
      let x = variable 1 and y = variable 2 in
      let family ?(binder = p) domain image =
        let closure = { Term.env = cells [ image ]; body = Term.Var 1 } in
        let pi = call (Term.VPi (binder, domain, closure)) in
        call (Term.VDef (data, spine [ x; next x; x; pi ]))
      in
      let read value =
        Term.restore_depth st 0;
        Rename.rename st target 2 3 [ (1, 0); (2, 1) ] value
      in
      let value = family x (relation x y) in
      let recover () = read value in
      let apply f x = Term.App (f, x) in
      let a = Term.Var 1 and b = Term.Var 2 in
      let body = apply (apply b b) a in
      let successor = apply (Term.Def Term.level_suc) a in
      let expected =
        apply
          (apply (apply (apply (Term.Def data) a) successor) a)
          (Term.Pi (p, a, body))
      in
      let before = st.fuel in
      assert_eq ~expected (recover ());
      let spent = before - st.fuel in
      assert_eq ~expected:0 (Term.depth st);
      escapes (fun () -> read (next (variable 0)));
      escapes (fun () -> read (next (Term.VFlex (target, []))));
      escapes (fun () -> read (family (variable 0) (relation x y)));
      escapes (fun () -> read (family x (relation x (variable 0))));
      mismatch (fun () ->
          read (family x (relation x (Term.VFlex (target, [])))));
      escapes (fun () ->
          read (family ~binder:{ p with erased = true } x (relation x y)));
      info.eta <- false;
      escapes recover;
      info.eta <- true;
      let faces = st.faces in
      st.faces <- { faces with path = first };
      escapes recover;
      st.faces <- faces;
      Eval.with_operand_capture st ~quotation:Term.erased ~return:None
        (fun () -> escapes recover);
      let rule =
        Term.add_rewrite_rule st
          {
            Term.proof = Term.erased;
            head = first;
            uninvertible = true;
            patterns = [ Term.Rewrite_variable 0 ];
            arity = 1;
            variables = 1;
            rhs = Term.Var 0;
          }
      in
      Term.activate_rewrite_rules st [ rule ];
      escapes recover;
      Term.activate_rewrite_rules st [];
      let rec tree depth =
        if depth = 0 then x
        else
          let child = tree (depth - 1) in
          relation child (relation x child)
      in
      ignore (read (family x (tree 4)));
      escapes (fun () -> read (family x (tree 14)));
      st.fuel <- spent - 1;
      Test.raises ~expected:"family retry step budget"
        ~matches:(function
          | Term.Resource_exhausted Term.Steps -> true | _ -> false)
        (fun () -> ignore (recover ()));
      st.fuel <- spent;
      assert_eq ~expected (recover ());
      assert_eq ~expected:0 st.fuel;
      assert_eq ~expected:false (Term.meta_solved st target));
  it "should recover only complete type operators under the pruned inverse"
    (fun () ->
      let variable, escapes, mismatch =
        Rename_fixture_test.(variable, escapes, mismatch)
      in
      let st = Term.create () in
      st.call_inference <- Term.Lossy;
      let _, con, index, snd = pair st in
      let set i = Term.Sort (Term.Universe (Term.Var i)) in
      let binder = Term.explicit "x" in
      let implicit = { binder with Term.visibility = Term.Implicit } in
      let operator level result =
        let type_ =
          Term.Pi
            ( level,
              Term.Def Term.level_type,
              Term.Pi (binder, Term.Def index, Term.Pi (binder, set 1, result))
            )
        in
        Term.add_global st ~name:"F" ~type_ ~type_value:(Eval.eval st [] type_)
          Term.Axiom
      in
      let f = operator implicit (set 2) in
      let target = Term.fresh_meta st in
      let missing = variable 0 in
      let l = variable 1 and i = variable 2 and a = variable 3 in
      let image id args =
        Term.VCall (index, spine [ missing ], Term.VDef (id, spine args))
      in
      let read value =
        Term.restore_depth st 0;
        Rename.rename st target 3 4 [ (1, 0); (2, 1); (3, 2) ] value
      in
      let initial = image f [ l; i; a ] in
      let expected =
        Term.App
          (Term.App (Term.App (Term.Def f, Term.Var 2), Term.Var 1), Term.Var 0)
      in
      let before = st.fuel in
      assert_eq ~expected (read initial);
      let spent = before - st.fuel in
      let reject args = escapes (fun () -> read (image f args)) in
      reject [ l; i ];
      reject [ l; i; a; a ];
      reject [ missing; i; a ];
      reject [ l; missing; a ];
      reject [ l; i; missing ];
      let selected x = Term.VCall (index, spine [ missing ], x) in
      reject [ l; i; selected a ];
      let pair = Term.Def (Term.constructor_info st con).datatype in
      let type_ = Term.Pi (binder, pair, Term.Pi (binder, pair, pair)) in
      let fn = Term.Function { tree = None; constant = None; builtin = None } in
      let head =
        Term.add_global st ~name:"bound" ~type_
          ~type_value:(Eval.eval st [] type_) fn
      in
      let projected p xs =
        let args = Term.EProj (0, p) :: spine xs in
        selected (Term.VBlocked (head, args, Term.undefined head))
      in
      let point = projected index [ i; i ] in
      reject [ l; point; a ];
      (Term.global st head).sealed <- true;
      let x = Term.Var 1 in
      let bound = Term.App (Term.App (Term.Def head, x), x) in
      let point_term = Term.Proj (bound, 0, index) in
      let op = Term.App (Term.Def f, Term.Var 2) in
      assert_eq
        ~expected:(Term.App (Term.App (op, point_term), Term.Var 0))
        (read (image f [ l; point; a ]));
      escapes (fun () -> read point);
      reject [ l; projected index [ i ]; a ];
      reject [ l; projected index [ i; i; i ]; a ];
      reject [ l; projected snd [ i; i ]; a ];
      reject [ l; projected index [ i; missing ]; a ];
      escapes (fun () -> read (selected a));
      mismatch (fun () -> read (image f [ l; i; Term.VFlex (target, []) ]));
      let bad level result =
        let id = operator level result in
        escapes (fun () -> read (image id [ l; i; a ]))
      in
      bad binder (set 2);
      bad { implicit with erased = true } (set 2);
      bad implicit (Term.Sort (Term.Universe (Term.Def Term.level_zero)));
      let global = Term.global st f in
      global.sealed <- true;
      escapes (fun () -> read initial);
      global.sealed <- false;
      escapes (fun () ->
          Term.restore_depth st 0;
          Rename.rename st target 2 4 [ (1, 0); (2, 1) ] initial);
      st.fuel <- spent - 1;
      Test.raises ~expected:"type operator retry budget"
        ~matches:(function
          | Term.Resource_exhausted Term.Steps -> true | _ -> false)
        (fun () -> ignore (read initial));
      st.fuel <- spent;
      assert_eq ~expected (read initial);
      assert_eq ~expected:false (Term.meta_solved st target))
