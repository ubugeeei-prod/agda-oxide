let require, equal_int, raises, fail, assert_eq =
  Test.(require, equal_int, raises, fail, assert_eq)

let set, set_value, eval, variable =
  Unify_fixture_test.(set, set_value, eval, variable)

let mismatch = Unify_fixture_test.mismatch
let interval = Unify_fixture_test.interval

let register it =
  it "should infer constant path types only from the earlier context" (fun () ->
      let st = Term.create () in
      let zero, one, _, _, negate = interval st in
      let path =
        Term.add_global st ~name:"PathP" ~type_:set ~type_value:set_value
          Term.Axiom
      in
      st.faces <- { st.faces with path };
      let x = variable 0 and y = variable 1 and i = variable 2 in
      let args point = Term.spine_of [ x; y; point ] in
      let check family left right expected =
        let value =
          Term.VDef
            (path, Term.spine_of [ Term.zero_level; family; left; right ])
        in
        let meta = Term.fresh_meta st in
        assert_eq ~expected
          (Unify.Metavariables.assign st 3 meta (args (negate i)) value);
        assert_eq ~expected (Term.meta_solved st meta);
        if expected then
          List.iter
            (fun point ->
              let actual = Eval.force st (Term.VFlex (meta, args point)) in
              assert_eq ~expected:true (Unify.convertible st 3 value actual))
            [ zero; one; i ]
      in
      check set_value x y true;
      check set_value x i false;
      check set_value i y false;
      check i x y false);
  it "should sleep only while a projected path cannot be assigned" (fun () ->
      let check trailing =
        let st = Term.create () in
        let add name definition =
          Term.add_global st ~name ~type_:set ~type_value:set_value definition
        in
        let zero = add "i0" (Term.Primitive Term.Interval_zero)
        and one = add "i1" (Term.Primitive Term.Interval_one)
        and op = add "apply" (Term.Primitive Term.Path_apply)
        and field = add "fst" Term.Axiom in
        let endpoints = { Term.zero; Term.one; Term.min = -1; Term.max = -1 } in
        st.Term.faces <-
          {
            st.faces with
            Term.endpoints;
            Term.path_elim = op;
            Term.path = add "PathP" Term.Axiom;
          };
        let wrong = add "wrong" Term.Axiom in
        let m = Term.fresh_meta st in
        let p =
          if trailing then variable 0
          else Term.VRigid (0, [ Term.EProj (0, field) ])
        in
        let at path =
          let v =
            Eval.apply_global st op
              [
                Term.zero_level;
                set_value;
                variable 1;
                variable 2;
                path;
                variable 3;
              ]
          in
          if trailing then Eval.project st v 0 field else v
        in
        let blocked =
          at (Term.VFlex (m, [ Term.EApp { Term.operand_raw = p } ]))
        and neutral = at p in
        if trailing then Unify.equate st 4 blocked neutral
        else Unify.equate st 4 neutral blocked;
        let original = List.hd (Term.postponed st) in
        assert_eq ~expected:true (Unify.waits_on_path st original);
        (if not trailing then
           (* An argument that could become a bare variable must be
             reconsidered even when the path itself remains unsolved. *)
           let arg = Term.VFlex (Term.fresh_meta st, []) in
           let open_path =
             at (Term.VFlex (m, [ Term.EApp { Term.operand_raw = arg } ]))
           in
           assert_eq ~expected:false
             (Unify.waits_on_path st { original with Term.right = open_path }));
        let solve body =
          Unify.equate st 0
            (Term.VFlex (m, []))
            (eval st [] (Term.Lam (Term.explicit "p", body)))
        in
        assert_eq ~expected:Unify.Different
          (Unify.trial ~commit:false st (fun () ->
               solve (Term.Def wrong);
               Unify.wake st));
        assert_eq ~expected:false (Term.meta_solved st m);
        assert_eq ~expected:None (Unify.retry st);
        require
          (List.hd (Term.postponed st) == original)
          "rebuilt a sleeping equation";
        solve (Term.Var 0);
        assert_eq ~expected:false (Unify.waits_on_path st original);
        assert_eq ~expected:None (Unify.retry st);
        assert_eq ~expected:[] (Term.postponed st)
      in
      List.iter check [ false; true ]);
  it "should roll back a reflected path if either endpoint disagrees" (fun () ->
      let st = Term.create () in
      let add name definition =
        Term.add_global st ~name ~type_:set ~type_value:set_value definition
      in
      let zero = add "i0" (Term.Primitive Term.Interval_zero) in
      let one = add "i1" (Term.Primitive Term.Interval_one) in
      let endpoints = { Term.zero; Term.one; Term.min = -1; Term.max = -1 } in
      let neg = add "neg" (Term.Primitive (Term.Interval_negation endpoints)) in
      let path_elim = add "apply" (Term.Primitive Term.Path_apply) in
      st.Term.faces <-
        {
          st.faces with
          Term.endpoints;
          Term.path = add "PathP" Term.Axiom;
          Term.path_elim;
        };
      let x = variable 0 and y = variable 1 in
      let p = variable 2 and i = variable 3 in
      let family =
        Term.VLam
          ( Term.explicit "_",
            { Term.env = []; Term.body = Term.Def (add "A" Term.Axiom) } )
      in
      let at left right path point =
        [ Term.zero_level; family; left; right; path; point ]
      in
      let rhs = Eval.apply_global st path_elim (at x y p i) in
      let reversed = Eval.apply_global st neg [ i ] in
      let meta = Term.fresh_meta st in
      let hole = Term.VFlex (meta, Term.spine_of [ x; y; p ]) in
      (* Solving ?q (~ i) = p i requires ?q to start at y and end at x. *)
      let solve ?(level = 4) ?(target = rhs) left right =
        Unify.assign_path st level
          (Term.spine_of (at left right hole reversed))
          target
      in
      let reject left right =
        assert_eq ~expected:false (solve left right);
        assert_eq ~expected:false (Term.meta_solved st meta);
        equal_int ~expected:0 st.solved;
        assert_eq ~expected:[] (Term.postponed st)
      in
      reject x x;
      reject y y;
      assert_eq ~expected:false (solve ~level:6 x y);
      let escaping = Eval.apply_global st path_elim (at x y p (variable 4)) in
      assert_eq ~expected:false (solve ~level:6 ~target:escaping y x);
      assert_eq ~expected:false (Term.meta_solved st meta);
      assert_eq ~expected:Unify.Fits
        (Unify.trial ~commit:false st (fun () ->
             assert_eq ~expected:true (solve ~level:6 y x)));
      assert_eq ~expected:false (Term.meta_solved st meta);
      assert_eq ~expected:true (solve y x);
      let solution = Eval.force st hole in
      assert_eq ~expected:y (Eval.apply st solution (Term.VDef (zero, [])));
      assert_eq ~expected:x (Eval.apply st solution (Term.VDef (one, []))));
  let transport st =
    let add name definition =
      Term.add_global st ~name ~type_:set ~type_value:set_value definition
    in
    let zero = add "i0" (Term.Primitive Term.Interval_zero) in
    let one = add "i1" (Term.Primitive Term.Interval_one) in
    let endpoints = { Term.zero; Term.one; Term.min = -1; Term.max = -1 } in
    let names = { Term.interval = -1; Term.endpoints; Term.negation = -1 } in
    let transp =
      add "transport" (Term.Primitive (Term.Kan (Term.Transport, names)))
    in
    st.Term.faces <- { st.faces with Term.path = add "Path" Term.Axiom };
    let call ?(face = zero) ?(base = 2) level body =
      let line =
        Term.VLam
          ( Term.explicit "i",
            { Term.env = [ { Term.operand_raw = variable level } ]; Term.body }
          )
      in
      Term.VDef
        ( transp,
          Term.spine_of
            [ Term.zero_level; line; Term.VDef (face, []); variable base ] )
    in
    (call, one, add "F" Term.Axiom, add "A" Term.Axiom)
  in
  it
    "should compare shared transport syntax only under matching rigid \
     substitutions" (fun () ->
      let st = Term.create ~eval_mode:Term.Native ~max_steps:100000 () in
      let call, one, f, a = transport st in
      let rec tree n =
        if n = 0 then Term.Var 1
        else
          let child = tree (n - 1) in
          Term.App (Term.App (Term.Def f, child), child)
      in
      let check = Unify.equate st 4 in
      check (call 0 (tree 18)) (call 0 (tree 18));
      mismatch (fun () -> check (call 0 (Term.Var 1)) (call 1 (Term.Var 1)));
      mismatch (fun () -> check (call 0 (Term.Var 1)) (call 0 (Term.Def a)));
      mismatch (fun () ->
          check (call 0 (Term.Var 1)) (call ~base:3 0 (Term.Var 1)));
      mismatch (fun () ->
          check (call 0 (Term.Var 1)) (call ~face:one 0 (Term.Var 1)));
      let b = Term.explicit "x" in
      let pi binder = call 0 (Term.Pi (binder, Term.Def a, Term.Def a)) in
      mismatch (fun () -> check (pi b) (pi { b with Term.erased = true }));
      mismatch (fun () -> check (pi b) (pi { b with Term.irrelevant = true }));
      let hole = Term.fresh_meta st in
      check (call 0 (Term.Meta hole)) (call 0 (Term.Def a));
      assert_eq
        ~expected:(Term.VDef (a, []))
        (Eval.force st (Term.VFlex (hole, [])));
      st.Term.fuel <- 2;
      raises ~expected:"step limit"
        ~matches:(function
          | Term.Resource_exhausted Term.Steps -> true | _ -> false)
        (fun () -> check (call 0 (tree 4)) (call 0 (tree 4))));
  it
    "should read projected families in the current solution state after \
     rollback" (fun () ->
      let check eval_mode =
        let st = Term.create ~eval_mode () in
        let call, _, f, a = transport st in
        let project field = function
          | Term.VDef (id, spine) ->
              Term.VDef (id, Term.EProj (field, f) :: Term.EProj (1, f) :: spine)
          | _ -> fail "missing transport"
        in
        let hole = Term.fresh_meta st in
        let left = project 0 (call 0 (Term.Meta hole))
        and right = project 0 (call 1 (Term.Def a)) in
        let trial id =
          Unify.trial ~commit:false st (fun () ->
              Unify.set_solution st hole (Term.VDef (id, []));
              Unify.equate st 4 left right)
        in
        assert_eq ~expected:Unify.Fits (trial a);
        assert_eq ~expected:Unify.Different (trial f);
        assert_eq ~expected:false (Term.meta_solved st hole);
        mismatch (fun () ->
            Unify.equate st 4 right (project 1 (call 1 (Term.Def a))));
        Unify.equate st 4 left right;
        assert_eq
          ~expected:(Term.VDef (a, []))
          (Eval.force st (Term.VFlex (hole, [])))
      in
      List.iter check [ Term.Reference; Term.Cached; Term.Native ]);
  it "should retain ordinary family comparisons during capture and rewriting"
    (fun () ->
      let st = Term.create ~eval_mode:Term.Native () in
      let call, _, f, a = transport st in
      let compare () =
        let line () = call 0 (Term.App (Term.Def f, Term.Def a)) in
        let before = st.Term.fuel in
        Unify.equate st 4 (line ()) (line ());
        before - st.fuel
      in
      let direct = compare () in
      let captured =
        Eval.with_operand_capture st ~quotation:Term.erased ~return:None compare
      in
      require (captured > direct) "capture skipped opening the families";
      let rule =
        Term.add_rewrite_rule st
          {
            Term.proof = Term.erased;
            Term.head = a;
            Term.uninvertible = true;
            Term.patterns = [ Term.Rewrite_variable 0 ];
            Term.arity = 1;
            Term.variables = 1;
            Term.rhs = Term.Var 0;
          }
      in
      Term.activate_rewrite_rules st [ rule ];
      equal_int ~expected:captured (compare ()));
  it "should compare distinct copies of each endpoint in one step" (fun () ->
      let st = Term.create ~max_steps:2 () in
      let zero, one, _, _, _ = interval st in
      let copy = function
        | Term.VDef (i, []) -> Term.VDef (Sys.opaque_identity i, [])
        | _ -> fail "expected an endpoint"
      in
      Unify.equate st 0 zero (copy zero);
      assert_eq ~expected:true (Unify.convertible st 0 (copy one) one);
      equal_int ~expected:0 (Term.remaining_steps st);
      equal_int ~expected:0 (Term.depth st))
