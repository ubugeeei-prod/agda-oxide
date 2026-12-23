let assert_eq = Test.assert_eq
let cells, spine, set_value = Rename_fixture_test.(cells, spine, set_value)
let pair = Rename_fixture_test.pair

let register it =
  it "should recheck every variable in a pruned section level join" (fun () ->
      let variable, escapes = Rename_fixture_test.(variable, escapes) in
      let st = Term.create () in
      st.call_inference <- Term.Lossy;
      let meta = Term.fresh_meta st in
      let read atoms =
        Term.restore_depth st 0;
        let join = Term.VLevel (0, atoms) in
        let call = Term.VCall (17, spine [ variable 0 ], join) in
        Rename.rename st meta 3 4 [ (1, 1); (2, 0); (3, 2) ] call
      in
      let a = (variable 1, 0) and b = (variable 2, 0) and c = (variable 3, 0) in
      let x = (Term.Var 1, 0) and y = (Term.Var 2, 0) and z = (Term.Var 0, 0) in
      assert_eq ~expected:(Eval.level_term 0 [ x; y ]) (read [ a; b ]);
      assert_eq ~expected:(Eval.level_term 0 [ x; y; z ]) (read [ a; b; c ]);
      escapes (fun () -> read [ a; (variable 0, 0); c ]);
      escapes (fun () -> read [ a; (variable 2, 1) ]);
      escapes (fun () -> read [ a; (Term.VFlex (meta, []), 0) ]);
      escapes (fun () -> read [ a; b; c; a ]);
      st.faces <- { st.faces with path = 17 };
      escapes (fun () -> read [ a; b; c ]));
  it "should recheck a projected opaque pair operation in the surviving scope"
    (fun () ->
      let variable, escapes = Rename_fixture_test.(variable, escapes) in
      let st = Term.create () in
      st.call_inference <- Term.Lossy;
      let meta = Term.fresh_meta st in
      let pair, con, first, second = pair st in
      let data = (Term.constructor_info st con).datatype in
      let binder = Term.explicit "x" in
      let public = Term.Def data in
      let declare binder result =
        let type_ = Term.Pi (binder, public, result) in
        let type_value = Eval.eval st [] type_ in
        let fn =
          Term.Function { tree = None; constant = None; builtin = None }
        in
        let head = Term.add_global st ~name:"closed" ~type_ ~type_value fn in
        (Term.global st head).sealed <- true;
        head
      in
      let head = declare binder public in
      let run id blocker fields =
        Term.restore_depth st 0;
        let image = Term.VBlocked (id, fields, blocker) in
        let call = Term.VCall (head, spine [ variable 0 ], image) in
        Rename.rename st meta 1 2 [ (1, 0) ] call
      in
      let project id field projection argument =
        run id (Term.undefined id)
          (Term.EProj (field, projection) :: spine [ argument ])
      in
      let arg = variable 1 in
      let expected i projection =
        Term.Proj (Term.App (Term.Def head, Term.Var 0), i, projection)
      in
      assert_eq ~expected:(expected 0 first) (project head 0 first arg);
      assert_eq ~expected:(expected 1 second) (project head 1 second arg);
      escapes (fun () -> project head 0 first (variable 0));
      escapes (fun () -> project head 0 first (Term.VFlex (meta, [])));
      escapes (fun () -> project head 0 second arg);
      escapes (fun () -> project head 2 first arg);
      escapes (fun () -> run head meta (Term.EProj (0, first) :: spine [ arg ]));
      escapes (fun () ->
          run head (Term.undefined head) [ Term.EProj (0, first) ]);
      escapes (fun () ->
          run head (Term.undefined head)
            (Term.EProj (0, first) :: spine [ arg; arg ]));
      let reject binder result =
        escapes (fun () -> project (declare binder result) 0 first arg)
      in
      reject { binder with erased = true } public;
      reject { binder with irrelevant = true } public;
      reject { binder with visibility = Term.Implicit } public;
      reject binder (Term.Def first);
      pair.eta <- false;
      escapes (fun () -> project head 0 first arg);
      pair.eta <- true;
      pair.irrelevant.(0) <- true;
      escapes (fun () -> project head 0 first arg);
      pair.irrelevant.(0) <- false;
      (Term.global st head).sealed <- false;
      escapes (fun () -> project head 0 first arg);
      assert_eq ~expected:false (Term.meta_solved st meta));
  it "should recover a projected parameter beside a rebuilt dependent pair"
    (fun () ->
      let st = Term.create () in
      let meta = Term.fresh_meta st in
      let info, constructor, first, second = pair st in
      let field = Term.EProj (0, first) and rest = Term.EProj (1, second) in
      let owner = Term.VRigid (0, []) and other = Term.VRigid (1, []) in
      let target = Term.VRigid (0, [ field; rest ]) in
      let rebuild x y = Term.VCon (constructor, cells [ y; x ]) in
      let nested x = Term.VRigid (1, [ x; rest ]) in
      let right = rebuild (nested field) (nested rest) in
      let left = Term.VRigid (1, [ field ]) in
      let fn =
        Eval.eval st (cells [ other ])
          (Term.Lam
             ( Term.explicit "z",
               Term.App (Term.Proj (Term.Var 1, 0, first), Term.Var 0) ))
      in
      let proof = Term.VRigid (2, spine [ owner ]) in
      let solve ?(arg = proof) ?(x = left) y =
        match
          Rename.sibling_field
            ~projection:(fun _ -> None)
            st meta 3
            (spine [ owner; other; fn; arg; rebuild x y ])
            target
        with
        | Some { arity; body } -> Some (arity, body)
        | None -> None
      in
      assert_eq
        ~expected:
          (Some (5, Term.Proj (Term.Proj (Term.Var 4, 1, second), 0, first)))
        (solve right);
      assert_eq ~expected:None (solve ~arg:owner right);
      assert_eq ~expected:None (solve ~arg:(Term.VFlex (meta, [])) right);
      assert_eq ~expected:None (solve ~x:(Term.VRigid (0, [ field ])) right);
      assert_eq ~expected:None (solve (rebuild (nested rest) (nested field)));
      info.irrelevant.(0) <- true;
      assert_eq ~expected:None (solve right);
      info.irrelevant.(0) <- false;
      info.eta <- false;
      assert_eq ~expected:None (solve right));
  it "should infer a closed type after one field becomes a neutral call"
    (fun () ->
      let st = Term.create () in
      let meta = Term.fresh_meta st in
      let record, constructor, first, second = pair st in
      let data = (Term.constructor_info st constructor).datatype in
      let owner = Term.VRigid (0, []) in
      let neutral = Term.VBlocked (first, spine [ owner ], Term.rigid) in
      let solve id value =
        let tail = Term.VRigid (0, [ Term.EProj (1, id) ]) in
        let arg = Term.VCon (constructor, cells [ tail; neutral ]) in
        match Rename.rename_pattern st meta 1 (spine [ arg ]) value with
        | Some { arity; body } -> Some (arity, body)
        | None -> None
      in
      let closed = Term.VDef (data, []) in
      assert_eq ~expected:(Some (1, Term.Def data)) (solve second closed);
      let witness = Term.VCon (constructor, cells [ closed; closed ]) in
      let field = Term.Def data in
      assert_eq
        ~expected:
          (Some (1, Term.App (Term.App (Term.Con constructor, field), field)))
        (solve second witness);
      let zero = Term.VLevel (0, []) in
      assert_eq ~expected:(Some (1, Eval.quote st 0 zero)) (solve second zero);
      Test.raises ~expected:"Exit"
        ~matches:(function Exit -> true | _ -> false)
        (fun () -> ignore (solve second (Term.VDef (data, spine [ owner ]))));
      st.depth <- 0;
      assert_eq ~expected:None (solve first closed);
      let projection i id = Term.VRigid (0, [ Term.EProj (i, id) ]) in
      assert_eq
        ~expected:(Some (1, Term.Proj (Term.Var 0, 1, second)))
        (solve second (projection 1 second));
      let escapes value =
        Test.raises ~expected:"Exit"
          ~matches:(function Exit -> true | _ -> false)
          (fun () -> ignore (solve second value));
        st.depth <- 0
      in
      escapes owner;
      escapes (projection 0 first);
      record.irrelevant.(0) <- true;
      assert_eq ~expected:None (solve second closed));
  it "should read a distinct field without reusing the projected argument"
    (fun () ->
      let st = Term.create () in
      let meta = Term.fresh_meta st in
      let owner = Term.VRigid (0, []) and other = Term.VRigid (1, []) in
      let record, constructor, first, second = pair st in
      let projection id =
        if id = first then
          Some ((Term.constructor_info st constructor).datatype, 0)
        else None
      in
      let field = Term.EProj (0, first) in
      let projected = Term.VRigid (0, [ field ]) in
      let solve result =
        match
          Rename.sibling_field ~projection st meta 2
            (spine [ owner; other; projected ])
            result
        with
        | Some { arity; body } -> Some (arity, body)
        | None -> None
      in
      let call argument =
        Term.VRigid
          ( 0,
            Term.EApp { Term.operand_raw = argument }
            :: [ Term.EProj (1, second) ] )
      in
      assert_eq
        ~expected:
          (Some (3, Term.App (Term.Proj (Term.Var 2, 1, second), Term.Var 1)))
        (solve (call other));
      assert_eq ~expected:None (solve projected);
      List.iter
        (fun arg ->
          Rename_fixture_test.escapes (fun () ->
              snd (Option.get (solve (call arg)))))
        [ owner; projected ];
      record.irrelevant.(1) <- true;
      assert_eq ~expected:None (solve (call other));
      record.irrelevant.(1) <- false;
      record.eta <- false;
      assert_eq ~expected:None (solve (call other)));
  it "should invert exact eta expansions of variables and projections"
    (fun () ->
      let st = Term.create () in
      let meta = Term.fresh_meta st in
      let receiver = Term.VRigid (0, []) and other = Term.VRigid (1, []) in
      let projected = Term.VRigid (0, [ Term.EProj (0, 13) ]) in
      let explicit = Term.explicit "i" in
      let expand ?(binder = explicit) ?(env = cells [ other; receiver ]) n i =
        let body = Term.App (Term.Proj (Term.Var n, 0, 13), Term.Var i) in
        Term.VLam (binder, { Term.env; body })
      in
      let eta = expand 2 0 in
      let solve arguments result =
        match Rename.rename_pattern st meta 2 (spine arguments) result with
        | Some { arity; body } -> Some (arity, body)
        | None -> None
      in
      assert_eq
        ~expected:(Some (2, Term.Var 0))
        (solve [ other; eta ] projected);
      let reject args = assert_eq ~expected:None (solve args other) in
      let direct ?(binder = explicit) n i =
        let body = Term.App (Term.Var n, Term.Var i) in
        Term.VLam (binder, { Term.env = cells [ other; receiver ]; body })
      in
      assert_eq
        ~expected:(Some (2, Term.Var 0))
        (solve [ other; direct 2 0 ] receiver);
      reject [ other; direct 0 0 ];
      reject [ other; direct 2 1 ];
      reject [ other; direct ~binder:{ explicit with erased = true } 2 0 ];
      reject [ other; direct ~binder:{ explicit with irrelevant = true } 2 0 ];
      reject [ other; projected; direct 2 0 ];
      reject [ other; expand 0 0 ];
      reject [ other; expand 2 1 ];
      reject [ other; expand ~binder:{ explicit with erased = true } 2 0 ];
      reject [ other; expand ~binder:{ explicit with irrelevant = true } 2 0 ];
      reject [ other; expand ~env:(cells [ projected ]) 1 0 ];
      reject [ other; projected; eta ];
      reject [ other; receiver; eta ];
      reject [ other; eta; receiver ];
      Rename_fixture_test.escapes (fun () ->
          match solve [ other; eta ] receiver with
          | Some (_, body) -> body
          | None -> Test.fail "the eta projection was not inverted"));
  it "should invert the surviving projections of a refined nested eta pair"
    (fun () ->
      let st = Term.create () in
      let record, constructor, first, second = pair st in
      let outer_first source =
        Term.VRigid (source, [ Term.EProj (0, first) ])
      in
      let suffix = [ Term.EProj (1, second); Term.EProj (1, second) ] in
      let pack x y = Term.VCon (constructor, cells [ y; x ]) in
      let argument alias =
        pack (outer_first 0)
          (pack (outer_first alias) (Term.VRigid (0, suffix)))
      in
      let meta = Term.fresh_meta st in
      let solve arguments =
        let target = Term.VRigid (0, Term.EProj (0, first) :: suffix) in
        match Rename.rename_pattern st meta 2 (spine arguments) target with
        | Some { arity; body } -> Some (arity, body)
        | None -> None
      in
      let projected =
        Term.Proj (Term.Proj (Term.Var 0, 1, second), 1, second)
      in
      assert_eq
        ~expected:(Some (1, Term.Proj (projected, 0, first)))
        (solve [ argument 0 ]);
      assert_eq ~expected:None (solve [ argument 1 ]);
      assert_eq ~expected:None (solve [ Term.VRigid (0, []); argument 0 ]);
      record.eta <- false;
      assert_eq ~expected:None (solve [ argument 0 ]));
  it "should recover the exact parameter and path through nested eta pairs"
    (fun () ->
      let st = Term.create () in
      let _, constructor, first, second = pair st in
      let v = Rename_fixture_test.variable in
      let pack x y = Term.VCon (constructor, cells [ y; x ]) in
      let meta = Term.fresh_meta st in
      let solve tree target =
        let args = spine [ v 30; tree; v 31 ] in
        match Rename.rename_pattern st meta 32 args target with
        | Some { body; _ } -> Some body
        | None -> None
      in
      let fst t = Term.Proj (t, 0, first)
      and snd t = Term.Proj (t, 1, second) in
      let root = Term.Var 1 in
      let tree = pack (pack (v 0) (pack (v 1) (v 2))) (pack (v 3) (v 4)) in
      assert_eq ~expected:(Some (fst (snd (fst root)))) (solve tree (v 1));
      assert_eq ~expected:(Some (snd (snd (fst root)))) (solve tree (v 2));
      assert_eq ~expected:(Some (fst (snd root))) (solve tree (v 3));
      let rec chain n join base =
        if n = 0 then base else join n (chain (n - 1) join base)
      in
      let left n = chain n (fun i t -> pack t (v i)) (v 0) in
      let right n = chain n (fun i t -> pack (v i) t) (v 0) in
      let projected proj = Some (chain 16 (fun _ t -> proj t) root) in
      assert_eq ~expected:(projected fst) (solve (left 16) (v 0));
      assert_eq ~expected:(projected snd) (solve (right 16) (v 0));
      assert_eq ~expected:None (solve (left 17) (v 0));
      assert_eq ~expected:None (solve (right 17) (v 0)));
  it "should require fresh bare leaves in bounded trees of the same pair"
    (fun () ->
      let st = Term.create () in
      let record, constructor, first, _ = pair st in
      let v = Rename_fixture_test.variable in
      let pack x y = Term.VCon (constructor, cells [ y; x ]) in
      let invert args =
        match Rename.invert st (spine args) with
        | Some _ -> true
        | None -> false
      in
      let tree x = pack (v 0) (pack (pack (v 1) x) (v 2)) in
      let reject args = assert_eq ~expected:false (invert args) in
      reject [ tree (v 0) ];
      reject [ tree (v 1) ];
      reject [ v 3; tree (v 3) ];
      let projection = Term.VRigid (3, [ Term.EProj (0, first) ]) in
      reject [ projection; tree (v 3) ];
      reject [ tree projection ];
      reject [ tree (Term.VCon (first, cells [ v 3; v 4 ])) ];
      reject [ tree (Term.VCon (constructor, cells [ v 3 ])) ];
      let rec balanced start size =
        if size = 1 then v start
        else
          let left = size / 2 in
          pack (balanced start left) (balanced (start + left) (size - left))
      in
      assert_eq ~expected:true (invert [ pack (v 0) (balanced 1 65) ]);
      reject [ pack (v 0) (balanced 1 66) ];
      let valid = [ tree (v 3) ] in
      Eval.with_operand_capture st ~quotation:Term.erased ~return:None
        (fun () -> reject valid);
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
      reject valid;
      Term.activate_rewrite_rules st [];
      let before = st.fuel in
      assert_eq ~expected:true (invert valid);
      let steps = before - st.fuel in
      st.fuel <- steps - 1;
      Test.raises ~expected:"step budget"
        ~matches:(function
          | Term.Resource_exhausted Term.Steps -> true | _ -> false)
        (fun () -> ignore (invert valid));
      st.fuel <- steps;
      assert_eq ~expected:true (invert valid);
      assert_eq ~expected:0 st.fuel;
      st.fuel <- 1000;
      record.irrelevant.(0) <- true;
      reject valid;
      record.irrelevant.(0) <- false;
      record.eta <- false;
      reject valid)
