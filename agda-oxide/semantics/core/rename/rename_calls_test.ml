let assert_eq = Test.assert_eq
let variable, spine = Rename_fixture_test.(variable, spine)

(* A call returns its last argument applied to [copies] copies of itself. *)
let last ?(copies = 0) st width =
  let set = Term.Sort (Term.Universe (Term.Def Term.level_zero)) in
  let rec bind n type_ tree =
    if n = 0 then
      Term.add_global st ~name:"last" ~type_ ~type_value:(Eval.eval st [] type_)
        (Term.Function
           { Term.tree = Some tree; constant = None; builtin = None })
    else bind (n - 1) (Term.Pi (Term.explicit "x", set, type_)) (Term.Bind tree)
  in
  let body =
    List.fold_left
      (fun f _ -> Term.App (f, Term.Var 0))
      (Term.Var 0) (List.init copies Fun.id)
  in
  bind width set (Term.Body body)

let register it =
  it
    "should keep completed wide calls that fit and are smaller than their image"
    (fun () ->
      let check eval_mode width =
        let st = Term.create ~eval_mode () in
        st.call_inference <- Term.Unique;
        st.retain_calls <- true;
        let id = last st width in
        let wide = last ~copies:40 st width in
        let target = Term.fresh_meta st in
        let x = variable 1 in
        let rest = List.init (width - 1) (fun _ -> x) in
        let copy ?(image = x) first =
          let value = Term.VCall (id, spine (first :: rest), image) in
          Rename.rename st target 1 2 [ (1, 0) ] value
        in
        let result = Term.Var 0 in
        (* An application of [x] to [n] copies of itself has [n + 1] nodes. *)
        let applied n = Term.VRigid (1, spine (List.init n (fun _ -> x))) in
        let written n =
          List.fold_left
            (fun f _ -> Term.App (f, result))
            result (List.init n Fun.id)
        in
        assert_eq ~expected:(written 40) (copy ~image:(applied 40) x);
        st.scope.completed_globals <- Term.global_count st;
        let expected =
          if width = 4 || width = 33 then written 40
          else
            List.fold_left
              (fun f _ -> Term.App (f, result))
              (Term.Def id) (x :: rest)
        in
        assert_eq ~expected (copy ~image:(applied 40) x);
        (* The name has [width + 1] nodes. A smaller image replaces it. *)
        assert_eq ~expected:result (copy x);
        assert_eq
          ~expected:(written (width - 1))
          (copy ~image:(applied (width - 1)) x);
        if width = 5 || width = 32 then
          assert_eq ~expected (copy ~image:(applied width) x);
        let deferred id first =
          let arguments = spine (first :: rest) in
          let reduct = Atomic.make None in
          let image = Term.VPending { callee = id; arguments; reduct } in
          Term.VCall (id, arguments, image)
        in
        let full ?(id = wide) first =
          Rename.rename_full st target 2 (deferred id first)
        in
        let ready = Term.VCall (wide, spine (x :: rest), applied 40) in
        assert_eq ~expected:(written 40) (Rename.rename_full st target 2 ready);
        (* A computed image of 41 nodes is copied under a sparse inverse. *)
        assert_eq ~expected:(written 40)
          (Rename.rename st target 1 2 [ (1, 0) ] (deferred wide x));
        let expected =
          if width = 4 || width = 33 then written 40
          else
            List.fold_left
              (fun f _ -> Term.App (f, result))
              (Term.Def wide) (x :: rest)
        in
        assert_eq ~expected (full x);
        assert_eq ~expected:result (full ~id x);
        assert_eq ~expected:(written 40) (full (variable 2));
        assert_eq ~expected:(written 40) (full (Term.VFlex (target, [])));
        (if width = 5 then
           let indices = 1 :: List.map (fun _ -> 0) rest in
           let expected =
             List.fold_left
               (fun f i -> Term.App (f, Term.Var i))
               (Term.Def wide) indices
           in
           assert_eq ~expected (full (variable 0)));
        let image = applied 40 in
        assert_eq ~expected:(written 40) (copy ~image (variable 0));
        assert_eq ~expected:(written 40) (copy ~image (Term.VFlex (target, [])));
        st.scope.reading_endpoint <- true;
        assert_eq ~expected:(written 40) (copy ~image x);
        assert_eq ~expected:(written 40) (full x);
        assert_eq ~expected:0 st.depth
      in
      List.iter
        (fun mode -> List.iter (check mode) [ 4; 5; 32; 33 ])
        [ Term.Reference; Term.Cached; Term.Native; Term.Projection ]);
  it "should keep a large projected result folded under the full inverse"
    (fun () ->
      let st = Term.create () in
      st.call_inference <- Term.Unique;
      st.retain_calls <- true;
      let _, _, first, _ = Rename_fixture_test.pair st in
      let id = last st 5 in
      st.scope.completed_globals <- Term.global_count st;
      let x = variable 0 in
      let field = Term.VRigid (1, [ Term.EProj (0, first) ]) in
      let call image = Term.VCall (id, spine [ x; x; x; x; field ], image) in
      let copies = List.init 8 (fun _ -> x) in
      let large = Term.VRigid (1, Term.EProj (0, first) :: spine copies) in
      let read value = Rename.rename_full st (Term.fresh_meta st) 2 value in
      let prefix =
        List.fold_left
          (fun f _ -> Term.App (f, Term.Var 1))
          (Term.Def id) [ x; x; x; x ]
      in
      let expected = Term.App (prefix, Term.Proj (Term.Var 0, 0, first)) in
      assert_eq ~expected (read (call large));
      assert_eq ~expected:(Term.Proj (Term.Var 0, 0, first)) (read (call field));
      assert_eq ~expected:0 st.depth)
