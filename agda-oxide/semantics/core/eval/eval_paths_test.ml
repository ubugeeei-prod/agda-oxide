let require, equal_int, fail, assert_eq =
  Test.(require, equal_int, fail, assert_eq)

let cells, set, add, datatype, complete =
  Eval_fixture_test.(cells, set, add, datatype, complete)

let install, function_, transport_fixture, glue_fixture =
  Eval_fixture_test.(install, function_, transport_fixture, glue_fixture)

let register it =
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
      let at_point params =
        let args = params @ [ Term.Var 1; point ] in
        let body =
          List.fold_left
            (fun fn x -> Term.App (fn, x))
            (Term.Def path_elim) args
        in
        Term.VLam (b, { Term.env = cells [ path ]; body })
      in
      keep (at_point [ set; zero; one ]);
      keep (at_point [ set; set; set; zero; one ]);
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
  it "should keep a retained path call under its eliminator in the interior"
    (fun () ->
      let check eval_mode =
        let st = Term.create ~eval_mode () in
        let id, call, zero, one = path_fixture st in
        let pair = add st "pair" set Term.Axiom in
        let line = add st "line" set (function_ ()) in
        let pair_at =
          Term.App (Term.App (Term.Def pair, Term.Var 1), Term.Var 0)
        in
        install st line
          (Term.Bind (Term.Body (Term.Lam (Term.explicit "i", pair_at))));
        let x = Term.VRigid (0, []) and i = Term.VRigid (1, []) in
        let level = Term.Def Term.level_zero in
        let term =
          call level set zero one
            (Term.App (Term.Def line, Term.Var 1))
            (Term.Var 0)
        in
        let image = Eval.eval st (cells [ i; x ]) pair_at in
        let run mode =
          st.Term.call_inference <- mode;
          Eval.eval st (cells [ i; x ]) term
        in
        assert_eq ~expected:image (run Term.Unique);
        let retained = run Term.Lossy in
        (match retained with
        | Term.VCall
            ( head,
              [
                Term.EApp point;
                Term.EApp path;
                Term.EApp right;
                Term.EApp left;
                _;
                _;
              ],
              result )
          when head = id -> (
            let read cell = Eval.force_operand st cell in
            assert_eq ~expected:i (read point);
            assert_eq ~expected:(Eval.eval st [] zero) (read left);
            assert_eq ~expected:(Eval.eval st [] one) (read right);
            assert_eq ~expected:image (Eval.force st result);
            match read path with
            | Term.VCall (callee, _, _) -> equal_int ~expected:line callee
            | _ -> fail "lost the retained path call")
        | _ -> fail "lost the path eliminator");
        assert_eq ~expected:image (Eval.force st retained);
        assert_eq ~expected:(Eval.quote st 2 image) (Eval.quote st 2 retained);
        (* Rereading the folded eliminator at an endpoint skips the path. *)
        let before = Term.remaining_steps st in
        assert_eq ~expected:(Eval.eval st [] zero)
          (Eval.eval st (cells [ Eval.eval st [] zero; x ]) term);
        equal_int ~expected:1 (before - Term.remaining_steps st);
        (* A primitive application with checked arguments keeps it too. *)
        let applied =
          Eval.apply_global st id
            [
              Eval.eval st [] level;
              Eval.eval st [] set;
              Eval.eval st [] zero;
              Eval.eval st [] one;
              Eval.eval st
                (cells [ i; x ])
                (Term.App (Term.Def line, Term.Var 1));
              i;
            ]
        in
        (match applied with
        | Term.VCall (head, _, _) -> equal_int ~expected:id head
        | _ -> fail "lost the primitive path eliminator");
        assert_eq ~expected:image (Eval.force st applied);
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
        [ Term.Reference; Term.Projection; Term.Cached; Term.Native ])
