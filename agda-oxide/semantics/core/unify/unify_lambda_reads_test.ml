let require, equal_int, raises, fail, assert_eq =
  Test.(require, equal_int, raises, fail, assert_eq)

let cells, set, set_value, variable =
  Unify_fixture_test.(cells, set, set_value, variable)

let function_of = Unify_fixture_test.function_of

let register it =
  it "should apply a solved spine once when lossy comparison falls back"
    (fun () ->
      let check eval_mode inference copies =
        let st = Term.create ~eval_mode () in
        st.call_inference <- inference;
        let binder = Term.explicit "x" in
        let id =
          function_of st "identity"
            (Term.Pi (binder, set, set))
            (Term.Bind (Term.Body (Term.Var 0)))
        in
        let body = Term.App (Term.Def id, Term.Var 0) in
        let solution = Term.VLam (binder, { Term.env = []; body }) in
        let meta = Term.fresh_meta st in
        Unify.set_solution st meta solution;
        let spine = Term.spine_of [ variable 0 ] in
        let flex = Term.VFlex (meta, spine) in
        let before = st.fuel in
        let exposed = Eval.apply_spine st solution spine in
        let cost = before - st.fuel in
        require (cost > 0) "expected a charged application";
        let compare left right =
          let start = st.fuel in
          Unify.equate st 2 left right;
          equal_int ~expected:0 (Term.depth st);
          start - st.fuel
        in
        let expected = compare exposed (variable 0) + (copies * cost) in
        equal_int ~expected (compare flex (variable 0));
        equal_int ~expected (compare (variable 0) flex);
        Unify_fixture_test.mismatch (fun () ->
            Unify.equate st 2 flex (variable 1));
        assert_eq ~expected:[] (Term.postponed st)
      in
      List.iter
        (fun mode ->
          check mode Term.Lossy 1;
          check mode (Term.Marked Term.Inference_ids.empty) 2;
          check mode Term.Unique 1)
        [ Term.Reference; Term.Cached; Term.Projection; Term.Native ]);
  (* A partial call with a large prefix followed by two copies of a
     lambda pair. The sides have different code, and each copy has a
     newly constructed environment. Equal neighbors are compared once, so no
     tree repeats a node. *)
  let inspect_lambdas st ?(lossy = false) ?(call_arguments = fun _ -> None)
      ?(path = true) ?(first = Fun.id) ?(wrap = Fun.id) ?(height = 13)
      ?(prefix_size = 9) build =
    let rec tree n leaf =
      if n = 0 then
        match leaf with
        | Term.VRigid (x, spine) -> Term.VRigid (Sys.opaque_identity x, spine)
        | leaf -> leaf
      else
        let child () = Term.EApp { Term.operand_raw = tree (n - 1) leaf } in
        Term.VRigid (0, [ child (); child () ])
    in
    let prefix () =
      let root () = tree height (variable (Sys.opaque_identity 1)) in
      List.init prefix_size (fun _ -> Term.EApp { Term.operand_raw = root () })
    in
    let binder = Term.explicit "x" in
    let left v =
      Term.VLam
        ( binder,
          { Term.body = Term.Var 1; Term.env = [ { Term.operand_raw = v } ] } )
    in
    let right v =
      Term.VLam
        ( binder,
          {
            Term.body = Term.Var 2;
            Term.env =
              [ { Term.operand_raw = variable 1 }; { Term.operand_raw = v } ];
          } )
    in
    let x, y, z = build (tree height) in
    let arguments f a b =
      Term.EApp { Term.operand_raw = wrap (f b) }
      :: Term.EApp { Term.operand_raw = first (f a) }
      :: prefix ()
    in
    let ls = arguments left x x and rs = arguments right y z in
    if path then
      st.Term.faces <-
        {
          st.Term.faces with
          Term.path =
            Term.add_global st ~name:"Path" ~type_:set ~type_value:set_value
              Term.Axiom;
        };
    Eval.with_record_lines st (fun () ->
        if lossy then (
          st.call_inference <- Term.Lossy;
          let id =
            function_of st "observe"
              (Term.Pi (binder, set, set))
              (Term.Bind (Term.Body (Term.Var 0)))
          in
          let args = [ Term.EApp { Term.operand_raw = variable 0 } ] in
          let left_args, right_args =
            match call_arguments st with
            | Some (left, right) -> (left, right)
            | None -> (args, args)
          in
          let call args sp = Term.VCall (id, args, Term.VRigid (0, sp)) in
          Unify.lossy_compare st 3 (call left_args ls) (call right_args rs))
        else Unify.compare_partial_spine st Solve 3 ls rs)
  in
  let copies tree =
    let fresh () = tree (variable (Sys.opaque_identity 1)) in
    let right = fresh () in
    (fresh (), right, right)
  in
  (* A spine that needs a solution is checked against both images; the
     unsolved argument [?m x] meets [x]. *)
  let solving st =
    let meta = Term.fresh_meta st in
    Some
      ( [
          Term.EApp
            {
              Term.operand_raw =
                Term.VFlex
                  (meta, [ Term.EApp { Term.operand_raw = variable 0 } ]);
            };
        ],
        [ Term.EApp { Term.operand_raw = variable 0 } ] )
  in
  let changed tree =
    let x, y, _ = copies tree in
    (x, y, tree (variable 2))
  in
  it "should inspect equal arguments before opening a duplicated image"
    (fun () ->
      let check eval_mode =
        let st = Term.create ~eval_mode () in
        st.call_inference <- Term.Lossy;
        let arr a b = Term.Pi (Term.explicit "x", a, b) in
        let rec duplicate = function
          | 0 -> Term.Var 0
          | n ->
              let arg = duplicate (n - 1) in
              Term.App (Term.App (Term.Var 1, arg), arg)
        in
        let id =
          function_of st "duplicate"
            (arr (arr set (arr set set)) (arr set set))
            (Term.Bind (Term.Bind (Term.Body (duplicate 9))))
        in
        let call arg = Eval.apply_global st id [ variable 0; arg ] in
        let left = call (variable (Sys.opaque_identity 1)) in
        let right = call (variable (Sys.opaque_identity 1)) in
        let inspect value =
          let mode = Unify.inspect st in
          let before = Term.remaining_steps st in
          let same =
            Unify.check_spine st mode 3 (Term.spine_of [ left ])
              (Term.spine_of [ value ])
          in
          if same then
            require
              (before - Term.remaining_steps st < 64)
              "readback unfolded the duplicated argument";
          same
        in
        assert_eq ~expected:true (inspect right);
        assert_eq ~expected:false (inspect (call (variable 2)));
        let meta = Term.fresh_meta st in
        assert_eq ~expected:false (inspect (call (Term.VFlex (meta, []))));
        assert_eq ~expected:false (Term.meta_solved st meta);
        equal_int ~expected:0 (Term.depth st)
      in
      List.iter check
        [ Term.Reference; Term.Cached; Term.Native; Term.Projection ]);
  it "should preserve an evidence request inside retained arguments" (fun () ->
      let st = Term.create () in
      st.call_inference <- Term.Lossy;
      let binder = { (Term.explicit "_") with Term.irrelevant = true } in
      let id =
        function_of st "ignoreProof"
          (Term.Pi (binder, set, set))
          (Term.Bind (Term.Body set))
      in
      let call proof =
        let arg = Term.VDef (Term.erased, Term.spine_of [ proof ]) in
        Eval.apply_global st id [ arg ]
      in
      let meta = Term.fresh_meta st in
      Term.mark_irrelevant_goal st meta;
      let hole = Term.VFlex (meta, []) in
      let witness = Term.VLit (Term.Nat 4) in
      let left = Term.spine_of [ call hole ] in
      let right = Term.spine_of [ call witness ] in
      assert_eq ~expected:true
        (Unify.check_spine st (Unify.inspect st) 0 left right);
      assert_eq ~expected:false (Term.meta_solved st meta);
      assert_eq ~expected:true
        (Unify.compare_partial_spine st Unify.Solve 0 left right);
      assert_eq ~expected:witness (Eval.force st hole));
  it "should fall back to equal images when a call ignores its argument"
    (fun () ->
      let st = Term.create () in
      st.call_inference <- Term.Lossy;
      let id =
        function_of st "first"
          (Term.Pi
             (Term.explicit "x", set, Term.Pi (Term.explicit "y", set, set)))
          (Term.Bind (Term.Bind (Term.Body (Term.Var 1))))
      in
      let call i = Eval.apply_global st id [ variable 0; variable i ] in
      let mode = Unify.inspect st in
      Unify.unify st mode 3 (call 1) (call 2);
      equal_int ~expected:0 (Term.depth st));

  it "should check both images in a lossy comparison without solving" (fun () ->
      let check build expected =
        let st = Term.create ~max_steps:400_000 () in
        assert_eq ~expected
          (inspect_lambdas st ~lossy:true ~call_arguments:solving build);
        equal_int ~expected:0 (Term.depth st)
      in
      check copies true;
      check changed false);
  it "should preserve a solved alias when a retained call disagrees" (fun () ->
      let check eval_mode reverse =
        let st = Term.create ~eval_mode () in
        st.Term.call_inference <- Term.Lossy;
        let id =
          function_of st "copy"
            (Term.Pi (Term.explicit "x", set, set))
            (Term.Bind (Term.Body (Term.Var 0)))
        in
        let copy n =
          Eval.eval st [] (Term.App (Term.Def id, Term.Lit (Term.Nat n)))
        in
        let fresh () = Term.VFlex (Term.fresh_meta st, []) in
        let alias = fresh () in
        let target = fresh () in
        Unify.equate st 0 alias target;
        let zero = Term.VLit (Term.Nat 0) in
        Unify.equate st 0 target zero;
        let compare call =
          if reverse then Unify.equate st 0 call alias
          else Unify.equate st 0 alias call
        in
        Unify_fixture_test.mismatch (fun () -> compare (copy 1));
        compare (copy 0);
        assert_eq ~expected:zero (Eval.force st target);
        equal_int ~expected:2 (Term.solved_count st);
        equal_int ~expected:0 (Term.depth st);
        assert_eq ~expected:[] (Term.postponed st)
      in
      List.iter
        (fun mode ->
          check mode false;
          check mode true)
        [ Term.Reference; Term.Cached; Term.Projection; Term.Native ]);
  it "should recognize only the original four arguments of a constant path"
    (fun () ->
      let st = Term.create () in
      let path =
        Term.add_global st ~name:"PathP" ~type_:set ~type_value:set_value
          Term.Axiom
      in
      st.faces <- { st.faces with path };
      let l, a, x, y = (variable 0, variable 1, variable 2, variable 3) in
      let arguments = Term.spine_of [ l; a; x; y ] in
      let image ?(head = path) ?(index = 1) ?(env = [ a ]) ?(level = l)
          ?(left = x) ?(right = y) () =
        let family =
          Term.VLam
            (Term.explicit "i", { Term.body = Term.Var index; env = cells env })
        in
        Term.VDef (head, Term.spine_of [ level; family; left; right ])
      in
      let accepts = Unify.forwarded_path st arguments in
      assert_eq ~expected:true (accepts (image ()));
      assert_eq ~expected:true (accepts (image ~index:3 ~env:[ y; x; a; l ] ()));
      List.iter
        (fun other -> assert_eq ~expected:false (accepts other))
        [
          image ~index:0 ();
          image ~index:2 ();
          image ~env:[ x ] ();
          image ~level:a ();
          image ~left:y ();
          image ~right:x ();
          image ~head:(path + 1) ();
        ]);
  it "should roll back a solved argument if a path image changes its endpoint"
    (fun () ->
      let check eval_mode changed =
        let st = Term.create ~eval_mode () in
        st.call_inference <- Term.Lossy;
        let path =
          Term.add_global st ~name:"PathP" ~type_:set ~type_value:set_value
            Term.Axiom
        in
        st.faces <- { st.faces with path };
        let binder = Term.explicit "i" in
        let body =
          Term.App
            (Term.App (Term.Def path, Term.Var 1), Term.Lam (binder, Term.Var 1))
        in
        let id =
          function_of st "constantPath"
            (Term.Pi (binder, set, Term.Pi (binder, set, set)))
            (Term.Bind (Term.Bind (Term.Body body)))
        in
        let m = Term.fresh_meta st in
        let hole = Term.VFlex (m, []) in
        let x = Term.VLit (Term.Nat 1) and y = Term.VLit (Term.Nat 2) in
        let call arg right =
          let arguments = [ Term.zero_level; set_value; arg; y ] in
          let family =
            Term.VLam
              (binder, { Term.body = Term.Var 1; env = cells [ set_value ] })
          in
          let image =
            Term.VDef
              (path, Term.spine_of [ Term.zero_level; family; arg; right ])
          in
          Term.VCall (id, Term.spine_of arguments, image)
        in
        let left = call hole y and right = call x (if changed then x else y) in
        assert_eq ~expected:(not changed) (Unify.lossy_compare st 0 left right);
        assert_eq ~expected:(not changed) (Term.meta_solved st m);
        assert_eq ~expected:[] (Term.postponed st);
        equal_int ~expected:0 (Term.depth st)
      in
      List.iter
        (fun mode ->
          check mode true;
          check mode false)
        [ Term.Reference; Term.Cached; Term.Projection; Term.Native ]);
  it "should accept already equal spines without reading the images" (fun () ->
      (* Agda's first-order shortcut in [compareAs] stops at equal spines.
         Images of one call on equal arguments are equal, so the deliberately
         inconsistent pair here is never read. *)
      let st = Term.create ~max_steps:170_000 () in
      let before = Term.remaining_steps st in
      assert_eq ~expected:true (inspect_lambdas st ~lossy:true changed);
      require (before - Term.remaining_steps st < 64) "read the images";
      equal_int ~expected:0 (Term.depth st));
  it "should expire a costly read after bounded protection and normal rotation"
    (fun () ->
      let st = Term.create () in
      let table = Array.make (Unify.lambda_buckets * Unify.lambda_ways) Null in
      let binder = Term.explicit "a" in
      let l = { Term.body = Term.Var 0; env = [] } in
      let r = { Term.body = Term.Var 1; env = cells [ variable 0 ] } in
      let save i cost = Unify.save_lambda st table i binder l binder r cost in
      let seen i = Unify.seen_lambda st table i binder l binder r in
      save 1 Unify.costly_read;
      for i = 1 to Unify.max_holds do
        save (1 + i) 192;
        assert_eq ~expected:true (seen 1);
        assert_eq ~expected:true (seen (1 + i))
      done;
      assert_eq ~expected:false (seen 2);
      for i = 1 to Unify.lambda_ways do
        save (i + 1000) 192;
        assert_eq ~expected:(i < Unify.lambda_ways) (seen 1)
      done);
  it "should let a tied or costlier read replace the protected front" (fun () ->
      let st = Term.create () in
      let binder = Term.explicit "a" in
      let c = { Term.body = Term.Var 0; env = [] } in
      let test price incoming =
        let table =
          Array.make (Unify.lambda_buckets * Unify.lambda_ways) Null
        in
        let save i n = Unify.save_lambda st table i binder c binder c n in
        save 1 price;
        save 2 incoming;
        match table.(Unify.lambda_slot c) with
        | Null -> fail "empty lambda bucket"
        | This entry -> equal_int ~expected:2 entry.Unify.level_at
      in
      let limit = Unify.costly_read in
      test (limit - 1) 192;
      test limit limit;
      test limit (limit + 1));
  it "should inspect repeated lambda pairs once at a stable depth" (fun () ->
      List.iter
        (fun eval_mode ->
          List.iter
            (fun path ->
              let st = Term.create ~eval_mode ~max_steps:170_000 () in
              assert_eq ~expected:true (inspect_lambdas st ~path copies);
              equal_int ~expected:0 (Term.depth st);
              equal_int ~expected:(-1) st.Term.scope.opening_at)
            [ true; false ])
        [ Term.Reference; Term.Cached; Term.Projection; Term.Native ]);
  it "should reuse shorter inspections and still check a changed capture"
    (fun () ->
      let build last tree =
        let capture i =
          Term.VRigid (0, [ Term.EApp { Term.operand_raw = tree (variable i) } ])
        in
        let x = capture 1 in
        (x, capture 1, if last = 1 then x else capture last)
      in
      let check ?prefix_size height max_steps equal =
        let st = Term.create ~max_steps () in
        assert_eq ~expected:true (inspect_lambdas st ~height ?prefix_size equal);
        equal_int ~expected:0 (Term.depth st);
        assert_eq ~expected:false
          (inspect_lambdas (Term.create ()) ~height ?prefix_size (build 2))
      in
      (* The prefix crosses the delay, each body has only 255 nodes. *)
      check ~prefix_size:17 7 4_750 copies;
      check 8 5_400 copies;
      check 10 22_000 (build 1));
  it "should distinguish changed captures and preserve the depth limit"
    (fun () ->
      let st = Term.create () in
      let changed tree =
        let x, y, _ = copies tree in
        (x, y, tree (variable 2))
      in
      assert_eq ~expected:false (inspect_lambdas st changed);
      assert_eq ~expected:false (inspect_lambdas st ~path:false changed);
      equal_int ~expected:0 (Term.depth st);
      let st = Term.create ~max_depth:15 () in
      let wrap arg =
        Term.VRigid (0, [ Term.EApp { Term.operand_raw = arg } ])
      in
      raises ~expected:"deeper second call"
        ~matches:(function
          | Term.Resource_exhausted Term.Depth -> true | _ -> false)
        (fun () -> ignore (inspect_lambdas st ~wrap copies));
      assert_eq ~expected:(-1) st.Term.scope.opening_at);
  it "should account for a deeper read in its enclosing comparison" (fun () ->
      let st = Term.create ~max_depth:768 () in
      st.call_inference <- Term.Lossy;
      let binder = Term.explicit "x" in
      let c = { Term.body = Term.Var 0; env = [] } in
      let table = Array.make (Unify.lambda_buckets * Unify.lambda_ways) Null in
      let save i = Unify.save_lambda st table i binder c binder c 1000 in
      let seen i = Unify.seen_lambda st table i binder c binder c in
      for _ = 1 to 256 do
        Term.enter st
      done;
      Term.restore_depth st 0;
      save 1;
      Term.enter st;
      assert_eq ~expected:false (seen 2);
      assert_eq ~expected:true (seen 1);
      Term.restore_depth st 0;
      save 2;
      Term.enter st;
      (* The first hit translated the inner peak from 511 to 512.
         A further frame would leave only 255 frames for capture probes. *)
      assert_eq ~expected:false (seen 2);
      assert_eq ~expected:true (seen 1);
      Term.enter st;
      assert_eq ~expected:false (seen 1));
  it "should reuse a unique read under another elimination with enough room"
    (fun () ->
      let wrap arg =
        Term.VRigid (0, [ Term.EApp { Term.operand_raw = arg } ])
      in
      let st = Term.create ~max_steps:170_000 () in
      assert_eq ~expected:true (inspect_lambdas st ~wrap copies);
      equal_int ~expected:0 (Term.depth st);
      assert_eq ~expected:false (inspect_lambdas (Term.create ()) ~wrap changed));
  it "should reserve the translated peak and preserve marked inference"
    (fun () ->
      let read limit mode =
        let st = Term.create ~max_depth:limit () in
        st.call_inference <- mode;
        let binder = Term.explicit "x" in
        let c = { Term.body = Term.Var 0; env = [] } in
        let table =
          Array.make (Unify.lambda_buckets * Unify.lambda_ways) Null
        in
        let seen () = Unify.seen_lambda st table 1 binder c binder c in
        Unify.save_lambda st table 1 binder c binder c 1000;
        assert_eq ~expected:true (seen ());
        Term.enter st;
        let hit = seen () in
        (hit, st.scope.depth_bound)
      in
      assert_eq ~expected:(true, 256) (read 512 Term.Unique);
      assert_eq ~expected:(false, 255) (read 511 Term.Unique);
      assert_eq ~expected:(false, 255)
        (read 512 (Term.Marked Term.Inference_ids.empty)));
  it "should reuse a lossy lambda under another elimination with enough room"
    (fun () ->
      let wrap arg =
        Term.VRigid (0, [ Term.EApp { Term.operand_raw = arg } ])
      in
      let run st build =
        st.Term.call_inference <- Term.Lossy;
        inspect_lambdas st ~wrap build
      in
      let st = Term.create ~max_steps:170_000 () in
      assert_eq ~expected:true (run st copies);
      equal_int ~expected:0 (Term.depth st);
      assert_eq ~expected:false (run (Term.create ()) changed);
      raises ~expected:"deeper lossy call"
        ~matches:(function
          | Term.Resource_exhausted Term.Depth -> true | _ -> false)
        (fun () -> ignore (run (Term.create ~max_depth:15 ()) copies)));
  it "should charge a fresh read under another binder at the same depth"
    (fun () ->
      let st = Term.create ~max_steps:170_000 () in
      let first arg =
        Term.VRigid (0, [ Term.EApp { Term.operand_raw = arg } ])
      in
      let wrap arg =
        Term.VLam
          ( Term.explicit "outer",
            {
              Term.body = Term.Var 1;
              Term.env = [ { Term.operand_raw = arg } ];
            } )
      in
      raises ~expected:"step budget"
        ~matches:(function
          | Term.Resource_exhausted Term.Steps -> true | _ -> false)
        (fun () -> ignore (inspect_lambdas st ~first ~wrap copies));
      assert_eq ~expected:(-1) st.Term.scope.opening_at);
  it "should keep the solving replay requested inside a reused lambda"
    (fun () ->
      let st = Term.create () in
      let m = Term.fresh_meta st in
      Term.mark_irrelevant_goal st m;
      let witness = Term.VLit (Term.Nat 4) in
      let hole = Term.VFlex (m, []) in
      let witnesses tree =
        let put graph v =
          Term.VRigid
            ( 0,
              [
                Term.EApp
                  {
                    Term.operand_raw =
                      Term.VDef
                        (Term.erased, [ Term.EApp { Term.operand_raw = v } ]);
                  };
                Term.EApp { Term.operand_raw = graph };
              ] )
        in
        let x, y, _ = copies tree in
        let expected = put y witness in
        (put x hole, expected, expected)
      in
      assert_eq ~expected:true (inspect_lambdas st witnesses);
      assert_eq ~expected:witness (Eval.force st hole);
      assert_eq ~expected:[] (Term.postponed st));
  it "should retain replay during operand capture and active rewriting"
    (fun () ->
      let st = Term.create ~eval_mode:Term.Native () in
      let binder = Term.explicit "_" in
      let arrow = Term.Pi (binder, set, set) in
      let wrap =
        function_of st "wrap"
          (Term.Pi (binder, arrow, arrow))
          (Term.Bind (Term.Bind (Term.Body (Term.App (Term.Var 1, Term.Var 0)))))
      in
      let leaf = variable 0 in
      let nest () =
        Term.VDef
          ( wrap,
            [
              Term.EApp
                {
                  Term.operand_raw =
                    Term.VDef (wrap, [ Term.EApp { Term.operand_raw = leaf } ]);
                };
            ] )
      in
      let left = nest () and right = nest () in
      let cost () =
        let start = Term.remaining_steps st in
        Unify.equate st 1 left right;
        start - Term.remaining_steps st
      in
      equal_int ~expected:3
        (Eval.with_operand_capture st ~quotation:Term.erased ~return:None cost);
      equal_int ~expected:2 (cost ());
      let rule =
        Term.add_rewrite_rule st
          {
            Term.proof = Term.erased;
            Term.head = wrap;
            Term.uninvertible = true;
            Term.patterns = [ Term.Rewrite_variable 0 ];
            Term.arity = 1;
            Term.variables = 1;
            Term.rhs = Term.Var 0;
          }
      in
      Term.activate_rewrite_rules st [ rule ];
      equal_int ~expected:3 (cost ()));
  it "should compare the results by eta when partial arguments disagree"
    (fun () ->
      let st = Term.create () in
      let binder = Term.explicit "_" in
      let binary = Term.Pi (binder, set, Term.Pi (binder, set, set)) in
      let compare name body =
        let id =
          function_of st name binary (Term.Bind (Term.Bind (Term.Body body)))
        in
        let partial x =
          Term.VDef (id, [ Term.EApp { Term.operand_raw = variable x } ])
        in
        Unify.convertible st 2 (partial 0) (partial 1)
      in
      assert_eq ~expected:true (compare "second" (Term.Var 0));
      assert_eq ~expected:false (compare "first" (Term.Var 1)));
  it "should still solve erased arguments of equal partial applications"
    (fun () ->
      let st = Term.create () in
      let hidden = { (Term.explicit "A") with Term.irrelevant = true } in
      let keep =
        function_of st "keep"
          (Term.Pi (hidden, set, Term.Pi (Term.explicit "B", set, set)))
          (Term.Bind (Term.Bind (Term.Body (Term.Var 0))))
      in
      let partial value =
        Term.VDef
          ( keep,
            [
              Term.EApp
                {
                  Term.operand_raw =
                    Term.VDef
                      (Term.erased, [ Term.EApp { Term.operand_raw = value } ]);
                };
            ] )
      in
      let meta = Term.fresh_meta st in
      Term.mark_irrelevant_goal st meta;
      let x = variable 0 in
      let hole = Term.VFlex (meta, [ Term.EApp { Term.operand_raw = x } ]) in
      let left = partial hole and right = partial x in
      assert_eq ~expected:true (Unify.convertible st 1 left right);
      assert_eq ~expected:false (Term.meta_solved st meta);
      Unify.equate st 1 left right;
      assert_eq ~expected:x (Eval.force st hole);
      assert_eq ~expected:[] (Term.postponed st))
