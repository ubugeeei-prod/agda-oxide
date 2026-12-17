let require, equal_int, raises, fail, assert_eq =
  Test.(require, equal_int, raises, fail, assert_eq)

let cells, set, add, datatype, complete =
  Eval_fixture_test.(cells, set, add, datatype, complete)

let install, function_, transport_fixture, glue_fixture =
  Eval_fixture_test.(install, function_, transport_fixture, glue_fixture)

let register it =
  it "should share reopened applications only within one Glue component"
    (fun () ->
      let binder = Term.explicit "x" in
      let body = Term.App (Term.Var 1, Term.Var 0) in
      let close i =
        Term.VLam (binder, { Term.env = cells [ Term.VRigid (i, []) ]; body })
      in
      let apply xs =
        Term.VDef (Term.erased, List.rev_map (fun x -> Term.EApp x) (cells xs))
      in
      let rec tree = function
        | 0 -> Term.VRigid (0, [])
        | n ->
            let child = tree (n - 1) in
            apply [ child; child ]
      in
      let input = apply [ tree 14; close 1; close 1; close 0 ] in
      let check eval_mode =
        let st = Term.create ~eval_mode () in
        st.Term.faces <- { st.faces with Term.path = 0 };
        let expected = Eval.abstract_line st 1 input in
        let read = Eval.Glue.abstract_glue_line Eval.engine st 1 in
        let check shared line =
          assert_eq ~expected line;
          match line with
          | Term.VLam
              (_, { body = Term.App (Term.App (Term.App (_, a), b), c); _ }) ->
              assert_eq ~expected:shared (a == b);
              assert_eq ~expected:(Term.Lam (binder, body)) a;
              assert_eq
                ~expected:(Term.Lam (binder, Term.App (Term.Var 2, Term.Var 0)))
                c;
              a
          | _ -> fail "expected a closed Glue line"
        in
        let first = check true (read input) in
        let second = check true (read input) in
        require (first != second) "retained a read across components";
        let fresh () = Eval.Glue.abstract_glue_line Eval.engine st 1 input in
        ignore
          (check false
             (Eval.with_operand_capture st ~quotation:Term.erased ~return:None
                fresh));
        st.call_inference <- Term.Marked Term.Inference_ids.empty;
        ignore (check false (fresh ()));
        st.call_inference <- Term.Lossy;
        ignore (check false (fresh ()));
        equal_int ~expected:0 st.depth
      in
      List.iter check
        [ Term.Reference; Term.Projection; Term.Cached; Term.Native ]);
  it "should retain the checked center projection of a neutral contraction"
    (fun () ->
      let st = Term.create () in
      let _, _, kit = glue_fixture st in
      let centre = add st "center" set Term.Axiom in
      let kit = { kit with Term.centre } in
      let w = Term.VRigid (0, []) and y = Term.VRigid (1, []) in
      let evidence =
        Eval.project st (Eval.project st w 1 kit.snd) 0 kit.proof
      in
      let point = Eval.project st (Eval.apply st evidence y) 0 centre in
      assert_eq
        ~expected:(Eval.project st point 0 kit.fst)
        (Eval.glue_centre st kit y w));
  it "should restrict Glue branch inputs to earlier levels and live captures"
    (fun () ->
      let st = Term.create () in
      let binder = Term.explicit "i" in
      let lam values body =
        Term.VLam (binder, { Term.env = cells values; body })
      in
      let held =
        Term.VRigid (0, [ Term.EApp { Term.operand_raw = Term.VRigid (1, []) } ])
      in
      let dead =
        Term.VRigid (1, [ Term.EApp { Term.operand_raw = Term.VRigid (2, []) } ])
      in
      let pair =
        Term.VCon
          ( 0,
            [
              { Term.operand_raw = held };
              { Term.operand_raw = Term.VLit (Term.Nat 1) };
            ] )
      in
      let source = lam [ dead; pair ] (Term.Var 2) in
      let forward = lam [ source ] (Term.App (Term.Var 1, Term.Var 0)) in
      let accepts xs = Eval.glue_inputs st forward 2 (cells xs) in
      assert_eq ~expected:true (accepts [ held; pair; Term.VRigid (1, []) ]);
      assert_eq ~expected:false (accepts [ dead ]);
      assert_eq ~expected:false (accepts [ Term.VRigid (2, []) ]);
      let copy =
        Term.VRigid
          ( Sys.opaque_identity 0,
            [ Term.EApp { Term.operand_raw = Term.VRigid (1, []) } ] )
      in
      require (copy != held) "merged the independent capture";
      assert_eq ~expected:held copy;
      assert_eq ~expected:false (accepts [ copy ]);
      let applied tail =
        let path = Term.VDef (0, tail) in
        lam [ path; dead ] (Term.Var 1)
      in
      let captured =
        applied
          [
            Term.EApp { Term.operand_raw = held };
            Term.EApp { Term.operand_raw = copy };
          ]
      in
      assert_eq ~expected:true (Eval.glue_inputs st captured 2 (cells [ held ]));
      assert_eq ~expected:false
        (Eval.glue_inputs st captured 2 (cells [ copy ]));
      assert_eq ~expected:false
        (Eval.glue_inputs st captured 2 (cells [ dead ]));
      let projected =
        applied [ Term.EProj (0, 0); Term.EApp { Term.operand_raw = held } ]
      in
      assert_eq ~expected:false
        (Eval.glue_inputs st projected 2 (cells [ held ]));
      let copies = List.init 8 (fun _ -> held) in
      assert_eq ~expected:true (accepts copies);
      assert_eq ~expected:false (accepts (held :: copies));
      let at n = lam (List.init n (fun _ -> held)) (Term.Var n) in
      assert_eq ~expected:true (Eval.glue_inputs st (at 16) 2 (cells [ held ]));
      assert_eq ~expected:false (Eval.glue_inputs st (at 17) 2 (cells [ held ])));

  it "should rebind the shared partial union at both Glue endpoints" (fun () ->
      let check eval_mode =
        let st = Term.create ~eval_mode () in
        let names, transp = transport_fixture st in
        let a, ctor, ({ Term.equiv_fun; fst; snd; _ } as kit) =
          glue_fixture st
        in
        let tree = Term.Bind (Term.Body (Term.Proj (Term.Var 0, 0, fst))) in
        install st fst tree;
        (Term.global st fst).call_plan <- Term.compile_call tree;
        let body = Term.App (Term.Def fst, Term.Var 0) in
        install st equiv_fun
          (Term.Bind
             (Term.Bind (Term.Bind (Term.Bind (Term.Bind (Term.Body body))))));
        let glue =
          add st "Glue" set
            (Term.Primitive (Term.Kan (Term.Glue_type kit, names)))
        in
        let union =
          add st "union" set
            (Term.Primitive (Term.Partial_union names.endpoints))
        in
        let b = Term.explicit "x" in
        let lam body = Term.Lam (b, body) in
        let app head args =
          List.fold_left (fun f x -> Term.App (f, x)) (Term.Def head) args
        in
        let pair x y = Term.App (Term.App (Term.Con ctor, x), y) in
        let point = Term.Var 0 and level = Term.Def Term.level_zero in
        let neg = app names.negation [ point ] in
        let face = app names.endpoints.max [ neg; point ] in
        let mark = pair (Term.Var 0) (Term.Var 2) in
        let branch image centre =
          let proof = lam (pair (pair centre set) set) in
          lam (pair (Term.Def a) (pair (lam image) (pair proof set)))
        in
        let left = branch mark (Term.Var 0)
        and right = branch (Term.Var 0) mark in
        let system = app union [ level; neg; point; lam set; left; right ] in
        let project =
          lam (Term.Proj (Term.App (Term.Var 1, Term.Var 0), 1, snd))
        in
        let equiv = Term.App (lam project, system) in
        let family =
          Eval.eval st []
            (lam
               (app glue
                  [ level; level; Term.Def a; face; lam (Term.Def a); equiv ]))
        in
        let zero = Term.VDef (names.endpoints.zero, []) in
        let one = Term.VDef (names.endpoints.one, []) in
        let base = Term.VRigid (0, []) in
        let expected =
          Term.VCon
            ( ctor,
              [
                { Term.operand_raw = one };
                {
                  Term.operand_raw =
                    Term.VCon
                      ( ctor,
                        [
                          { Term.operand_raw = zero };
                          { Term.operand_raw = base };
                        ] );
                };
              ] )
        in
        let move st =
          let start = Term.remaining_steps st in
          assert_eq ~expected
            (Eval.apply_global st transp
               [ Term.zero_level; family; zero; base ]);
          equal_int ~expected:0 (Term.depth st);
          start - Term.remaining_steps st
        in
        let ordinary = move st in
        st.faces <- { st.faces with union };
        let direct = move st in
        require (direct < ordinary) "read back both partial branches";
        let field = Eval.apply st family (Term.VRigid (1, [])) in
        assert_eq ~expected
          (Eval.transport_field st transp 1 zero Term.zero_level field
             { Term.operand_raw = base });
        equal_int ~expected:0 (Term.depth st);
        (Term.global st union).sealed <- true;
        equal_int ~expected:ordinary (move st);
        (Term.global st union).sealed <- false;
        let record =
          add st "R"
            (Term.Pi (b, set, set))
            (datatype ~record:true ~parameters:1 ())
        in
        complete st record [||] [||];
        let fixed =
          Term.VDef
            (record, [ Term.EApp { Term.operand_raw = Term.VRigid (4, []) } ])
        in
        let universe = Term.VRigid (1, []) in
        let lines ty =
          let family =
            Eval.eval st
              (cells [ fixed; universe ])
              (lam
                 (app glue
                    [ Term.Var 2; level; ty; face; lam (Term.Def a); equiv ]))
          in
          match
            Eval.apply_global st transp [ Term.zero_level; family; zero; base ]
          with
          | Term.VCon
              ( _,
                [
                  target;
                  {
                    Term.operand_raw =
                      Term.VDef
                        ( id,
                          [
                            Term.EApp image;
                            Term.EApp extent;
                            Term.EApp types;
                            Term.EApp levels;
                          ] );
                  };
                ] ) ->
              let target = Eval.force_operand st target in
              let image = Eval.force_operand st image in
              let extent = Eval.force_operand st extent in
              let types = Eval.force_operand st types in
              let levels = Eval.force_operand st levels in
              equal_int ~expected:transp id;
              assert_eq ~expected:one target;
              assert_eq ~expected:zero extent;
              assert_eq
                ~expected:
                  (Term.VCon
                     ( ctor,
                       [
                         { Term.operand_raw = zero };
                         { Term.operand_raw = base };
                       ] ))
                image;
              assert_eq ~expected:universe (Eval.apply st levels one);
              types
          | _ -> fail "lost the transport along the base"
        in
        let constant = lines (Term.Var 1) in
        require (Eval.apply st constant zero == fixed) "rebuilt a constant base";
        require
          (Eval.apply st constant one == fixed)
          "changed the captured base";
        let varying = lines (app record [ point ]) in
        List.iter
          (fun p ->
            assert_eq
              ~expected:
                (Term.VDef (record, [ Term.EApp { Term.operand_raw = p } ]))
              (Eval.apply st varying p))
          [ zero; one ];
        let limited = Term.fork st ~fuel:(direct - 1) in
        raises ~expected:"Glue branch step limit"
          ~matches:(function
            | Term.Resource_exhausted Term.Steps -> true | _ -> false)
          (fun () -> ignore (move limited))
      in
      List.iter check
        [ Term.Reference; Term.Projection; Term.Cached; Term.Native ]);

  it "should demand only the image field of a checked Glue equivalence"
    (fun () ->
      let check eval_mode =
        let st = Term.create ~eval_mode () in
        let names, transp = transport_fixture st in
        let a, ctor, ({ Term.equiv_fun; fst; _ } as kit) = glue_fixture st in
        let tree =
          Term.Bind (Term.Bind (Term.Body (Term.Proj (Term.Var 0, 0, fst))))
        in
        install st fst tree;
        let field = Term.global st fst in
        let forward slot =
          let body =
            Term.App (Term.App (Term.Def fst, Term.Var 2), Term.Var slot)
          in
          Term.Bind
            (Term.Bind (Term.Bind (Term.Bind (Term.Bind (Term.Body body)))))
        in
        install st equiv_fun (forward 0);
        let b = Term.explicit "x" in
        let lam x = Term.Lam (b, x) in
        let pair x y = Term.App (Term.App (Term.Con ctor, x), y) in
        (* Mark the forward image with the source point and the chosen centre
         with the target point. Both must survive closing the line. *)
        let marked = pair (Term.Var 0) (Term.Var 2) in
        let proof = lam (pair (pair marked set) set) in
        let equiv =
          Eval.eval st
            (cells [ Term.VRigid (0, []) ])
            (lam (pair (lam marked) (pair proof set)))
        in
        let delay = add st "delay" set (function_ ()) in
        install st delay (Term.Bind (Term.Body (Term.Var 0)));
        let side =
          Eval.eval st [] (lam (Term.App (Term.Def delay, Term.Def a)))
        in
        let base = Term.VRigid (1, []) in
        let tag x point =
          Term.VCon
            ( ctor,
              [
                { Term.operand_raw = Term.VDef (point, []) };
                { Term.operand_raw = x };
              ] )
        in
        let expected =
          tag (tag base names.endpoints.zero) names.endpoints.one
        in
        let run st side =
          let before = Term.remaining_steps st in
          assert_eq ~expected
            (Eval.transport_glue st transp names 0 kit side Term.zero_level
               Term.zero_level
               (Term.VDef (a, []))
               side equiv base);
          equal_int ~expected:0 (Term.depth st);
          before - Term.remaining_steps st
        in
        let ordinary = run st side in
        field.call_plan <- Term.compile_call tree;
        let reduced = run st side in
        let simple = Eval.eval st [] (lam (Term.Def a)) in
        equal_int ~expected:reduced (run st simple);
        require (reduced < ordinary) "evaluated an unused type line";
        let limited = Term.fork st ~fuel:(reduced - 1) in
        raises ~expected:"image step limit"
          ~matches:(function
            | Term.Resource_exhausted Term.Steps -> true | _ -> false)
          (fun () -> ignore (run limited side));
        let fallback () =
          assert_eq ~expected:Term.Ordinary_call
            (Eval.glue_image_field st equiv_fun)
        in
        Eval.with_operand_capture st ~quotation:Term.erased ~return:None
          fallback;
        st.call_inference <- Term.Lossy;
        fallback ();
        st.call_inference <- Term.Unique;
        field.sealed <- true;
        fallback ();
        field.sealed <- false;
        install st equiv_fun (Term.Bind (forward 0));
        fallback ();
        install st equiv_fun (forward 1);
        fallback ();
        install st equiv_fun (forward 0);
        install st fst (Term.Bind (Term.Bind (Term.Body (Term.Var 1))));
        fallback ()
      in
      List.iter check
        [ Term.Reference; Term.Projection; Term.Cached; Term.Native ]);

  it "should keep only in-scope family calls in a lossy signature" (fun () ->
      let st = Term.create () in
      let id = add st "constant" set (function_ ()) in
      install st id (Term.Bind (Term.Body (Term.Lit (Term.Nat 4))));
      let call =
        Term.VCall
          ( id,
            [ Term.EApp { Term.operand_raw = Term.VRigid (0, []) } ],
            Term.VLit (Term.Nat 4) )
      in
      let ordinary = Term.Lit (Term.Nat 4) in
      assert_eq ~expected:ordinary (Eval.quote_signature st 1 call);
      st.Term.call_inference <- Term.Lossy;
      assert_eq
        ~expected:(Term.App (Term.Def id, Term.Var 0))
        (Eval.quote_signature st 1 call);
      assert_eq ~expected:ordinary (Eval.quote st 1 call);
      assert_eq ~expected:ordinary (Eval.quote_signature st 0 call);
      equal_int ~expected:0 (Term.depth st);
      let limited = Term.fork st ~fuel:0 in
      raises ~expected:"signature quotation budget"
        ~matches:(function
          | Term.Resource_exhausted Term.Steps -> true | _ -> false)
        (fun () -> ignore (Eval.quote_signature limited 1 call)));
  it "should read a lossy line without allocating discarded call spines"
    (fun () ->
      List.iter
        (fun eval_mode ->
          let st = Term.create ~eval_mode () in
          st.Term.call_inference <- Term.Lossy;
          let binder = Term.explicit "i" in
          let id = add st "identity" set (function_ ()) in
          install st id (Term.Bind (Term.Body (Term.Var 0)));
          let body = Term.App (Term.Def id, Term.Var 0) in
          let family = Term.VLam (binder, { Term.env = []; body }) in
          let image = Term.Lam (binder, Term.Var 0) in
          let signature = Term.Lam (binder, body) in
          let call = Term.App (Term.Def id, image) in
          let captured =
            Term.VLam
              ( binder,
                {
                  Term.env = [ { Term.operand_raw = Eval.eval st [] call } ];
                  body = Term.App (Term.Var 1, Term.Var 0);
                } )
          in
          let check_read cost family expected =
            let before = st.fuel in
            assert_eq ~expected:image (Eval.quote_line st 0 family);
            equal_int ~expected:cost (before - st.fuel);
            assert_eq ~expected (Eval.quote_signature st 0 family)
          in
          Eval.with_record_lines st (fun () ->
              check_read 1 family signature;
              check_read 0 captured
                (Term.Lam (binder, Term.App (call, Term.Var 0))));
          let limited = Term.fork st ~fuel:0 in
          raises ~expected:"line step limit"
            ~matches:(function
              | Term.Resource_exhausted Term.Steps -> true | _ -> false)
            (fun () -> ignore (Eval.quote_line limited 0 family));
          limited.fuel <- 100;
          Term.restore_depth limited 0;
          assert_eq ~expected:signature (Eval.quote_signature limited 0 family))
        [ Term.Reference; Term.Projection; Term.Cached; Term.Native ])
