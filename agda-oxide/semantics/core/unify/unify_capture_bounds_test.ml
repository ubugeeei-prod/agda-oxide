let require, equal_int, raises, fail, assert_eq =
  Test.(require, equal_int, raises, fail, assert_eq)

let cells, set, set_value, eval, variable =
  Unify_fixture_test.(cells, set, set_value, eval, variable)

let mismatch, record_fixture = Unify_fixture_test.(mismatch, record_fixture)

let register it =
  it
    "should reuse open record lines only at the entry solutions of one \
     comparison" (fun () ->
      let st = Term.create ~eval_mode:Term.Native () in
      let binder = Term.explicit "_" in
      let record, _ =
        record_fixture st ~name:"R" ~parameters:1
          (Term.Pi (binder, set, set))
          (fun id -> Term.Pi (binder, set, Term.App (Term.Def id, Term.Var 0)))
          []
      in
      st.Term.faces <- { st.faces with Term.path = record };
      let meta = Term.fresh_meta st in
      let family =
        Term.VLam
          ( binder,
            {
              Term.env = [];
              Term.body = Term.App (Term.Def record, Term.Meta meta);
            } )
      in
      let read st =
        let #(size, line) = Eval.open_record_line st family in
        equal_int ~expected:0 size;
        line
      in
      let empty st =
        let cache = st.Term.scope in
        equal_int ~expected:(-1) cache.Term.opening_at;
        equal_int ~expected:(-1) cache.bounds_at;
        equal_int ~expected:0 cache.line_count;
        require
          (Array.for_all Option.is_none cache.lines)
          "retained a record line"
      in
      Eval.with_record_lines st (fun () ->
          let first = read st in
          require (read st == first) "reopened the same family";
          Eval.with_operand_capture st ~quotation:Term.erased ~return:None
            (fun () ->
              let fresh = read st in
              assert_eq ~expected:first fresh;
              require (fresh != first) "reused an opening while capturing";
              equal_int ~expected:1 st.scope.line_count);
          empty (Term.fork st ~fuel:100);
          assert_eq ~expected:Unify.Fits
            (Unify.trial ~commit:false st (fun () ->
                 Unify.set_solution st meta set_value;
                 assert_eq
                   ~expected:
                     (Term.VDef
                        (record, [ Term.EApp { Term.operand_raw = set_value } ]))
                   (read st)));
          require (read st == first) "lost the entry state after rollback";
          assert_eq
            ~expected:
              (Term.VDef
                 ( record,
                   [ Term.EApp { Term.operand_raw = Term.VFlex (meta, []) } ] ))
            first;
          for n = 1 to 4 do
            let other =
              Term.VLam
                ( binder,
                  {
                    Term.env = [];
                    Term.body = Term.App (Term.Def record, Term.Lit (Term.Nat n));
                  } )
            in
            let #(_, opened) = Eval.open_record_line st other in
            assert_eq
              ~expected:
                (Term.VDef
                   ( record,
                     [ Term.EApp { Term.operand_raw = Term.VLit (Term.Nat n) } ]
                   ))
              opened
          done;
          let reopened = read st in
          require (reopened != first) "failed to evict an older opening";
          assert_eq ~expected:first reopened);
      empty st;
      mismatch (fun () ->
          Eval.with_record_lines st (fun () ->
              ignore (read st);
              raise Term.Mismatch));
      empty st;
      raises ~expected:"step budget"
        ~matches:(function
          | Term.Resource_exhausted Term.Steps -> true | _ -> false)
        (fun () ->
          Eval.with_record_lines st (fun () ->
              ignore (read st);
              st.fuel <- 0;
              ignore (read st)));
      empty st);

  it "should stop a private component check at the first live point" (fun () ->
      let check eval_mode =
        let st = Term.create ~eval_mode ~max_depth:512 () in
        let meta = Term.fresh_meta st in
        let point =
          Term.VRigid (1, [ Term.EApp { operand_raw = variable 8 } ])
        in
        let tail = List.init 300 (fun _ -> variable 0) in
        (* A wide constructor cannot be rebuilt on a failed capture. *)
        let family = Term.VCon (Term.erased, cells (point :: tail)) in
        let close = Eval.close_transport_line st 1 (fun _ -> set_value) in
        for _ = 1 to 254 do
          Term.enter st
        done;
        Eval.with_record_lines st (fun () ->
            let before = st.fuel in
            assert_eq ~expected:set_value (close family);
            equal_int ~expected:303 (before - st.fuel);
            let outer = st.scope.bounds in
            require (Option.is_some outer) "missing entry table";
            let trial () =
              Unify.set_solution st meta (variable 2);
              Term.charge st (st.fuel - st.scope.capture_after - 303);
              assert_eq ~expected:set_value (close family);
              equal_int ~expected:st.scope.capture_after st.fuel;
              let before = st.fuel in
              assert_eq ~expected:set_value (close family);
              equal_int ~expected:2 (before - st.fuel);
              equal_int ~expected:254 (Term.depth st);
              equal_int ~expected:9 (Eval.transport_bound st family);
              require (st.scope.bounds == outer) "published a private bound";
              let solved =
                Term.VCon (Term.erased, cells (Term.VFlex (meta, []) :: tail))
              in
              assert_eq ~expected:set_value (close solved);
              let lambda index =
                Term.VLam
                  ( Term.explicit "x",
                    {
                      Term.env = cells [ variable 1; variable 0 ];
                      body = Term.Var index;
                    } )
              in
              let unused = lambda 2 in
              require
                (Eval.apply st (close unused) (variable 4) == unused)
                "an unused slot blocked capture";
              let dependent = lambda 1 in
              let reopened = Eval.apply st (close dependent) (variable 4) in
              assert_eq ~expected:(variable 4)
                (Eval.apply st reopened (variable 3));
              let independent = Term.VCon (Term.erased, cells tail) in
              require
                (Eval.apply st (close independent) (variable 3) == independent)
                "lost the independent component"
            in
            assert_eq ~expected:Unify.Fits (Unify.trial ~commit:false st trial);
            equal_int ~expected:0 st.solved;
            equal_int ~expected:9 (Eval.transport_bound st family);
            equal_int ~expected:254 (Term.depth st))
      in
      List.iter check
        [ Term.Reference; Term.Cached; Term.Projection; Term.Native ]);
  it "should charge the witness and propagate resource failures before it"
    (fun () ->
      let run max_steps max_depth =
        let st = Term.create ~max_steps:(4096 + max_steps) ~max_depth () in
        let meta = Term.fresh_meta st in
        let family =
          Term.VCon
            ( Term.erased,
              cells (variable 0 :: List.init 8 (fun _ -> variable 1)) )
        in
        Eval.with_record_lines st (fun () ->
            let trial () =
              Unify.set_solution st meta set_value;
              Term.charge st 4096;
              assert_eq ~expected:set_value
                (Eval.close_transport_line st 1 (fun _ -> set_value) family);
              equal_int ~expected:0 st.fuel;
              equal_int ~expected:0 st.depth
            in
            assert_eq ~expected:Unify.Fits (Unify.trial ~commit:false st trial))
      in
      raises ~expected:"step budget"
        ~matches:(function
          | Term.Resource_exhausted Term.Steps -> true | _ -> false)
        (fun () -> run 2 2);
      raises ~expected:"depth budget"
        ~matches:(function
          | Term.Resource_exhausted Term.Depth -> true | _ -> false)
        (fun () -> run 3 1);
      run 3 2);

  it "should isolate a cached subtree bound from earlier siblings and solves"
    (fun () ->
      let st = Term.create ~eval_mode:Term.Native () in
      st.Term.faces <- { st.faces with Term.path = Term.erased };
      let meta = Term.fresh_meta st in
      let shared =
        Term.VCon
          ( Term.erased,
            [
              { Term.operand_raw = variable 5 };
              { Term.operand_raw = Term.VFlex (meta, []) };
            ] )
      in
      let family level =
        Term.VCon
          ( Term.erased,
            { Term.operand_raw = variable level }
            :: (List.init 254 (fun i ->
                    { Term.operand_raw = Term.VLit (Term.Nat i) })
               @ [ { Term.operand_raw = shared } ]) )
      in
      let empty st =
        require (Option.is_none st.Term.scope.bounds) "retained a bound"
      in
      let read expected =
        let before = st.fuel in
        equal_int ~expected (Eval.transport_bound st shared);
        before - st.fuel
      in
      let first = read 6 in
      let next =
        Eval.with_record_lines st (fun () ->
            equal_int ~expected:21 (Eval.transport_bound st (family 20));
            let next = read 6 in
            empty (Term.fork st ~fuel:1000);
            let outer = st.scope.bounds in
            let trial level fail =
              Unify.trial ~commit:false st (fun () ->
                  Unify.set_solution st meta (variable level);
                  require (read (level + 1) > next) "used a stale bound";
                  Eval.with_transport_bounds st (fun () ->
                      assert_eq ~expected:false (Eval.can_reuse_opening st);
                      empty st;
                      equal_int ~expected:(level + 1)
                        (Eval.transport_bound st (family 20));
                      equal_int ~expected:1 (read (level + 1));
                      if fail then raise Term.Mismatch);
                  require (st.scope.bounds == outer) "lost the outer bounds")
            in
            assert_eq ~expected:Unify.Different (trial 31 true);
            require (st.scope.bounds == outer) "retained a speculative bound";
            equal_int ~expected:next (read 6);
            assert_eq ~expected:Unify.Fits (trial 41 false);
            equal_int ~expected:next (read 6);
            next)
      in
      equal_int ~expected:1 next;
      require (next < first) "revisited the shared subtree";
      empty st;
      mismatch (fun () ->
          Eval.with_record_lines st (fun () ->
              ignore (Eval.transport_bound st (family 1));
              raise Term.Mismatch));
      empty st;
      Unify.set_solution st meta (variable 41);
      ignore (read 42));

  it "should share only completed bounds within a single transport" (fun () ->
      let st = Term.create () in
      let tree =
        Term.VCon
          ( Term.erased,
            List.init 512 (fun i -> { Term.operand_raw = variable i }) )
      in
      let empty () =
        equal_int ~expected:(-1) st.scope.bounds_at;
        require (Option.is_none st.scope.bounds) "retained a line bound"
      in
      let read () = equal_int ~expected:512 (Eval.transport_bound st tree) in
      let shared () =
        assert_eq ~expected:false (Eval.can_reuse_opening st);
        read ();
        read ();
        let before = st.fuel in
        for _ = 1 to 512 do
          Eval.with_line_bounds st read
        done;
        equal_int ~expected:512 (before - st.fuel)
      in
      Eval.with_line_bounds st shared;
      empty ();
      let disabled () =
        Eval.with_line_bounds st (fun () ->
            read ();
            require (Option.is_none st.scope.bounds) "unexpected cache")
      in
      st.call_inference <- Term.Lossy;
      Eval.with_line_bounds st shared;
      empty ();
      Eval.with_operand_capture st ~quotation:Term.erased ~return:None disabled;
      st.call_inference <- Term.Marked Term.Inference_ids.empty;
      disabled ();
      st.call_inference <- Term.Unique;
      Eval.with_operand_capture st ~quotation:Term.erased ~return:None disabled;
      let meta = Term.fresh_meta st in
      Eval.with_record_lines st (fun () ->
          Unify.set_solution st meta (variable 8);
          disabled ());
      empty ();
      let before = st.fuel in
      read ();
      equal_int ~expected:513 (before - st.fuel);
      st.fuel <- 300;
      Test.raises ~expected:"steps"
        ~matches:(function
          | Term.Resource_exhausted Term.Steps -> true | _ -> false)
        (fun () -> Eval.with_line_bounds st read);
      empty ());

  it "should isolate a lossy transport after an assignment and rollback"
    (fun () ->
      let st = Term.create () in
      st.call_inference <- Term.Lossy;
      let meta = Term.fresh_meta st in
      let fields = List.init 256 (fun _ -> { Term.operand_raw = variable 2 }) in
      let tree =
        Term.VCon
          (Term.erased, { Term.operand_raw = Term.VFlex (meta, []) } :: fields)
      in
      let read expected = equal_int ~expected (Eval.transport_bound st tree) in
      Eval.with_record_lines st (fun () ->
          read 3;
          read 3;
          let saved = st.scope.bounds in
          let trial level fail =
            Unify.trial ~commit:false st (fun () ->
                Unify.set_solution st meta (variable level);
                Eval.with_line_bounds st (fun () ->
                    equal_int ~expected:st.solved st.scope.bounds_at;
                    require
                      (Option.is_none st.scope.bounds)
                      "used a stale bound";
                    read (level + 1);
                    read (level + 1);
                    let before = st.fuel in
                    Eval.with_line_bounds st (fun () -> read (level + 1));
                    equal_int ~expected:1 (before - st.fuel);
                    if fail then raise Term.Mismatch))
          in
          assert_eq ~expected:Unify.Different (trial 41 true);
          require (st.scope.bounds == saved) "lost the table on mismatch";
          read 3;
          assert_eq ~expected:Unify.Fits (trial 51 false);
          require (st.scope.bounds == saved) "lost the table on success";
          read 3);
      equal_int ~expected:(-1) st.scope.bounds_at;
      require (Option.is_none st.scope.bounds) "retained a trial bound");

  it "should keep four exact bounds for colliding transport subtrees" (fun () ->
      let st = Term.create () in
      let shared =
        List.init 32 (fun i -> { Term.operand_raw = Term.VLit (Term.Nat i) })
      in
      let tree i =
        Term.VCon (Term.erased, shared @ [ { Term.operand_raw = variable i } ])
      in
      let trees = Array.init 5 tree in
      Array.iter
        (fun t -> equal_int ~expected:(Hashtbl.hash trees.(0)) (Hashtbl.hash t))
        trees;
      let read i =
        let before = Term.remaining_steps st in
        equal_int ~expected:(i + 1) (Eval.transport_bound st trees.(i));
        before - Term.remaining_steps st
      in
      Eval.with_record_lines st (fun () ->
          let warm =
            Term.VCon
              ( Term.erased,
                List.init 256 (fun i -> { Term.operand_raw = variable i }) )
          in
          equal_int ~expected:256 (Eval.transport_bound st warm);
          for i = 0 to 3 do
            require (read i > 1) "accepted a hash match without identity"
          done;
          for i = 0 to 3 do
            equal_int ~expected:1 (read i)
          done;
          require (read 4 > 1) "reused a different subtree bound";
          equal_int ~expected:1 (read 1);
          require (read 0 > 1) "kept the oldest subtree beyond capacity");
      require (read 4 > 1) "reused a bound outside its scope");

  it "should compare copies of shared captures only inside one conversion"
    (fun () ->
      List.iter
        (fun eval_mode ->
          let st = Term.create ~eval_mode ~max_steps:200_000 () in
          st.Term.faces <- { st.faces with Term.path = Term.erased };
          let binder = Term.explicit "x" and body = Term.Var 1 in
          let rec copy n leaf =
            if n = 0 then leaf
            else
              let child = copy (n - 1) leaf in
              Term.VRigid
                ( 0,
                  [
                    Term.EApp { Term.operand_raw = child };
                    Term.EApp { Term.operand_raw = variable 0 };
                    Term.EApp { Term.operand_raw = child };
                  ] )
          in
          let close v =
            Term.VLam
              (binder, { Term.body; Term.env = [ { Term.operand_raw = v } ] })
          in
          let make slot = close (copy 22 (variable slot)) in
          let left = make 1 and right = make 1 in
          let different = make 2 in
          let meta = Term.fresh_meta st in
          let captured () = close (copy 22 (Term.VFlex (meta, []))) in
          let empty st =
            equal_int ~expected:0 (Array.length st.Term.scope.captures);
            equal_int ~expected:(-1) st.scope.capture_after
          in
          Eval.with_record_lines st (fun () ->
              Term.charge st 8192;
              let x = captured () and y = captured () in
              let check_assignment slot other =
                assert_eq ~expected:Unify.Fits
                  (Unify.trial ~commit:false st (fun () ->
                       Unify.set_solution st meta (variable slot);
                       let before = st.fuel in
                       Unify.equate st 3 x y;
                       require
                         (before - st.fuel < 2048)
                         "opened identical captures";
                       require
                         (not (Unify.convertible st 3 x other))
                         "reused a rolled-back solution"));
                assert_eq ~expected:None st.metas.(meta).Term.solution
              in
              check_assignment 1 different;
              (* Each mismatch defers the next graph comparison. *)
              Term.charge st 256;
              check_assignment 2 left);
          empty st;
          Eval.with_record_lines st (fun () ->
              Term.charge st 8192;
              let start = st.fuel in
              require
                (Unify.convertible st 3 left right)
                "equal copies differed";
              require (start - st.fuel < 2048) "opened the repeated tree";
              require (Array.length st.scope.captures > 0) "no shared subgraphs";
              empty (Term.fork st ~fuel:100);
              require
                (not (Unify.convertible st 3 left different))
                "ignored a different leaf");
          empty st;
          mismatch (fun () ->
              Eval.with_record_lines st (fun () ->
                  Term.charge st 8192;
                  Unify.equate st 3 left right;
                  Unify.equate st 3 left different));
          empty st)
        [ Term.Reference; Term.Cached; Term.Native; Term.Projection ]);
  it "should compare a solved projection without caching a trial's result"
    (fun () ->
      let st = Term.create ~max_steps:50_000 () in
      let binder = Term.explicit "x" and body = Term.Var 1 in
      let meta = Term.fresh_meta st in
      let args = Term.spine_of [ variable 1; variable 2 ] in
      let close v =
        let rec nest remaining v =
          if remaining = 0 then v
          else nest (remaining - 1) (Term.VRigid (0, Term.spine_of [ v ]))
        in
        { Term.body; env = cells [ nest 64 v ] }
      in
      let flexible = close (Term.VFlex (meta, args)) in
      let left = close (variable 1) and right = close (variable 2) in
      Eval.with_record_lines st (fun () ->
          Term.charge st 8192;
          let check index selected other =
            let trial =
              Unify.trial ~commit:false st (fun () ->
                  let solution =
                    eval st []
                      (Term.Lam (binder, Term.Lam (binder, Term.Var index)))
                  in
                  Unify.set_solution st meta solution;
                  require
                    (Unify.same_captures st flexible selected)
                    "missed solved projection";
                  require
                    (Unify.same_captures st selected flexible)
                    "missed reversed projection";
                  require
                    (not (Unify.same_captures st flexible other))
                    "accepted the wrong slot";
                  require
                    (not (Unify.matching_captures st 1024 flexible selected))
                    "stored a solution-dependent witness";
                  let wrap c = Term.VLam (binder, c) in
                  require
                    (not (Unify.convertible st 3 (wrap flexible) (wrap other)))
                    "compared a different argument")
            in
            assert_eq ~expected:Unify.Fits trial;
            assert_eq ~expected:None st.metas.(meta).solution;
            require
              (not (Unify.same_captures st flexible selected))
              "reused a rolled-back projection"
          in
          check 1 left right;
          check 0 right left));
  it "should require an exactly saturated projection of a plain argument"
    (fun () ->
      let st = Term.create () in
      let binder = Term.explicit "x" and body = Term.Var 1 in
      let meta = Term.fresh_meta st in
      Unify.set_solution st meta
        (eval st [] (Term.Lam (binder, Term.Lam (binder, Term.Var 1))));
      let close v = { Term.body; env = cells [ v ] } in
      let x = variable 0 and y = variable 1 in
      let compare args =
        Unify.same_captures st (close (Term.VFlex (meta, args))) (close x)
      in
      Eval.with_record_lines st (fun () ->
          require
            (compare (Term.spine_of [ x; y ]))
            "missed the oldest argument";
          require (not (compare (Term.spine_of [ x ]))) "partial projection";
          require (not (compare (Term.spine_of [ x; x; y ]))) "extra argument";
          require
            (not (compare (Term.EProj (0, 1) :: Term.spine_of [ x ])))
            "projection elimination";
          require
            (not
               (compare
                  (Term.spine_of [ Term.VRigid (0, Term.spine_of [ y ]); y ])))
            "applied variable";
          require
            (not
               (Unify.matching_spines st
                  (Term.spine_of [ Term.VFlex (meta, Term.spine_of [ x; y ]) ])
                  (Term.spine_of [ x ])))
            "used a solution for spine comparison";
          let at_arity n =
            let rec wrap count result =
              if count = 0 then result
              else wrap (count - 1) (Term.Lam (binder, result))
            in
            let id = Term.fresh_meta st in
            Unify.set_solution st id (eval st [] (wrap n (Term.Var (n - 1))));
            let spine = Term.spine_of (List.init n variable) in
            Unify.same_captures st (close (Term.VFlex (id, spine))) (close x)
          in
          require (at_arity 32) "missed the last supported binder";
          require (not (at_arity 33)) "exceeded the projection scan bound";
          st.call_inference <- Term.Lossy;
          require (not (compare (Term.spine_of [ x; y ]))) "lossy comparison"));
  it "should retain new completed captures after saturating a bucket" (fun () ->
      let st = Term.create ~max_steps:30_000 () in
      let body = Term.Var 1 in
      let close leaf =
        let rec copy n value =
          if n = 0 then value
          else
            copy (n - 1)
              (Term.VRigid (n, [ Term.EApp { Term.operand_raw = value } ]))
        in
        { Term.body; env = [ { Term.operand_raw = copy 64 (variable leaf) } ] }
      in
      Eval.with_record_lines st (fun () ->
          let check a b =
            require (Unify.matching_captures st 256 a b) "lost equal copies"
          in
          for _ = 1 to 17 do
            check
              (close (Sys.opaque_identity 0))
              (close (Sys.opaque_identity 0))
          done;
          let a = close 0 and b = close 0 in
          check a b;
          require (Unify.matching_captures st 2 a b) "revisited a recent pair";
          require
            (not (Unify.matching_captures st 256 a (close 1)))
            "accepted a different leaf"));
  it "should compare both the call and its result in a captured environment"
    (fun () ->
      let st = Term.create () in
      st.Term.call_inference <- Term.Lossy;
      let body = Term.Var 1 in
      let close f arg result =
        {
          Term.body;
          Term.env =
            [
              {
                Term.operand_raw =
                  Term.VCall
                    ( f,
                      [ Term.EApp { Term.operand_raw = variable arg } ],
                      variable result );
              };
            ];
        }
      in
      Eval.with_record_lines st (fun () ->
          let check expected v =
            assert_eq ~expected (Unify.matching_captures st 128 (close 3 0 1) v)
          in
          check true (close 3 0 1);
          check false (close 4 0 1);
          check false (close 3 2 1);
          check false (close 3 0 2);
          assert_eq ~expected:false
            (Unify.matching_captures st 1 (close 3 0 1)
               (close (Sys.opaque_identity 3) 0 1))));
  it "should preserve solving and exhaustion when inspecting captures"
    (fun () ->
      let st = Term.create ~max_steps:40_000 () in
      st.Term.faces <- { st.faces with Term.path = Term.erased };
      let binder = Term.explicit "x" and body = Term.Var 1 in
      let close v =
        Term.VLam
          (binder, { Term.body; Term.env = [ { Term.operand_raw = v } ] })
      in
      let m = Term.fresh_meta st in
      let x = close (Term.VFlex (m, [])) and y = close (variable 0) in
      Eval.with_record_lines st (fun () ->
          Term.charge st 8192;
          assert_eq ~expected:Unify.Fits
            (Unify.trial ~commit:false st (fun () ->
                 Unify.equate st 1 x (close (Term.VLit (Term.Nat 3)))));
          assert_eq ~expected:None st.metas.(m).Term.solution;
          require (not (Unify.convertible st 1 x y)) "stale solution";
          Term.charge st 8192;
          Unify.equate st 1 x (close (Term.VLit (Term.Nat 4)));
          assert_eq ~expected:(Some (Term.VLit (Term.Nat 4)))
            st.metas.(m).Term.solution);
      raises ~expected:"step limit"
        ~matches:(function
          | Term.Resource_exhausted Term.Steps -> true | _ -> false)
        (fun () ->
          Eval.with_record_lines st (fun () ->
              Term.charge st (st.fuel - 1);
              Unify.equate st 1 (close (variable 0)) (close (variable 0))));
      equal_int ~expected:(-1) st.scope.capture_after;
      equal_int ~expected:0 (Array.length st.scope.captures))
