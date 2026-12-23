let assert_eq, equal_int, raises, require =
  Test.(assert_eq, equal_int, raises, require)

let cells, mismatch, set, set_value, variable =
  Unify_fixture_test.(cells, mismatch, set, set_value, variable)

module Transport = Unify.Transport

let register it =
  let constructor st =
    let id, _, _ = Unify_fixture_test.pair st ~irrelevant:false in
    fun v -> Term.VCon (id, cells [ v; set_value ])
  in
  let rec tree n leaf =
    if n = 0 then Term.VLit (Term.Nat (Sys.opaque_identity leaf))
    else
      let child = tree (n - 1) leaf in
      Term.VRigid (0, Term.spine_of [ child; variable 0; child ])
  in
  let retry_fixture st =
    let add name definition =
      Term.add_global st ~name ~type_:set ~type_value:set_value definition
    in
    let names =
      { Term.interval = -1; endpoints = Term.no_faces.endpoints; negation = -1 }
    in
    let move = add "move" (Term.Primitive (Term.Kan (Term.Transport, names))) in
    let path = add "Path" Term.Axiom in
    st.faces <- { Term.no_faces with path; transport = move };
    let partial =
      add "partial"
        (Term.Function
           {
             tree = Some (Term.Bind (Term.Bind (Term.Body (Term.Var 1))));
             constant = None;
             builtin = None;
           })
    in
    let pair = constructor st in
    let family = Eval.Fields.constant_line set_value in
    let input face k =
      let base = pair (tree 16 k) in
      let v =
        Term.VDef
          (move, Term.spine_of [ Term.zero_level; family; variable face; base ])
      in
      Term.VDef (partial, Term.spine_of [ v ])
    in
    fun ?(face = 1) ?(left = 0) ?(right = 0) arguments ->
      {
        Term.left = input 1 left;
        right = input face right;
        level = 3;
        origin = 5;
        inversion = 0;
        arguments;
        guarded = false;
      }
  in
  it
    "should share a rebuilt transport base across inspections in one retry pass"
    (fun () ->
      List.iter
        (fun eval_mode ->
          let st = Term.create ~eval_mode () in
          let equation = retry_fixture st in
          let run equations =
            st.postponed <- List.rev equations;
            let before = st.fuel in
            assert_eq ~expected:None (Unify.retry st);
            require
              (st.scope.transport_reads = Null)
              "retained a transport read";
            assert_eq ~expected:[||] st.scope.captures;
            assert_eq ~expected:[] st.postponed;
            before - st.fuel
          in
          let cold = run [ equation 0 ] in
          require (cold > Transport.admission) "small fixture";
          let warm = run [ equation 0; equation 1 ] in
          require
            (warm > cold && warm < cold + Transport.probe_budget + 32)
            "repeated base";
          equal_int ~expected:cold (run [ equation 1 ]))
        [ Term.Reference; Term.Cached; Term.Projection; Term.Native ]);
  it "should recheck the face and both ordered bases before accepting a retry"
    (fun () ->
      let st = Term.create () in
      let equation = retry_fixture st in
      let reject next =
        st.postponed <- [ next; equation 0 ];
        require
          (match Unify.retry st with Some bad -> bad == next | None -> false)
          "missed mismatch";
        require (st.scope.transport_reads = Null) "retained a transport read";
        equal_int ~expected:0 st.depth
      in
      reject (equation ~left:1 0);
      reject (equation ~right:1 0);
      reject (equation ~face:2 0));
  it "should key a unique inspection by ordered inputs and binder level"
    (fun () ->
      let st = Term.create () in
      let make i =
        Term.VCall
          (1, Term.spine_of [ variable (Sys.opaque_identity i) ], set_value)
      in
      let left = make 0 and right = make 0 in
      Eval.with_record_lines st (fun () ->
          let mode = Unify.inspect st in
          let visits = ref 0 in
          let check (mode @ local) level a b (action @ local) =
            Transport.compare_calls st mode level a b (fun () ->
                incr visits;
                Term.charge st 4096;
                action ())
            [@nontail]
          in
          let plain () = () in
          (match check mode 2 left right (fun () -> raise Term.Mismatch) with
          | exception Term.Mismatch -> ()
          | _ -> Test.fail "lost the first mismatch");
          check mode 2 left right (fun () -> ignore (Unify.can_solve mode));
          check mode 2 left right plain;
          equal_int ~expected:2 !visits;
          check mode 3 left right plain;
          check mode 2 right left plain;
          check mode 2 left (make 1) plain;
          check (Unify.inspect st) 2 left right plain;
          equal_int ~expected:6 !visits;
          Term.withhold_definitions st;
          check mode 2 left right plain;
          equal_int ~expected:7 !visits;
          st.fuel <- 0;
          (match check mode 2 left right plain with
          | exception Term.Resource_exhausted Term.Steps -> ()
          | _ -> Test.fail "lost the step limit");
          equal_int ~expected:7 !visits;
          match mode with
          | Unify.Inspect p -> require p.replay "lost the replay request"
          | _ -> Test.fail "missing inspector"));
  it "should share closed pairs only inside one lossy inspection" (fun () ->
      let check eval_mode =
        let st = Term.create ~eval_mode ~max_steps:200_000 () in
        st.call_inference <- Term.Lossy;
        let m = Term.fresh_meta st in
        let zero = Term.Body (Term.Lit (Term.Nat 0)) in
        let id =
          Term.add_global st ~name:"ignore" ~type_:set ~type_value:set_value
            (Term.Function
               {
                 tree = Some (Term.Bind (Term.Bind (Term.Bind zero)));
                 constant = None;
                 builtin = None;
               })
        in
        let rec build n x =
          if n = 0 then Term.VLit (Term.Nat x)
          else
            let p = build (n - 1) x in
            let spine = Term.spine_of [ p; variable 0; p ] in
            Term.VCall (id, spine, Term.VLit (Term.Nat 0))
        in
        let left = build 18 1 and right = build 18 2 in
        Eval.with_record_lines st (fun () ->
            Unify.set_solution st m set_value;
            let mode = Unify.inspect st in
            let compare (mode @ local) l r =
              let start = st.fuel in
              Unify.unify st mode 0 l r;
              start - st.fuel
            in
            require (compare mode left right > 1024) "skipped the first read";
            equal_int ~expected:1 (compare mode left right);
            require (compare mode right left > 1) "reversed the call pair";
            require
              (compare (Unify.inspect st) left right > 1024)
              "shared two inspectors";
            Term.withhold_definitions st;
            require (compare mode left right > 1024) "ignored a retraction")
      in
      List.iter check
        [ Term.Reference; Term.Cached; Term.Projection; Term.Native ]);
  it "should never publish an incomplete or effectful call inspection"
    (fun () ->
      let st = Term.create () in
      st.call_inference <- Term.Lossy;
      let m = Term.fresh_meta st in
      let call x =
        Term.VCall (1, Term.spine_of [ Term.VLit (Term.Nat x) ], set_value)
      in
      let left = call 1 and right = call 2 in
      Eval.with_record_lines st (fun () ->
          let mode = Unify.inspect st in
          let visits = ref 0 in
          let check ?(level = 0) (action @ local) =
            Transport.compare_calls st mode level left right (fun () ->
                incr visits;
                Term.charge st 4096;
                action ())
            [@nontail]
          in
          let plain () = () in
          check plain;
          Unify.set_solution st m set_value;
          (match check (fun () -> raise Term.Mismatch) with
          | () -> Test.fail "lost a mismatch"
          | exception Term.Mismatch -> ());
          check (fun () -> ignore (Unify.observed_arguments st));
          check (fun () -> ignore (Term.fresh_meta st));
          check (fun () -> ignore (Unify.can_solve mode));
          check plain;
          equal_int ~expected:5 !visits;
          check ~level:1 plain;
          st.scope.reading_line <- true;
          check plain;
          st.scope.reading_line <- false;
          st.origin <- st.origin + 1;
          check plain;
          equal_int ~expected:8 !visits;
          st.depth <- st.max_depth - 256;
          check plain;
          st.depth <- 0;
          equal_int ~expected:9 !visits;
          st.fuel <- 0;
          (match check plain with
          | () -> Test.fail "lost the step limit"
          | exception Term.Resource_exhausted Term.Steps -> ());
          equal_int ~expected:9 !visits;
          match mode with
          | Unify.Inspect p -> require p.replay "lost a replay request"
          | _ -> Test.fail "missing inspector"));
  let lossy_fixture () =
    let st = Term.create () in
    let equation = retry_fixture st in
    st.call_inference <- Term.Lossy;
    let call argument image =
      Term.VCall
        (st.faces.transport, Term.spine_of [ variable argument ], variable image)
    in
    (st, equation, call)
  in
  let check_scope cubical =
    let st, _, call = lossy_fixture () in
    if not cubical then st.faces <- { st.faces with path = -1 };
    let visits = ref 0 in
    let check ?(level = 3) ?(mode = Unify.Solve) l r =
      Transport.compare_calls st mode level l r (fun () ->
          incr visits;
          Term.charge st Transport.admission)
    in
    let same () = check (call 0 2) (call 1 2) in
    Eval.with_record_lines st (fun () ->
        Transport.with_call_checks st (fun () ->
            same ();
            same ();
            equal_int ~expected:1 !visits;
            check (call 0 2) (call 0 2);
            check (call 0 1) (call 1 2);
            check (call 1 2) (call 0 2);
            check ~level:4 (call 0 2) (call 1 2);
            check ~mode:Unify.Read (call 0 2) (call 1 2);
            equal_int ~expected:6 !visits;
            mismatch (fun () ->
                Transport.with_call_checks st (fun () ->
                    same ();
                    raise Term.Mismatch));
            same ();
            equal_int ~expected:7 !visits;
            st.origin <- st.origin + 1;
            same ();
            equal_int ~expected:8 !visits;
            for level = 5 to 20 do
              check ~level (call 0 2) (call 1 2)
            done;
            match st.scope.call_checks with
            | Null -> Test.fail "lost the call scope"
            | This entries ->
                equal_int ~expected:Transport.call_capacity
                  (List.length entries)));
    require (st.scope.call_checks = Null) "retained a solving scope"
  in
  it "should recheck ordered calls in a cubical solving scope" (fun () ->
      check_scope true);
  it "should recheck ordered calls in an ordinary lossy solving scope"
    (fun () -> check_scope false);
  it "should rerun calls after a failed or effectful comparison" (fun () ->
      let test change =
        let st, equation, call = lossy_fixture () in
        let meta = Term.fresh_meta st in
        let ran = ref false in
        let run action =
          Transport.compare_calls st Unify.Solve 3 (call 0 2) (call 1 2)
            (fun () ->
              Term.charge st Transport.admission;
              action ())
        in
        Eval.with_record_lines st (fun () ->
            Transport.with_call_checks st (fun () ->
                (try run (fun () -> change st meta (equation 0))
                 with Term.Mismatch -> ());
                run (fun () -> ran := true)));
        require !ran "reused an incomplete comparison"
      in
      test (fun _ _ _ -> raise Term.Mismatch);
      test (fun st _ _ -> ignore (Unify.observed_arguments st));
      test (fun st _ _ -> ignore (Term.fresh_meta st));
      test (fun st _ q -> st.postponed <- [ q ]);
      test (fun st m _ -> Unify.set_solution st m set_value);
      test (fun st m _ ->
          assert_eq ~expected:Unify.Fits
            (Unify.trial ~commit:false st (fun () ->
                 Unify.set_solution st m set_value))));
  let entries st =
    match st.Term.scope.transport_reads with
    | Null -> Test.fail "no retry pass"
    | This entries -> entries
  in
  let read ?(level = 3) ?(projections = 0) ?(engine = Unify.engine) st left
      right =
    let before = st.Term.fuel in
    Eval.with_record_lines st (fun () ->
        Transport.compare_base engine st (Unify.inspect st) level projections
          left right [@nontail]);
    before - st.fuel
  in
  it "should require the same retry context and enough stack for the saved read"
    (fun () ->
      let st = Term.create () in
      let equation = retry_fixture st in
      let pair = constructor st in
      let a = pair (tree 16 0) and b = pair (tree 16 0) in
      let check change =
        Transport.with_reads st (fun () ->
            let cold = read st a b in
            equal_int ~expected:1 (List.length (entries st));
            let saved = List.hd (entries st) in
            let retry = read st a b in
            equal_int ~expected:1 retry;
            equal_int ~expected:cold (change saved))
      in
      check (fun _ -> read ~level:4 st a b);
      check (fun _ -> read ~projections:1 st a b);
      check (fun _ ->
          st.origin <- 11;
          read st a b);
      check (fun _ ->
          st.inversion_depth <- 2;
          read st a b);
      check (fun _ ->
          st.postponed <- [ equation 0 ];
          read st a b);
      check (fun _ ->
          ignore (Term.fresh_meta st);
          read st a b);
      check (fun entry ->
          st.depth <- st.max_depth - entry.base_bound - 255;
          read st a b);
      st.depth <- 0;
      Transport.with_reads st (fun () ->
          let _ = read st a b in
          let bound = (List.hd (entries st)).base_bound in
          st.depth <- 300;
          equal_int ~expected:1 (read st a b);
          require
            (st.scope.depth_bound >= 300 + bound)
            "lost the translated peak"));
  it "should distinguish new solutions and equal counts after rollback"
    (fun () ->
      let st = Term.create () in
      let id = Term.fresh_meta st in
      let pair = constructor st in
      let lhs =
        pair (Term.VRigid (0, Term.spine_of [ Term.VFlex (id, []); tree 16 0 ]))
      in
      let rhs =
        pair (Term.VRigid (0, Term.spine_of [ variable 1; tree 16 0 ]))
      in
      let other = Term.fresh_meta st in
      Transport.with_reads st (fun () ->
          let first () =
            Unify.set_solution st id (variable 1);
            let cold = read st lhs rhs in
            equal_int ~expected:1 (read st lhs rhs);
            Unify.set_solution st other set_value;
            equal_int ~expected:cold (read st lhs rhs)
          in
          assert_eq ~expected:Unify.Fits (Unify.trial ~commit:false st first);
          Unify.set_solution st id (variable 2);
          mismatch (fun () -> ignore (read st lhs rhs))));
  it "should keep solving and unobserved reads outside the inspection table"
    (fun () ->
      let st = Term.create () in
      let pair = constructor st in
      let a = pair (tree 16 0) and b = pair (tree 16 0) in
      Transport.with_reads st (fun () ->
          let cold = read st a b in
          let check (mode @ local) =
            let before = st.fuel in
            Eval.with_record_lines st (fun () ->
                Transport.compare_base Unify.engine st mode 3 0 a b);
            equal_int ~expected:cold (before - st.fuel)
          in
          check Unify.Solve;
          check Unify.Read;
          let replay = Unify.inspect st in
          ignore (Unify.can_solve replay);
          check replay;
          let inspect () = check (Unify.inspect st) [@nontail] in
          st.scope.reading_line <- true;
          inspect ();
          st.scope.reading_line <- false;
          st.scope.reading_endpoint <- true;
          inspect ();
          st.scope.reading_endpoint <- false;
          st.scope.flexible_scrutinee <- This a;
          inspect ();
          st.scope.flexible_scrutinee <- Null;
          st.call_inference <- Term.Lossy;
          inspect ();
          st.call_inference <- Term.Marked Term.Inference_ids.empty;
          inspect ();
          st.call_inference <- Term.Unique;
          Eval.with_operand_capture st ~quotation:Term.erased ~return:None
            inspect;
          st.rewriting <-
            { Term.no_rewriting with heads = [: 0 :]; rules = [: [] :] };
          inspect ();
          equal_int ~expected:1 (List.length (entries st))));
  let charged cost =
    { Unify.engine with unify = (fun st _ _ _ _ -> Term.charge st cost) }
  in
  it
    "should count captures across all four fields without demanding a pending \
     call" (fun () ->
      let st = Term.create () in
      let id, _, _ = Unify_fixture_test.pair st ~irrelevant:false in
      let pair xs = Term.VCon (id, cells xs) in
      let close n =
        { Term.env = cells (List.init n variable); body = Term.Var 0 }
      in
      let binder = Term.explicit "x" in
      let small = Term.VLam (binder, close 4) in
      let both = pair [ small; small ] in
      let check a b window =
        Transport.with_reads st (fun () ->
            let cost = read ~engine:(charged Transport.admission) st a b in
            equal_int ~expected:Transport.admission cost;
            match entries st with
            | [] -> equal_int ~expected:0 window
            | [ entry ] ->
                require (window > 0) "retained an inadmissible pair";
                equal_int ~expected:window entry.base_window
            | _ -> Test.fail "extra admissions")
      in
      let field v window =
        List.iter
          (fun other ->
            check both other window;
            check other both window)
          [ pair [ small; v ]; pair [ v; small ] ]
      in
      List.iter
        (fun (n, window) ->
          field (Term.VLam (binder, close n)) window;
          field (Term.VPi (binder, set_value, close n)) window)
        [
          (10, Transport.capacity);
          (11, Transport.short_window);
          (20, Transport.short_window);
          (21, 0);
        ];
      let reduct = Atomic.make None in
      field (Term.VPending { callee = Term.erased; arguments = []; reduct }) 0;
      assert_eq ~expected:None (Atomic.get reduct);
      let wide = pair [ small; small; small ] in
      check wide wide 0);
  it "should recheck a changed capture in a recently rebuilt wide base"
    (fun () ->
      let st = Term.create () in
      let id, _, _ = Unify_fixture_test.pair st ~irrelevant:false in
      let binder = Term.explicit "x" in
      let base width first =
        let env = cells (variable first :: List.init (width - 1) variable) in
        let field = Term.VLam (binder, { Term.env; body = Term.Var 1 }) in
        Term.VCon (id, cells [ tree 16 0; field ])
      in
      Transport.with_reads st (fun () ->
          let compare first = read ~level:20 st (base 18 0) (base 8 first) in
          require (compare 0 >= Transport.admission) "small fixture";
          equal_int ~expected:Transport.short_window
            (List.hd (entries st)).base_window;
          require (compare 0 <= Transport.probe_budget + 1) "repeated wide base";
          mismatch (fun () -> ignore (compare 1))));
  it
    "should release earlier graphs when switching size classes in either \
     direction" (fun () ->
      let st = Term.create () in
      let pair = constructor st in
      let binder = Term.explicit "x" in
      let wide () =
        pair
          (Term.VLam
             ( binder,
               { Term.env = cells (List.init 14 variable); body = Term.Var 0 }
             ))
      in
      let engine = charged Transport.admission in
      let add level =
        let v = pair (variable 0) in
        ignore (read ~engine ~level st v v)
      in
      let levels () = List.map (fun e -> e.Term.base_level) (entries st) in
      Transport.with_reads st (fun () ->
          for level = 1 to 5 do
            add level
          done;
          let inspect () = read ~level:20 ~engine st (wide ()) (wide ()) in
          equal_int ~expected:Transport.admission (inspect ());
          assert_eq ~expected:[ 20 ] (levels ());
          let add_wide level =
            ignore (read ~level ~engine st (wide ()) (wide ()))
          in
          add_wide 21;
          add_wide 22;
          require (inspect () < Transport.admission) "lost a recent wide read";
          assert_eq ~expected:[ 22; 21; 20 ] (levels ());
          add_wide 23;
          assert_eq ~expected:[ 23; 22; 21 ] (levels ());
          equal_int ~expected:Transport.admission (inspect ());
          add 21;
          add 22;
          assert_eq ~expected:[ 22; 21 ] (levels ())));
  it "should release obsolete graphs when admitting a new retry context"
    (fun () ->
      let st = Term.create () in
      let equation = retry_fixture st in
      let pair = constructor st in
      let add level =
        let v = pair (variable 0) in
        ignore (read ~level ~engine:(charged Transport.admission) st v v)
      in
      let check change =
        Transport.with_reads st (fun () ->
            add 1;
            add 2;
            equal_int ~expected:2 (List.length (entries st));
            change ();
            add 3;
            assert_eq ~expected:[ 3 ]
              (List.map (fun e -> e.Term.base_level) (entries st)))
      in
      check (fun () -> st.origin <- 42);
      check (fun () -> st.inversion_depth <- 1);
      check (fun () -> st.postponed <- [ equation 0 ]);
      check (fun () -> ignore (Term.fresh_meta st));
      let meta = Term.fresh_meta st in
      check (fun () ->
          assert_eq ~expected:Unify.Fits
            (Unify.trial ~commit:false st (fun () ->
                 Unify.set_solution st meta set_value)));
      check (fun () -> Unify.set_solution st meta set_value));
  it
    "should admit only a completed inspection that requested no replay and \
     used no argument depth" (fun () ->
      let st = Term.create () in
      let pair = constructor st in
      let x = pair (variable 0) and y = pair (variable 0) in
      Transport.with_reads st (fun () ->
          let run engine = ignore (read ~engine st x y) in
          run (charged (Transport.admission - 1));
          assert_eq ~expected:[] (entries st);
          run
            {
              Unify.engine with
              unify =
                (fun st mode _ _ _ ->
                  Term.charge st Transport.admission;
                  ignore (Unify.can_solve mode));
            };
          assert_eq ~expected:[] (entries st);
          run
            {
              Unify.engine with
              unify =
                (fun st _ _ _ _ ->
                  Term.charge st Transport.admission;
                  ignore (Unify.observed_arguments st));
            };
          assert_eq ~expected:[] (entries st);
          mismatch (fun () ->
              run
                {
                  Unify.engine with
                  unify =
                    (fun st _ _ _ _ ->
                      Term.charge st Transport.admission;
                      raise Term.Mismatch);
                });
          assert_eq ~expected:[] (entries st);
          run (charged Transport.admission);
          equal_int ~expected:1 (List.length (entries st))));
  it
    "should charge failed graph probes and fall through when a local budget \
     runs out" (fun () ->
      let st = Term.create () in
      let pair = constructor st in
      let inspect () = read st (pair (tree 16 0)) (pair (tree 16 0)) in
      Transport.with_reads st (fun () ->
          let cold = inspect () in
          let first = List.hd (entries st) in
          first.base_budget <- 5;
          equal_int ~expected:(cold + 5) (inspect ());
          equal_int ~expected:0 first.base_budget;
          equal_int ~expected:2 (List.length (entries st));
          require
            (inspect () <= Transport.probe_budget + 1)
            "ignored the new success"));
  it "should bound retained bases and restore the outer table on both exits"
    (fun () ->
      let st = Term.create () in
      let pair = constructor st in
      let check i =
        let x = pair (variable i) in
        ignore
          (read ~level:(i + 1) ~engine:(charged Transport.admission) st x x)
      in
      Transport.with_reads st (fun () ->
          for i = 0 to Transport.capacity do
            check i
          done;
          let saved = entries st in
          equal_int ~expected:Transport.capacity (List.length saved);
          equal_int ~expected:2 (List.hd (List.rev saved)).base_level;
          Transport.with_reads st (fun () ->
              assert_eq ~expected:[] (entries st);
              check 0);
          require (saved == entries st) "lost the outer pass";
          mismatch (fun () ->
              Transport.with_reads st (fun () ->
                  check 1;
                  raise Term.Mismatch));
          require (saved == entries st) "lost the outer pass on failure"));
  it "should propagate global step exhaustion and release temporary graphs"
    (fun () ->
      let st = Term.create () in
      let pair = constructor st in
      let run () =
        Transport.with_reads st (fun () ->
            let inspect () =
              ignore (read st (pair (tree 16 0)) (pair (tree 16 0)))
            in
            inspect ();
            Term.charge st (st.fuel - 100);
            inspect ())
      in
      raises ~expected:"step budget"
        ~matches:(function
          | Term.Resource_exhausted Term.Steps -> true | _ -> false)
        run;
      require
        (st.scope.transport_reads = Null)
        "retained an exhausted comparison";
      assert_eq ~expected:[||] st.scope.captures;
      equal_int ~expected:0 st.fuel)
