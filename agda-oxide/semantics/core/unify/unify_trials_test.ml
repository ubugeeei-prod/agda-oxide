let require, equal_int, raises, assert_eq =
  Test.(require, equal_int, raises, assert_eq)

let set, set_value, eval, variable, record_fixture, pair =
  Unify_fixture_test.(set, set_value, eval, variable, record_fixture, pair)

let register it =
  it "should keep a single direct flexible equation eligible for retry"
    (fun () ->
      let st = Term.create () in
      st.call_inference <- Term.Lossy;
      let x = variable 0 in
      let hole = Term.VFlex (Term.fresh_meta st, []) in
      Unify.postpone st Unify.Solve 1 x hole;
      let saved = st.postponed in
      let q = { (List.hd saved) with Term.arguments = 1 } in
      let check expected pending =
        st.postponed <- pending;
        assert_eq ~expected (Unify.retryable st 1 saved)
      in
      let reads = st.scope.argument_reads in
      check true (q :: saved);
      require (reads < st.scope.argument_reads) "unrecorded delay depth";
      check true ({ q with left = hole; right = x } :: saved);
      check false ({ q with right = x } :: saved);
      check false ({ q with guarded = true } :: saved);
      check false ({ q with level = 2 } :: saved);
      check false ({ q with inversion = 1 } :: saved);
      check false ({ q with arguments = 2 } :: saved);
      check false (q :: q :: saved);
      let ends = { Term.zero = 7; one = 8; min = -1; max = -1 } in
      st.faces <- { st.faces with endpoints = ends };
      let at i =
        let arg = Term.EApp { Term.operand_raw = Term.VDef (i, []) } in
        { q with Term.right = Term.VFlex (0, [ arg ]) }
      in
      let paired expected delays =
        st.postponed <- delays @ saved;
        assert_eq ~expected (Unify.paired_endpoints st 1 saved)
      in
      let reads = st.scope.argument_reads in
      paired true [ at 8; at 7 ];
      require (reads < st.scope.argument_reads) "unrecorded endpoint depth";
      paired false [ at 7; at 7 ];
      paired false [ { (at 7) with guarded = true }; at 8 ];
      paired false [ at 7; at 8; q ];
      st.call_inference <- Term.Unique;
      check false (q :: saved));
  it "should stop a retained call trial after a nested delay" (fun () ->
      let check eval_mode =
        let st = Term.create ~eval_mode ~max_steps:3000 () in
        st.call_inference <- Term.Lossy;
        let binder = Term.explicit "x" in
        let id =
          Unify_fixture_test.function_of st "call"
            (Term.Pi (binder, set, set))
            (Term.Bind (Term.Body (Term.Var 0)))
        in
        let hole = Term.fresh_meta st in
        let x = variable 0 and y = variable 1 in
        let blocked = Term.VFlex (hole, Term.spine_of [ x; y; x ]) in
        let under value =
          Term.VLam
            ( binder,
              { Term.env = [ { Term.operand_raw = value } ]; body = Term.Var 1 }
            )
        in
        let rec expensive n body =
          if n = 0 then body
          else expensive (n - 1) (Term.App (Term.Def id, body))
        in
        let delayed n =
          Term.VLam (binder, { Term.env = []; body = expensive n (Term.Var 0) })
        in
        let call arg tail =
          Term.VCall (id, Term.spine_of [ under arg; tail ], arg)
        in
        let left = call blocked (delayed 2000) and right = call x (delayed 0) in
        Unify.postpone st Unify.Solve 2 blocked x;
        let saved = st.postponed in
        assert_eq ~expected:false (Unify.lossy_compare st 2 left right);
        require (saved == st.postponed) "the trial replaced the prior equation";
        equal_int ~expected:1 (Term.meta_count st);
        equal_int ~expected:0 (Term.solved_count st);
        equal_int ~expected:0 (Term.depth st);
        (* Without speculation, the suffix still has to be checked. *)
        let st = Term.fork st ~fuel:3000 in
        match (left, right) with
        | Term.VCall (_, xs, _), Term.VCall (_, ys, _) ->
            raises ~expected:"step budget"
              ~matches:(function
                | Term.Resource_exhausted Term.Steps -> true | _ -> false)
              (fun () -> Unify.unify_stuck_spines st Unify.Solve 2 id xs ys)
        | _ -> assert false
      in
      List.iter check
        [ Term.Reference; Term.Cached; Term.Projection; Term.Native ]);
  it "should share a solved application only at its entry solution state"
    (fun () ->
      let check eval_mode =
        let st = Term.create ~eval_mode () in
        st.call_inference <- Term.Lossy;
        let binder = Term.explicit "x" in
        let id =
          Unify_fixture_test.function_of st "identity"
            (Term.Pi (binder, set, set))
            (Term.Bind (Term.Body (Term.Var 0)))
        in
        let rec nest n body =
          if n = 0 then body else nest (n - 1) (Term.App (Term.Def id, body))
        in
        let meta = Term.fresh_meta st and other = Term.fresh_meta st in
        let body = nest 1600 (Term.Var 0) in
        let solution = Term.VLam (binder, { Term.env = []; body }) in
        Unify.set_solution st meta solution;
        let read i =
          let spine = Term.spine_of [ variable i ] in
          let before = Term.remaining_steps st in
          let result = Eval.force st (Term.VFlex (meta, spine)) in
          assert_eq ~expected:(variable i) result;
          before - Term.remaining_steps st
        in
        (* The variable 0 alone would be the metavariable's own context,
           whose instance outlives this scope. *)
        let cost = read 1 in
        require (cost >= 4096) "expected an expensive application";
        Eval.with_record_lines st (fun () ->
            equal_int ~expected:cost (read 1);
            require (read 1 < 16) "missed the completed application";
            require (read 2 >= cost) "reused a different argument";
            let trial =
              Unify.trial ~commit:false st (fun () ->
                  Unify.set_solution st other set_value;
                  equal_int ~expected:cost (read 1))
            in
            assert_eq ~expected:Unify.Fits trial;
            require (read 1 < 16) "lost the restored entry";
            Unify.set_solution st other set_value;
            equal_int ~expected:cost (read 1));
        equal_int ~expected:0 (Array.length st.scope.call_reads);
        equal_int ~expected:cost (read 1)
      in
      List.iter check
        [ Term.Reference; Term.Cached; Term.Projection; Term.Native ]);
  it "should isolate repeated transport bounds across a trial" (fun () ->
      let module Calls = Eval.Sealed.Calls in
      let check eval_mode =
        let st = Term.create ~eval_mode () in
        st.call_inference <- Term.Lossy;
        let meta = Term.fresh_meta st in
        let tree =
          Term.VCon
            ( Term.erased,
              List.init 256 (fun i ->
                  let value =
                    if i = 0 then Term.VFlex (meta, []) else variable 4
                  in
                  { Term.operand_raw = value }) )
        in
        let read level =
          let before = Term.remaining_steps st in
          equal_int ~expected:level (Eval.transport_bound st tree);
          before - Term.remaining_steps st
        in
        let repeat level =
          require (read level >= 257) "reused an unrelated bound";
          ignore (read level);
          equal_int ~expected:1 (read level)
        in
        Eval.with_record_lines st (fun () ->
            repeat 5;
            let trial =
              Unify.trial ~commit:false st (fun () ->
                  Unify.set_solution st meta (variable 8);
                  raises ~expected:"interruption"
                    ~matches:(function Exit -> true | _ -> false)
                    (fun () ->
                      Calls.within st (fun () ->
                          repeat 9;
                          raise Exit));
                  require (read 9 >= 257) "leaked a failed reduction";
                  Calls.within st (fun () -> repeat 9))
            in
            assert_eq ~expected:Unify.Fits trial;
            equal_int ~expected:1 (read 5));
        require (read 5 >= 257) "leaked the outer scope"
      in
      List.iter check
        [ Term.Reference; Term.Cached; Term.Projection; Term.Native ]);
  it "should distinguish a successful probe from mismatch and blocking"
    (fun () ->
      let st = Term.create () in
      let meta = Term.fresh_meta st in
      let hole = Term.VFlex (meta, []) in
      assert_eq ~expected:Unify.Fits (Unify.probe_equate st 0 hole set_value);
      assert_eq ~expected:Unify.Waits
        (Unify.probe_equate st 1 hole (variable 0));
      assert_eq ~expected:Unify.Different
        (Unify.probe_equate st 0 set_value (Term.VDef (Term.level_type, [])));
      assert_eq ~expected:false (Term.meta_solved st meta);
      assert_eq ~expected:[] (Term.postponed st));
  it "should restore assignments and constraints after a failed trial"
    (fun () ->
      let st = Term.create () in
      let stalled = Term.fresh_meta st in
      Unify.equate st 1 (Term.VFlex (stalled, [])) (variable 0);
      let saved = Term.postponed st in
      let hole = Term.fresh_meta st in
      let function_type domain body =
        Term.VPi (Term.explicit "_", domain, { Term.env = []; Term.body })
      in
      let left = function_type (Term.VFlex (hole, [])) set in
      let right = function_type set_value (Term.Def Term.level_type) in
      let fuel = Term.remaining_steps st in
      require
        (not (Unify.try_equate st 1 left right))
        "mismatched result committed";
      require
        (not (Term.meta_solved st hole))
        "a failed trial assigned the domain";
      equal_int ~expected:0 (Term.solved_count st);
      require (Term.postponed st == saved) "a prior constraint changed";
      require (Term.remaining_steps st < fuel) "the trial refunded its work";
      require
        (Unify.try_equate st 1 left (function_type set_value set))
        "a matching result was rejected";
      require (Term.meta_solved st hole)
        "a successful trial lost its assignment";
      require
        (Term.postponed st == saved)
        "success discarded a prior constraint");
  it "should reclaim pruned metavariables after an undecided trial" (fun () ->
      let st = Term.create () in
      let hole = Term.fresh_meta st in
      let x = variable 0 and y = variable 1 in
      let repeated =
        Term.VFlex
          ( hole,
            [
              Term.EApp { Term.operand_raw = x };
              Term.EApp { Term.operand_raw = y };
              Term.EApp { Term.operand_raw = x };
            ] )
      in
      require
        (not (Unify.try_equate st 2 repeated x))
        "an undecided trial committed";
      equal_int ~expected:1 (Term.meta_count st);
      equal_int ~expected:0 (Term.solved_count st);
      require (not (Term.meta_solved st hole)) "pruning survived the rollback";
      require (Term.postponed st = []) "the speculative equation survived";
      equal_int ~expected:1 (Term.fresh_meta st));
  it "should let an outer trial undo what a nested trial committed" (fun () ->
      let st = Term.create () in
      let hole = Term.fresh_meta st and other = Term.fresh_meta st in
      let x = variable 0 and y = variable 1 in
      let repeated =
        Term.VFlex
          ( hole,
            [
              Term.EApp { Term.operand_raw = x };
              Term.EApp { Term.operand_raw = y };
              Term.EApp { Term.operand_raw = x };
            ] )
      in
      let outer =
        Unify.trial ~commit:false st (fun () ->
            (* The inner trial waits on the pruned equation and is undone. *)
            require
              (Unify.trial ~commit:true st (fun () ->
                   Unify.equate st 2 repeated x)
              = Unify.Waits)
              "the pruned equation did not wait";
            equal_int ~expected:2 (Term.meta_count st);
            require (Term.postponed st = []) "the inner equation survived";
            (* This one commits into the outer trial. *)
            require
              (Unify.trial ~commit:true st (fun () ->
                   Unify.equate st 2 (Term.VFlex (other, [])) set_value)
              = Unify.Fits)
              "a solvable equation did not fit";
            require (Term.meta_solved st other) "the inner commit was lost")
      in
      require (outer = Unify.Fits) "the outer trial did not fit";
      require
        (not (Term.meta_solved st other))
        "the outer rollback kept a solution";
      equal_int ~expected:2 (Term.meta_count st);
      equal_int ~expected:0 (Term.solved_count st);
      require (Term.postponed st = []) "a speculative equation survived");
  it "should roll back a probe that exhausts the metavariable budget" (fun () ->
      let st = Term.create ~max_metas:2 () in
      let hole = Term.fresh_meta st and family = Term.fresh_meta st in
      let x = variable 0 and y = variable 1 in
      let repeated =
        Term.VFlex
          ( family,
            [
              Term.EApp { Term.operand_raw = x };
              Term.EApp { Term.operand_raw = y };
              Term.EApp { Term.operand_raw = x };
            ] )
      in
      let pi domain codomain =
        Term.VPi
          ( Term.explicit "_",
            domain,
            {
              Term.env = [ { Term.operand_raw = codomain } ];
              Term.body = Term.Var 1;
            } )
      in
      let hole = Term.VFlex (hole, []) in
      Term.set_origin st 19;
      raises ~expected:"metavariable budget"
        ~matches:(function
          | Term.Resource_exhausted Term.Metas -> true | _ -> false)
        (fun () ->
          ignore (Unify.probe_equate st 2 (pi hole repeated) (pi set_value x)));
      equal_int ~expected:19 (Term.origin st);
      equal_int ~expected:0 (Term.depth st);
      equal_int ~expected:0 (Term.solved_count st);
      assert_eq ~expected:[] (Term.postponed st);
      assert_eq ~expected:false (Unify.convertible st 2 hole set_value);
      assert_eq ~expected:true (Unify.try_equate st 2 hole set_value));
  it "should ensure that pattern equations are solved by renaming" (fun () ->
      let st = Term.create () in
      let meta = Term.fresh_meta st in
      let x = variable 0 in
      (* ?m x =?= x → x gives ?m := λ x. x → x *)
      Unify.equate st 1
        (Term.VFlex (meta, [ Term.EApp { Term.operand_raw = x } ]))
        (eval st [ x ] (Term.Pi (Term.explicit "_", Term.Var 0, Term.Var 1)));
      require (Term.meta_solved st meta) "a pattern equation was not solved";
      require
        (Eval.quote st 0 (eval st [] (Term.Meta meta))
        = Term.Lam
            ( Term.explicit "x",
              Term.Pi (Term.explicit "_", Term.Var 0, Term.Var 1) ))
        "the wrong solution was recorded");
  it "should ensure that projections of a variable are pattern arguments"
    (fun () ->
      let projected field =
        Term.VRigid (0, [ Term.EProj (field, 100 + field) ])
      in
      (* ?m (fst p) (snd p) =?= snd p → fst p gives ?m := λ a b. b → a *)
      let st = Term.create () in
      let meta = Term.fresh_meta st in
      Unify.equate st 1
        (Term.VFlex
           ( meta,
             [
               Term.EApp { Term.operand_raw = projected 1 };
               Term.EApp { Term.operand_raw = projected 0 };
             ] ))
        (Term.VPi
           ( Term.explicit "_",
             projected 1,
             {
               Term.env = [ { Term.operand_raw = variable 0 } ];
               Term.body = Term.Proj (Term.Var 1, 0, 100);
             } ));
      require (Term.meta_solved st meta)
        "projections were not taken as arguments";
      require
        (Eval.quote st 0 (eval st [] (Term.Meta meta))
        = Term.Lam
            ( Term.explicit "x",
              Term.Lam
                ( Term.explicit "x",
                  Term.Pi (Term.explicit "_", Term.Var 0, Term.Var 2) ) ))
        "the wrong solution was recorded";
      (* A projection that is not an argument cannot be mentioned. *)
      let st = Term.create () in
      let meta = Term.fresh_meta st in
      Unify.equate st 1
        (Term.VFlex (meta, [ Term.EApp { Term.operand_raw = projected 0 } ]))
        (projected 1);
      require (not (Term.meta_solved st meta)) "an absent projection escaped";
      (* Nor can the variable itself: it is more than the projections given. *)
      let st = Term.create () in
      let meta = Term.fresh_meta st in
      Unify.equate st 1
        (Term.VFlex (meta, [ Term.EApp { Term.operand_raw = projected 0 } ]))
        (variable 0);
      require (not (Term.meta_solved st meta)) "the whole variable escaped";
      (* The same projection twice, or the variable beside its projection, is
     no pattern. *)
      let st = Term.create () in
      let meta = Term.fresh_meta st in
      Unify.equate st 1
        (Term.VFlex
           ( meta,
             [
               Term.EApp { Term.operand_raw = projected 0 };
               Term.EApp { Term.operand_raw = projected 0 };
             ] ))
        (projected 0);
      require
        (not (Term.meta_solved st meta))
        "a repeated projection was a pattern";
      let st = Term.create () in
      let meta = Term.fresh_meta st in
      Unify.equate st 1
        (Term.VFlex
           ( meta,
             [
               Term.EApp { Term.operand_raw = projected 0 };
               Term.EApp { Term.operand_raw = variable 0 };
             ] ))
        (projected 0);
      require
        (not (Term.meta_solved st meta))
        "a variable beside its projection was a pattern");
  it "should assemble an eta pair from matching postponed projections"
    (fun () ->
      let check ?(eta = true) ?(irrelevant = false) ?(frozen = false)
          ?(other = false) ?(guarded = false) ?(level = 3) ?(args = [ 0; 1 ])
          ?source ?(result = 1) ?(wrong_field = false) ?(reverse = false)
          expected =
        let st = Term.create ~max_steps:4096 () in
        let constructor, first, second = pair st ~irrelevant in
        let data = (Term.constructor_info st constructor).Term.datatype in
        (Term.datatype_info st data).Term.eta <- eta;
        let projection id =
          if id = first then Some (data, 0)
          else if id = second then Some (data, 1)
          else None
        in
        let meta = Term.fresh_meta st in
        if frozen then Term.freeze_meta st meta;
        let head = if other then Term.fresh_meta st else meta in
        let applied id args =
          List.rev_map
            (fun i -> Term.EApp { Term.operand_raw = variable i })
            args
          |> fun spine -> Term.VFlex (id, spine)
        in
        let left = applied meta [ 0; 1 ] in
        let observe level guarded left right =
          let left, right = if reverse then (right, left) else (left, right) in
          {
            Term.level;
            Term.left;
            Term.right;
            Term.origin = 0;
            Term.inversion = 0;
            Term.arguments = 0;
            Term.guarded;
          }
        in
        let x, y, solution =
          match source with
          | None ->
              ( variable 0,
                variable result,
                Term.VCon
                  ( constructor,
                    [
                      { Term.operand_raw = variable 1 };
                      { Term.operand_raw = variable 0 };
                    ] ) )
          | Some source ->
              ( Eval.apply_elim st (variable source) (Term.EProj (0, first)),
                Eval.apply_elim st (variable result) (Term.EProj (1, second)),
                variable source )
        in
        let one =
          observe 3 false (Eval.apply_elim st left (Term.EProj (0, first))) x
        in
        let two =
          observe level guarded y
            (Eval.apply_elim st (applied head args)
               (Term.EProj (1, if wrong_field then first else second)))
        in
        st.Term.postponed <- [ two; one ];
        assert_eq ~expected (Unify.try_stuck_family ~projection st);
        assert_eq ~expected (Term.meta_solved st meta);
        if expected then (
          assert_eq ~expected:None (Unify.retry st);
          assert_eq ~expected:true (Unify.convertible st 3 left solution));
        equal_int ~expected:0 (Term.depth st)
      in
      check true;
      check ~reverse:true true;
      check ~guarded:true ~reverse:true false;
      check ~source:1 true;
      check ~source:0 ~result:0 ~reverse:true true;
      check ~source:0 false;
      check ~source:2 ~result:2 false;
      check ~source:1 ~eta:false false;
      check ~source:1 ~irrelevant:true false;
      check ~source:1 ~wrong_field:true false;
      check ~source:1 ~guarded:true ~reverse:true false;
      check ~source:1 ~args:[ 1; 0 ] false;
      check ~other:true false;
      check ~args:[ 1; 0 ] false;
      check ~result:2 false;
      check ~level:4 false;
      check ~wrong_field:true false;
      check ~frozen:true false;
      check ~eta:false false;
      check ~irrelevant:true false);
  it "should reconstruct a wrapped eta pair from exactly its two fields"
    (fun () ->
      let check ?(eta = true) ?(irrelevant = false) ?(frozen = false)
          ?(other = 0) fields expected =
        let st = Term.create ~max_steps:4096 () in
        let constructor, first, second = pair st ~irrelevant in
        let data = (Term.constructor_info st constructor).Term.datatype in
        (Term.datatype_info st data).Term.eta <- eta;
        let _, wrap =
          record_fixture st ~name:"Wrapped" ~parameters:0 set
            (fun record ->
              Term.Pi (Term.explicit "x", Term.Def data, Term.Def record))
            [
              ( "unwrap",
                false,
                fun record ->
                  Term.Pi (Term.explicit "w", Term.Def record, Term.Def data) );
            ]
        in
        let projection id =
          if id = first then Some (data, 0)
          else if id = second then Some (data, 1)
          else None
        in
        let meta = Term.fresh_meta st in
        if frozen then Term.freeze_meta st meta;
        let argument field =
          let source, id = if field = 0 then (0, first) else (other, second) in
          Term.EApp
            {
              Term.operand_raw = Term.VRigid (source, [ Term.EProj (field, id) ]);
            }
        in
        let left = Term.VFlex (meta, List.rev_map argument fields) in
        let right = Term.VCon (wrap, [ { Term.operand_raw = variable 0 } ]) in
        (* Test the postponed equation before ordinary pruning can
           replace a mixed-source spine by a narrower metavariable. *)
        st.Term.postponed <-
          [
            {
              Term.level = 2;
              Term.left;
              Term.right;
              Term.origin = 0;
              Term.inversion = 0;
              Term.arguments = 0;
              Term.guarded = false;
            };
          ];
        assert_eq ~expected (Unify.try_stuck_family ~projection st);
        assert_eq ~expected (Term.meta_solved st meta);
        assert_eq ~expected:None (Unify.retry st);
        assert_eq ~expected (Unify.convertible st 2 left right);
        equal_int ~expected:0 (Term.depth st)
      in
      check [ 0; 1 ] true;
      check [ 1; 0 ] true;
      check [ 0 ] false;
      check [ 0; 0 ] false;
      check [ 1; 0; 1 ] false;
      check ~other:1 [ 0; 1 ] false;
      check ~eta:false [ 0; 1 ] false;
      check ~irrelevant:true [ 0; 1 ] false;
      check ~frozen:true [ 0; 1 ] false);
  it "should recover an eta pair inside a blocked projection" (fun () ->
      let check ?(swapped = false) ?(escape = false) ?(blocked = true)
          ?(other = false) ?(retained = false) expected =
        let st = Term.create ~max_steps:4096 () in
        if retained then st.Term.call_inference <- Term.Lossy;
        let constructor, first, second = pair st ~irrelevant:false in
        let data = (Term.constructor_info st constructor).Term.datatype in
        let projection id =
          if id = first then Some (data, 0)
          else if id = second then Some (data, 1)
          else None
        in
        let meta = Term.fresh_meta st in
        let field = Term.VRigid (0, [ Term.EProj (0, first) ]) in
        let fst =
          Term.EApp
            {
              Term.operand_raw =
                (if retained then
                   Term.VCall
                     ( first,
                       [ Term.EApp { Term.operand_raw = variable 0 } ],
                       field )
                 else field);
            }
        in
        let snd =
          Term.EApp
            {
              Term.operand_raw =
                Term.VRigid
                  ((if other then 1 else 0), [ Term.EProj (1, second) ]);
            }
        in
        let left =
          Term.VFlex (meta, if swapped then [ fst; snd ] else [ snd; fst ])
        in
        let source = variable (if escape then 2 else 0) in
        let right =
          if not blocked then source
          else
            let ty =
              Term.Pi (Term.explicit "p", Term.Def data, Term.Def data)
            in
            let f =
              Term.add_global st ~name:"observe" ~type_:ty
                ~type_value:(eval st [] ty)
                (Term.Function
                   {
                     Term.tree = None;
                     Term.constant = None;
                     Term.builtin = None;
                   })
            in
            (* A retained call mentions a discarded parameter. Its computed
               result must still fit the inverse. *)
            let argument =
              if retained then
                Term.VCall
                  (f, [ Term.EApp { Term.operand_raw = variable 1 } ], source)
              else source
            in
            Term.VBlocked
              ( f,
                [
                  Term.EProj (0, first);
                  Term.EApp { Term.operand_raw = argument };
                ],
                Term.undefined f )
        in
        st.Term.postponed <-
          [
            {
              Term.level = 3;
              Term.left;
              Term.right;
              Term.origin = 0;
              Term.inversion = 0;
              Term.arguments = 0;
              Term.guarded = false;
            };
          ];
        assert_eq ~expected (Unify.try_stuck_family ~projection st);
        assert_eq ~expected (Term.meta_solved st meta);
        if expected then (
          assert_eq ~expected:None (Unify.retry st);
          assert_eq ~expected:true (Unify.convertible st 3 left right));
        equal_int ~expected:0 (Term.depth st)
      in
      check true;
      check ~blocked:false true;
      check ~swapped:true true;
      check ~other:true false;
      check ~retained:true true;
      check ~retained:true ~swapped:true true;
      check ~retained:true ~other:true false;
      check ~retained:true ~escape:true false;
      check ~escape:true false)
