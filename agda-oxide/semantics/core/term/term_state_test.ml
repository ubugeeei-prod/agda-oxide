let require, equal_int = Test.(require, equal_int)
let equal_string, raises = Test.(equal_string, raises)
let assert_eq = Test.assert_eq
let invalid_argument = Test.invalid_argument

let register ~axiom it =
  it "should ensure that identifiers are dense and stable" (fun () ->
      let st = Term.create () in
      let reserved = Term.global_count st in
      equal_int ~expected:5 reserved;
      let first = axiom st "A" in
      let second = axiom st "B" in
      equal_int ~expected:reserved first;
      equal_int ~expected:(reserved + 1) second;
      for _ = 1 to 200 do
        ignore (axiom st "more")
      done;
      equal_string ~expected:"A" (Term.global st first).Term.name;
      equal_string ~expected:"B" (Term.global st second).Term.name;
      equal_int ~expected:(reserved + 202) (Term.global_count st);
      raises ~expected:"an unknown global"
        ~matches:(function Term.Internal _ -> true | _ -> false)
        (fun () -> ignore (Term.global st (Term.global_count st))));
  it "should lower the settled prefix before a meta below it changes" (fun () ->
      let st = Term.create () in
      let metas = List.init 6 (fun _ -> Term.fresh_meta st) in
      let settle () =
        st.scope.settled_metas <- 6;
        st.scope.settled_open <- [ 4; 2; 0 ]
      in
      let expect boundary opened =
        equal_int ~expected:boundary st.scope.settled_metas;
        assert_eq ~expected:opened st.scope.settled_open
      in
      equal_int ~expected:6 (List.length metas);
      settle ();
      Term.freeze_meta st 5;
      expect 5 [ 4; 2; 0 ];
      Term.unsettle_meta st 5;
      expect 5 [ 4; 2; 0 ];
      Term.freeze_meta st 2;
      expect 2 [ 0 ];
      settle ();
      Term.retract st [ (3, None) ] ~count:5;
      expect 3 [ 2; 0 ];
      settle ();
      Term.retract st [] ~count:1;
      expect 1 [ 0 ]);
  it "should charge a bounded attempt and restore the depth" (fun () ->
      let st = Term.create ~max_steps:100 () in
      let work steps () =
        Term.enter st;
        for _ = 1 to steps do
          Term.tick st
        done;
        Term.restore_depth st 0;
        steps
      in
      assert_eq ~expected:(Some 10) (Term.attempt st ~steps:20 (work 10));
      equal_int ~expected:90 st.fuel;
      assert_eq ~expected:None (Term.attempt st ~steps:20 (work 30));
      equal_int ~expected:70 st.fuel;
      equal_int ~expected:0 st.depth;
      (* Another exception passes, and its steps stay charged. *)
      (match
         Term.attempt st ~steps:20 (fun () ->
             ignore (work 5 ());
             raise_notrace Exit)
       with
      | _ -> Test.fail "expected the exception"
      | exception Exit -> equal_int ~expected:65 st.fuel);
      (* The whole budget is no limit of the attempt. *)
      raises ~expected:"an exhausted budget"
        ~matches:(function
          | Term.Resource_exhausted Term.Steps -> true | _ -> false)
        (fun () -> ignore (Term.attempt st ~steps:100 (work 66))));
  it "should reject unknown references and globals of the wrong kind" (fun () ->
      let st = Term.create () in
      let reject expected lookup =
        raises ~expected
          ~matches:(function
            | Term.Internal actual -> actual = expected | _ -> false)
          (fun () -> ignore (lookup ()))
      in
      reject "unknown global" (fun () -> Term.global st (-1));
      List.iter
        (fun number ->
          reject "unknown rewrite rule" (fun () -> Term.rewrite_rule st number))
        [ -1; 0 ];
      let id = axiom st "A" in
      reject "expected a constructor" (fun () -> Term.constructor_info st id);
      reject "expected a datatype" (fun () -> Term.datatype_info st id);
      let fields = [ Term.VLit (Term.Nat 3) ] in
      assert_eq ~expected:(Term.VLit (Term.Nat 3)) (Term.field_at fields 0);
      reject "missing constructor field" (fun () -> Term.field_at fields 1));
  it "should fork the completed prefix independently of later declarations"
    (fun () ->
      let st = Term.create () in
      ignore (axiom st "A");
      ignore (Term.fresh_meta st);
      st.scope.completed_globals <- Term.global_count st;
      st.scope.completed_metas <- Term.meta_count st;
      let prefix = (Term.global_count st, Term.meta_count st) in
      ignore (axiom st "B");
      ignore (Term.fresh_meta st);
      let child = Term.fork st ~fuel:100 in
      let completed st =
        (st.Term.scope.completed_globals, st.scope.completed_metas)
      in
      assert_eq ~expected:prefix (completed child);
      child.scope.completed_globals <- Term.global_count child;
      child.scope.completed_metas <- Term.meta_count child;
      assert_eq ~expected:prefix (completed st));
  it "should fork the settled prefix without sharing later changes" (fun () ->
      let st = Term.create () in
      let first = Term.fresh_meta st in
      ignore (Term.fresh_meta st);
      Term.freeze_meta st first;
      st.scope.settled_metas <- 1;
      st.scope.settled_open <- [ first ];
      let child = Term.fork st ~fuel:100 in
      let settled st = (st.Term.scope.settled_metas, st.scope.settled_open) in
      assert_eq ~expected:(1, [ first ]) (settled child);
      Term.unsettle_meta child first;
      assert_eq ~expected:(0, []) (settled child);
      assert_eq ~expected:(1, [ first ]) (settled st));
  it "should keep the evaluation mode but isolate a fork's family cache"
    (fun () ->
      let cache st =
        match st.Term.evaluation with
        | Term.Families cache -> cache
        | _ -> Test.fail "missing family cache"
      in
      List.iter
        (fun eval_mode ->
          let parent = Term.create ~eval_mode () in
          let original = cache parent in
          original.Term.hits <- 2;
          original.native_hits <- 1;
          let child = cache (Term.fork parent ~fuel:10) in
          assert_eq ~expected:eval_mode child.Term.mode;
          assert_eq ~expected:(0, 0) (child.hits, child.native_hits);
          assert_eq ~expected:(2, 1) (original.hits, original.native_hits);
          require (child.slots != original.slots) "fork shared its plan slots")
        [ Term.Cached; Term.Native ]);
  it "should ensure that the reserved globals are the level primitives"
    (fun () ->
      let st = Term.create () in
      equal_string ~expected:"Level" (Term.global st Term.level_type).Term.name;
      equal_string ~expected:"lzero" (Term.global st Term.level_zero).Term.name;
      equal_string ~expected:"lsuc" (Term.global st Term.level_suc).Term.name;
      equal_string ~expected:"_⊔_" (Term.global st Term.level_max).Term.name;
      require
        (match (Term.global st Term.level_max).Term.definition with
        | Term.Primitive Term.Level_max -> true
        | _ -> false)
        "the maximum is not a primitive";
      require
        (match (Term.global st Term.erased).Term.definition with
        | Term.Axiom -> true
        | _ -> false)
        "the erased stand-in is not opaque");
  it "should ensure that metavariables remember their origin" (fun () ->
      let st = Term.create () in
      Term.set_origin st 7;
      let first = Term.fresh_meta st in
      Term.set_origin st 9;
      let second = Term.fresh_meta st in
      equal_int ~expected:0 first;
      equal_int ~expected:1 second;
      equal_int ~expected:7 (Term.meta_origin st first);
      equal_int ~expected:9 (Term.meta_origin st second);
      equal_int ~expected:9 (Term.origin st);
      require (not (Term.meta_solved st first)) "a fresh metavariable is solved";
      for _ = 1 to 100 do
        ignore (Term.fresh_meta st)
      done;
      equal_int ~expected:102 (Term.meta_count st);
      equal_int ~expected:7 (Term.meta_origin st first));
  it "should give metavariables that stand in for another its birth" (fun () ->
      let st = Term.create () in
      let outer = Term.fresh_meta st in
      let inner = Term.fresh_meta st in
      equal_int ~expected:outer (Term.meta_birth st outer);
      equal_int ~expected:inner (Term.meta_birth st inner);
      let narrowed = Term.fresh_meta_born st (Term.meta_birth st outer) in
      equal_int ~expected:outer (Term.meta_birth st narrowed);
      let first = Term.meta_count st in
      let field = Term.fresh_meta st in
      let other = Term.fresh_meta st in
      Term.adopt_metas st ~first inner;
      equal_int ~expected:inner (Term.meta_birth st field);
      equal_int ~expected:inner (Term.meta_birth st other);
      (* An earlier birth is kept. *)
      Term.adopt_metas st ~first:narrowed inner;
      equal_int ~expected:outer (Term.meta_birth st narrowed));
  it "should retain a conservative stack bound across depth restoration"
    (fun () ->
      let st = Term.create ~max_depth:512 () in
      let bound expected = equal_int ~expected st.scope.depth_bound in
      bound 255;
      for _ = 1 to 255 do
        Term.enter st
      done;
      bound 255;
      Term.enter st;
      bound 511;
      for _ = 257 to 512 do
        Term.enter st
      done;
      bound 767;
      raises ~expected:"hard depth limit"
        ~matches:(function
          | Term.Resource_exhausted Term.Depth -> true | _ -> false)
        (fun () -> Term.enter st);
      Term.restore_depth st 0;
      bound 767;
      Term.enter st;
      equal_int ~expected:1 (Term.depth st));
  it "should forget the depth that a finished declaration reached" (fun () ->
      let st = Term.create ~max_depth:1024 () in
      let bound expected = equal_int ~expected st.scope.depth_bound in
      for _ = 1 to 256 do
        Term.enter st
      done;
      bound 511;
      (* The frames of an unfinished evaluation still count. *)
      Term.release_instances st;
      bound 511;
      Term.restore_depth st 0;
      Term.release_instances st;
      bound 255);
  it "should ensure that stores and work are bounded" (fun () ->
      let st =
        Term.create ~max_globals:6 ~max_metas:1 ~max_steps:2 ~max_depth:1 ()
      in
      ignore (axiom st "last");
      raises ~expected:"global limit"
        ~matches:(function
          | Term.Resource_exhausted Term.Globals -> true | _ -> false)
        (fun () -> ignore (axiom st "one too many"));
      ignore (Term.fresh_meta st);
      raises ~expected:"metavariable limit"
        ~matches:(function
          | Term.Resource_exhausted Term.Metas -> true | _ -> false)
        (fun () -> ignore (Term.fresh_meta st));
      Term.tick st;
      Term.tick st;
      equal_int ~expected:0 (Term.remaining_steps st);
      raises ~expected:"step limit"
        ~matches:(function
          | Term.Resource_exhausted Term.Steps -> true | _ -> false)
        (fun () -> Term.tick st);
      Term.enter st;
      raises ~expected:"depth limit"
        ~matches:(function
          | Term.Resource_exhausted Term.Depth -> true | _ -> false)
        (fun () -> Term.enter st);
      Term.restore_depth st 0;
      Term.enter st;
      equal_int ~expected:1 (Term.depth st);
      List.iter
        (fun create -> invalid_argument (fun () -> ignore (create ())))
        [
          (fun () -> Term.create ~max_steps:(-1) ());
          (fun () -> Term.create ~max_depth:(-1) ());
          (fun () -> Term.create ~max_globals:4 ());
          (fun () -> Term.create ~max_metas:(-1) ());
        ]);
  it "should distinguish a bound variable from the newer free variables"
    (fun () ->
      let binder = Term.explicit "x" in
      let term =
        Term.Pi (binder, Term.Var 2, Term.App (Term.Var 0, Term.Var 2))
      in
      assert (Term.free_in_prefix 0 term = false);
      assert (Term.free_in_prefix 1 term = false);
      assert (Term.free_in_prefix 2 term = true);
      assert (Term.free_in_range 2 1 term = true));
  it "should share small variables and build the rest" (fun () ->
      List.iter
        (fun index ->
          assert_eq ~expected:(Term.Var index) (Term.var index);
          if index >= 0 && index < 64 then
            require
              (Term.var index == Term.var index)
              "a small variable was not shared")
        [ -1; 0; 1; 63; 64; 65 ]);
  it "should find every environment slot and refuse the rest" (fun () ->
      for length = 0 to 13 do
        let env = List.init length (fun slot -> Term.VLit (Term.Nat slot)) in
        for index = -1 to length + 4 do
          match Term.lookup env index with
          | Term.VLit (Term.Nat slot) ->
              require (index >= 0 && index < length) "found a missing slot";
              equal_int ~expected:index slot
          | _ -> require false "found another value"
          | exception Term.Internal _ ->
              require (index < 0 || index >= length) "lost a bound slot"
        done
      done);
  it "should admit zero work and the last available step" (fun () ->
      let st =
        Term.create ~max_globals:5 ~max_metas:0 ~max_steps:0 ~max_depth:0 ()
      in
      equal_int ~expected:5 (Term.global_count st);
      equal_int ~expected:0 (Term.meta_count st);
      equal_int ~expected:0 (Term.depth st);
      Term.charge st 0;
      equal_int ~expected:0 (Term.remaining_steps st);
      raises ~expected:"metavariable limit"
        ~matches:(function
          | Term.Resource_exhausted Term.Metas -> true | _ -> false)
        (fun () -> ignore (Term.fresh_meta st));
      let st = Term.create ~max_steps:3 () in
      Term.charge st 3;
      equal_int ~expected:0 (Term.remaining_steps st));
  it "should exhaust the remaining fuel when a charge exceeds it" (fun () ->
      let st = Term.create ~max_steps:2 () in
      let exhausted f =
        raises ~expected:"step budget"
          ~matches:(function
            | Term.Resource_exhausted Term.Steps -> true | _ -> false)
          f
      in
      exhausted (fun () -> Term.charge st 3);
      equal_int ~expected:0 (Term.remaining_steps st);
      exhausted (fun () -> Term.tick st));
  it "should accept the largest representable natural and reject overflow"
    (fun () ->
      equal_int ~expected:max_int (Term.checked_add (max_int - 1) 1);
      equal_int ~expected:max_int (Term.checked_add 0 max_int);
      equal_int ~expected:max_int (Term.checked_mul 1 max_int);
      equal_int ~expected:(max_int - 1) (Term.checked_mul 2 (max_int / 2));
      let overflow f =
        raises ~expected:"literal overflow"
          ~matches:(function
            | Term.Resource_exhausted Term.Literal -> true | _ -> false)
          (fun () -> ignore (f ()))
      in
      overflow (fun () -> Term.checked_add max_int 1);
      overflow (fun () -> Term.checked_mul 2 ((max_int / 2) + 1)))
