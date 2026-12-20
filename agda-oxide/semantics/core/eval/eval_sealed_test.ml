let require, equal_int, raises, fail, assert_eq =
  Test.(require, equal_int, raises, fail, assert_eq)

let set, add, datatype, complete, install =
  Eval_fixture_test.(set, add, datatype, complete, install)

let function_ = Eval_fixture_test.function_

module Calls = Eval.Sealed.Calls

let register it =
  it "should retain a resumed call with its original argument cells" (fun () ->
      let check eval_mode =
        let st = Term.create ~eval_mode () in
        st.call_inference <- Term.Lossy;
        let id = add st "first" set (function_ ()) in
        let rec bind n leaf =
          if n = 0 then leaf else Term.Bind (bind (n - 1) leaf)
        in
        let run arity =
          install st id (bind arity (Term.Body (Term.Var (arity - 1))));
          let first = Term.VRigid (0, []) in
          let prefix =
            Term.spine_of
              (first :: List.init (arity - 2) (fun i -> Term.VRigid (i + 1, [])))
          in
          let last = Term.VRigid (arity - 1, []) in
          let apply st = Eval.apply st (Term.VDef (id, prefix)) last in
          let before = Term.remaining_steps st in
          (match apply st with
          | Term.VCall (head, Term.EApp arg :: rest, result) ->
              equal_int ~expected:id head;
              require (result == first) "lost the first argument";
              require
                (Eval.force_operand st arg == last)
                "lost the last argument";
              assert_eq ~expected:prefix rest;
              assert_eq ~expected:(arity <= 32) (prefix == rest)
          | _ -> fail "missing resumed call");
          let cost = before - Term.remaining_steps st in
          let limited = Term.fork st ~fuel:(cost - 1) in
          Eval_fixture_test.exhausts_steps (fun () -> ignore (apply limited))
        in
        List.iter run [ 2; 32; 33 ]
      in
      List.iter check
        [ Term.Reference; Term.Cached; Term.Projection; Term.Native ]);
  it "should retain the caller's spine when an equal application is cached"
    (fun () ->
      let st = Term.create () in
      st.call_inference <- Term.Lossy;
      let id = add st "first" set (function_ ()) in
      install st id (Term.Bind (Term.Bind (Term.Body (Term.Var 1))));
      let variable n = Term.VRigid (Sys.opaque_identity n, []) in
      let saved = variable 0 and first = variable 0 and last = variable 1 in
      let prefix = Term.spine_of [ first ] in
      require (first != saved) "expected separately allocated arguments";
      Calls.within st (fun () ->
          Calls.save st id [ saved; variable 1 ] saved;
          match Eval.apply st (Term.VDef (id, prefix)) last with
          | Term.VCall (_, Term.EApp arg :: tail, image) ->
              require (tail == prefix) "retained the cached input";
              require
                (Eval.force_operand st arg == last)
                "lost the new argument";
              require (image == saved) "expected to reuse the completed call"
          | _ -> fail "missing retained call"));
  it "should reuse exactly the original application spine of a stuck call"
    (fun () ->
      let check eval_mode =
        let st = Term.create ~eval_mode () in
        st.call_inference <- Term.Lossy;
        let id = add st "stuck" set (function_ ()) in
        let rec bind = function
          | 0 -> Term.Unreachable
          | n -> Term.Bind (bind (n - 1))
        in
        install st id (bind 16);
        let run size =
          let args = List.init size (fun i -> Term.VRigid (i, [])) in
          let start = Term.remaining_steps st in
          let result = Eval.apply_global st id args in
          let cost = start - Term.remaining_steps st in
          (match result with
          | Term.VCall (head, spine, value) ->
              equal_int ~expected:id head;
              assert_eq ~expected:(Term.spine_of args) spine;
              let existing =
                match value with
                | Term.VDef (_, old) when size < 16 -> old
                | Term.VBlocked (_, old, _) when size >= 16 -> old
                | _ -> fail "expected a partial or blocked call"
              in
              assert_eq ~expected:(size <= 16) (spine == existing)
          | _ -> fail "missing retained call");
          let limited = Term.fork st ~fuel:(cost - 1) in
          Eval_fixture_test.exhausts_steps (fun () ->
              ignore (Eval.apply_global limited id args))
        in
        List.iter run [ 1; 2; 15; 16; 17 ];
        let x = Term.VRigid (0, []) and y = Term.VRigid (1, []) in
        let inputs = [ x; y ] in
        let different prior =
          Calls.within st (fun () ->
              let value = Term.VBlocked (id, prior, Term.rigid) in
              Calls.save st id inputs value;
              match Eval.apply_global st id inputs with
              | Term.VCall (_, spine, returned) ->
                  assert_eq ~expected:(Term.spine_of inputs) spine;
                  require (spine != prior) "shared a different spine";
                  require (returned == value) "lost the cached result"
              | _ -> fail "missing retained call")
        in
        different (Term.spine_of [ y; x ]);
        different (Term.spine_of [ x ]);
        different (Term.spine_of [ x; y; x ]);
        different (Term.EProj (0, id) :: Term.spine_of [ x ])
      in
      List.iter check
        [ Term.Reference; Term.Cached; Term.Projection; Term.Native ]);

  it "should share a costly application only inside the surrounding call"
    (fun () ->
      let check eval_mode =
        let st = Term.create ~eval_mode () in
        st.call_inference <- Term.Lossy;
        let pi body = Term.Pi (Term.explicit "x", set, body) in
        let fn name body =
          let id = add st name (pi set) (function_ ()) in
          install st id (Term.Bind (Term.Body body));
          id
        in
        let identity = fn "identity" (Term.Var 0) in
        let rec nest n body =
          if n = 0 then body
          else nest (n - 1) (Term.App (Term.Def identity, body))
        in
        let costly = fn "costly" (nest 200 (Term.Var 0)) in
        let call i = Term.App (Term.Def costly, Term.Var i) in
        let pair = add st "pair" (pi (pi set)) Term.Axiom in
        let body = Term.App (Term.App (Term.Def pair, call 1), call 0) in
        let outer = add st "outer" (pi (pi set)) (function_ ()) in
        install st outer (Term.Bind (Term.Bind (Term.Body body)));
        let run ~direct st last =
          let variable i = Term.VRigid (i, []) in
          let start = Term.remaining_steps st in
          let result =
            if direct then
              let cell i = { Term.operand_raw = variable i } in
              Eval.eval st [ cell last; cell 0 ] body
            else Eval.apply_global st outer [ variable 0; variable last ]
          in
          let spent = start - Term.remaining_steps st in
          assert_eq ~expected:false st.scope.reducing;
          equal_int ~expected:0 (Array.length st.scope.call_reads);
          (match Eval.force st result with
          | Term.VDef (id, [ Term.EApp y; Term.EApp x ]) ->
              equal_int ~expected:pair id;
              let read cell = Eval.force st (Eval.force_operand st cell) in
              assert_eq ~expected:(variable 0) (read x);
              assert_eq ~expected:(variable last) (read y)
          | _ -> fail "expected the two applications");
          spent
        in
        let check_scope direct =
          let run = run ~direct in
          let shared = run st 0 in
          equal_int ~expected:shared (run st 0);
          require
            (run st 1 > shared + 500)
            "unexpected sharing across arguments";
          let limited = Term.fork st ~fuel:(shared - 1) in
          Eval_fixture_test.exhausts_steps (fun () -> ignore (run limited 0));
          assert_eq ~expected:false limited.scope.reducing;
          equal_int ~expected:0 (Array.length limited.scope.call_reads)
        in
        check_scope false;
        check_scope true
      in
      List.iter check
        [ Term.Reference; Term.Cached; Term.Projection; Term.Native ]);

  it "should evict colliding calls and reject incomplete argument matches"
    (fun () ->
      let st = Term.create () in
      let arg i = Term.VRigid (i, []) in
      let call i = Term.VCall (0, [ Term.EProj (0, 0) ], arg i) in
      let args i = [ call i ] in
      Calls.within st (fun () ->
          for i = 0 to Calls.ways do
            Calls.save st (i * (Calls.buckets + 1)) (args i) (arg i)
          done;
          let hit id xs =
            match Calls.find st id xs with
            | This value -> Some value
            | Null -> None
          in
          let id = Calls.buckets + 1 in
          assert_eq ~expected:None (hit 0 (args 0));
          assert_eq ~expected:(Some (arg 1)) (hit id (args 1));
          assert_eq ~expected:None (hit id (args 2));
          assert_eq ~expected:None (hit id [ call 1; arg 0 ]);
          let repeated () = List.init 128 arg in
          Calls.save st id (repeated ()) (arg 1);
          assert_eq ~expected:None (hit id (repeated ()))));

  it "should distribute global calls across distant declaration blocks"
    (fun () ->
      let st = Term.create () in
      let args = [ Term.VRigid (0, []) ] in
      let check stride =
        Calls.within st (fun () ->
            for i = 0 to Calls.buckets - 1 do
              Calls.save st (i * stride) args (Term.VRigid (i, []))
            done;
            for i = 0 to Calls.buckets - 1 do
              match Calls.find st (i * stride) args with
              | This (Term.VRigid (index, [])) -> equal_int ~expected:i index
              | _ -> fail "distant calls evicted each other"
            done)
      in
      check 4096;
      check 262144);

  it "should bound both call tables and evict each kind independently"
    (fun () ->
      let st = Term.create () in
      let value = Term.VRigid (0, []) in
      let args = [ value ] in
      let save id = Calls.save st id args value in
      let present id =
        match Calls.find st id args with This _ -> true | Null -> false
      in
      let solution i = Calls.solution_key (i * Calls.solution_buckets) in
      let global i = (Calls.buckets - 1) * (i + 1) in
      Calls.within st (fun () ->
          save (solution 0);
          equal_int ~expected:256 (Array.length st.scope.call_reads);
          for i = 0 to Calls.ways do
            save (global i)
          done;
          assert_eq ~expected:false (present (global 0));
          assert_eq ~expected:true (present (solution 0));
          save (solution 1);
          save (solution 2);
          assert_eq ~expected:false (present (solution 0));
          assert_eq ~expected:true (present (solution 1));
          assert_eq ~expected:true (present (solution 2));
          assert_eq ~expected:true (present (global 1))));

  it "should propagate a deeper call bound and decline an unsafe replay"
    (fun () ->
      let st = Term.create ~max_depth:1024 () in
      let value = Term.VRigid (0, []) in
      Calls.within st (fun () ->
          let present () =
            match Calls.find st 1 [ value ] with
            | This _ -> true
            | Null -> false
          in
          st.scope.depth_bound <- 511;
          Calls.save st 1 [ value ] value;
          st.depth <- 257;
          assert_eq ~expected:true (present ());
          equal_int ~expected:768 st.scope.depth_bound;
          st.depth <- 258;
          assert_eq ~expected:false (present ());
          st.depth <- 0));

  it "should retain a costly lossy call until a retraction or release"
    (fun () ->
      let module Retained = Eval.Limits.Retained in
      let check eval_mode =
        let st = Term.create ~eval_mode () in
        st.call_inference <- Term.Lossy;
        let pi body = Term.Pi (Term.explicit "x", set, body) in
        let fn name body =
          let id = add st name (pi set) (function_ ()) in
          install st id (Term.Bind (Term.Body body));
          id
        in
        let identity = fn "identity" (Term.Var 0) in
        let rec nest n body =
          if n = 0 then body
          else nest (n - 1) (Term.App (Term.Def identity, body))
        in
        (* Distinct callees, so no reduction can share them itself. *)
        let pair = add st "pair" (pi (pi set)) Term.Axiom in
        let body =
          List.fold_left
            (fun rest i ->
              let costly =
                fn (Printf.sprintf "costly%d" i) (nest 200 (Term.Var 0))
              in
              Term.App
                ( Term.App
                    (Term.Def pair, Term.App (Term.Def costly, Term.Var 0)),
                  rest ))
            (Term.Var 0) (List.init 48 Fun.id)
        in
        let big = fn "big" body in
        let x = Term.VRigid (0, []) in
        let run () =
          let start = Term.remaining_steps st in
          let result = Eval.force st (Eval.apply_global st big [ x ]) in
          (start - Term.remaining_steps st, result)
        in
        let full, expected = run () in
        require (full >= Retained.minimum_cost) "the call is not costly";
        let reused () =
          let spent, result = run () in
          assert_eq ~expected result;
          spent < 16
        in
        assert_eq ~expected:true (reused ());
        (* A rollback that discards a metavariable makes the entry stale. *)
        let count = Term.meta_count st in
        ignore (Term.fresh_meta st);
        Term.retract st [] ~count;
        assert_eq ~expected:false (reused ());
        assert_eq ~expected:true (reused ());
        Term.withhold_definitions st;
        assert_eq ~expected:false (reused ());
        Term.release_instances st;
        equal_int ~expected:0 (Array.length st.scope.retained);
        assert_eq ~expected:false (reused ());
        (* An evaluation that saw a retraction saves nothing. *)
        Term.release_instances st;
        Retained.save st ~epoch:(st.retractions - 1) big [ x ] expected;
        assert_eq ~expected:false (reused ());
        (* A regular unique evaluation has no call retention. *)
        st.call_inference <- Term.Unique;
        Term.release_instances st;
        ignore (run ());
        equal_int ~expected:0 (Array.length st.scope.retained);
        st.retain_calls <- true;
        st.faces <- { st.faces with path = pair };
        let unique () = Eval.apply_global st big [ x ] in
        let saved = unique () in
        (match saved with
        | Term.VCall (id, [ Term.EApp arg ], _) ->
            equal_int ~expected:big id;
            require (arg.operand_raw == x) "lost the supplied argument"
        | _ -> fail "lost the expensive call");
        require (unique () == saved) "recomputed a shared application";
        let y = Term.VRigid (1, []) in
        require (Eval.apply_global st big [ y ] != saved) "ignored the input";
        st.scope.reading_line <- true;
        require (unique () != saved) "retained a call while reading a line";
        st.scope.reading_line <- false;
        st.call_inference <- Term.Lossy;
        require (unique () != saved) "aliased two inference modes";
        st.call_inference <- Term.Unique;
        Term.withhold_definitions st;
        require (unique () != saved) "reused a call after withholding";
        (* A computed transport must remain visible to the reader of
           the next line, even when the call itself is shared. *)
        Term.release_instances st;
        st.faces <- { st.faces with transport = pair };
        let transport = unique () in
        (match transport with
        | Term.VDef (head, _ :: _) -> equal_int ~expected:pair head
        | _ -> fail "hid a transport behind its defining call");
        require (unique () == transport) "recomputed a shared transport";
        Term.release_instances st;
        let constant =
          fn "constant" (Term.Lam (Term.explicit "y", Term.Var 1))
        in
        let make = fn "make" (Term.App (Term.Def constant, body)) in
        let numeral = Term.VLit (Term.Nat 4) in
        let closure = Eval.apply_global st make [ numeral ] in
        (match closure with
        | Term.VLam _ -> ()
        | _ -> fail "wrapped an already computed lambda");
        require
          (Eval.apply_global st make [ numeral ] == closure)
          "recomputed a shared lambda";
        let check_open arg =
          match Eval.apply_global st make [ arg ] with
          | Term.VCall (id, [ Term.EApp cell ], Term.VLam _) ->
              equal_int ~expected:make id;
              require (cell.operand_raw == arg) "changed the family input"
          | _ -> fail "lost the open family application"
        in
        check_open x;
        Term.release_instances st;
        Eval.with_record_lines st (fun () -> check_open numeral)
      in
      List.iter check
        [ Term.Reference; Term.Cached; Term.Projection; Term.Native ]);

  it
    "should follow visible eta helpers through both projections of a field call"
    (fun () ->
      let run eval_mode =
        let st = Term.create ~eval_mode () in
        let record = add st "Pair" set (datatype ~record:true ~eta:true ()) in
        let ctor =
          add st "pair" set
            (Term.Constructor
               {
                 Term.datatype = record;
                 Term.ordinal = 0;
                 Term.parameters = 0;
                 Term.fields = 2;
                 Term.index_fields = None;
               })
        in
        let fst = add st "fst" set Term.Axiom
        and snd = add st "snd" set Term.Axiom in
        complete st record [| ctor |] [| fst; snd |];
        let helper name body =
          let id = add st name set (function_ ()) in
          let tree = Term.Bind (Term.Bind (Term.Body body)) in
          install st id tree;
          (id, tree)
        in
        let pair name first second =
          let call id =
            Term.App (Term.App (Term.Def id, Term.Var 1), Term.Var 0)
          in
          let id, source =
            helper name
              (Term.App (Term.App (Term.Con ctor, call first), call second))
          in
          (Term.global st id).Term.call_plan <-
            Term.Pair_call { source; arity = 2; record; first; second };
          id
        in
        let a, _ = helper "a" (Term.Var 1) and b, _ = helper "b" (Term.Var 0) in
        let inner = pair "inner" a b in
        let outer = pair "outer" inner b in
        let x = Term.VLit (Term.Nat 3) and y = Term.VLit (Term.Nat 7) in
        let spine = [ Term.EApp { Term.operand_raw = x } ] in
        let env =
          [
            {
              Term.operand_raw =
                Term.VCon
                  ( ctor,
                    [
                      { Term.operand_raw = y };
                      { Term.operand_raw = Term.VDef (outer, spine) };
                    ] );
            };
            { Term.operand_raw = y };
          ]
        in
        let result = Term.App (Term.Proj (Term.Var 0, 0, fst), Term.Var 1) in
        let left = Term.Proj (result, 0, fst) in
        let observe st i p = Eval.eval st env (Term.Proj (left, i, p)) in
        let before = Term.remaining_steps st in
        assert_eq ~expected:x (observe st 0 fst);
        let spent = before - Term.remaining_steps st in
        assert_eq ~expected:y (observe st 1 snd);
        assert_eq ~expected:y (Eval.eval st env (Term.Proj (result, 1, snd)));
        assert_eq
          ~expected:
            (Term.VCon
               (ctor, [ { Term.operand_raw = y }; { Term.operand_raw = x } ]))
          (Eval.eval st env left);
        equal_int ~expected:0 (Term.depth st);
        let forward head x y =
          Term.App (Term.App (Term.Def head, Term.Var x), Term.Var y)
        in
        let wrapper, source = helper "wrapper" (forward outer 1 0) in
        let retained state =
          state.Term.call_inference <- Term.Lossy;
          let call = Term.VCall (wrapper, spine, Term.VDef (outer, spine)) in
          let env =
            [
              {
                Term.operand_raw =
                  Term.VCon
                    ( ctor,
                      [ { Term.operand_raw = y }; { Term.operand_raw = call } ]
                    );
              };
              { Term.operand_raw = y };
            ]
          in
          Eval.eval state env (Term.Proj (left, 0, fst))
        in
        let selected = Term.fork st ~fuel:100 in
        let expected =
          Term.VCall
            ( a,
              [
                Term.EApp { Term.operand_raw = y };
                Term.EApp { Term.operand_raw = x };
              ],
              x )
        in
        assert_eq ~expected (retained selected);
        equal_int ~expected:0 (Term.depth selected);
        let selected_steps = 100 - Term.remaining_steps selected in
        (Term.global st b).Term.sealed <- true;
        let ordinary = Term.fork st ~fuel:100 in
        assert_eq ~expected (retained ordinary);
        require
          (selected_steps < 100 - Term.remaining_steps ordinary)
          "evaluated the hidden sibling";
        (Term.global st b).Term.sealed <- false;
        let limited = Term.fork st ~fuel:(selected_steps - 1) in
        raises ~expected:"retained helper step budget"
          ~matches:(function
            | Term.Resource_exhausted Term.Steps -> true | _ -> false)
          (fun () -> ignore (retained limited));
        let wrapped st =
          let env =
            [
              {
                Term.operand_raw =
                  Term.VCon
                    ( ctor,
                      [
                        { Term.operand_raw = y };
                        { Term.operand_raw = Term.VDef (wrapper, spine) };
                      ] );
              };
              { Term.operand_raw = y };
            ]
          in
          Eval.eval st env (Term.Proj (left, 0, fst))
        in
        let before = Term.remaining_steps st in
        assert_eq ~expected:x (wrapped st);
        equal_int ~expected:(spent + 1) (before - Term.remaining_steps st);
        equal_int ~expected:0 (Term.depth st);
        let limited = Term.fork st ~fuel:spent in
        raises ~expected:"wrapper step budget"
          ~matches:(function
            | Term.Resource_exhausted Term.Steps -> true | _ -> false)
          (fun () -> ignore (wrapped limited));
        let captured = Term.remaining_steps st in
        assert_eq ~expected:x
          (Eval.with_operand_capture st ~quotation:Term.erased ~return:None
             (fun () -> wrapped st));
        equal_int ~expected:6 (captured - Term.remaining_steps st);
        (Term.global st wrapper).Term.sealed <- true;
        equal_int ~expected:(-1) (Eval.forwarded_pair st wrapper spine);
        (Term.global st wrapper).Term.sealed <- false;
        equal_int ~expected:(-1) (Eval.forwarded_pair st wrapper []);
        equal_int ~expected:(-1)
          (Eval.forwarded_pair st wrapper [ Term.EProj (0, fst) ]);
        install st wrapper
          (Term.Bind (Term.Bind (Term.Body (forward outer 0 1))));
        assert_eq ~expected:y (wrapped st);
        install st wrapper source;
        let select = Eval.pair_field st outer in
        equal_int ~expected:(-1) (select [] 0 fst);
        equal_int ~expected:(-1) (select [ Term.EProj (0, fst) ] 0 fst);
        equal_int ~expected:(-1) (select spine 0 snd);
        (Term.global st b).Term.sealed <- true;
        equal_int ~expected:(-1) (select spine 0 fst);
        (Term.global st b).Term.sealed <- false;
        equal_int ~expected:inner (select spine 0 fst);
        let limited = Term.fork st ~fuel:(spent - 1) in
        raises ~expected:"step budget"
          ~matches:(function
            | Term.Resource_exhausted Term.Steps -> true | _ -> false)
          (fun () -> ignore (observe limited 0 fst));
        install st inner
          (Term.Bind
             (Term.Bind
                (Term.Body
                   (Term.App (Term.App (Term.Con ctor, Term.Var 0), Term.Var 1)))));
        assert_eq ~expected:y (observe st 0 fst);
        install st outer
          (Term.Bind
             (Term.Bind
                (Term.Body
                   (Term.App (Term.App (Term.Con ctor, Term.Var 0), Term.Var 1)))));
        equal_int ~expected:(-1) (select spine 0 fst);
        assert_eq ~expected:y (Eval.eval st env left);
        spent
      in
      List.iter
        (fun mode -> equal_int ~expected:3 (run mode))
        [ Term.Reference; Term.Projection; Term.Cached; Term.Native ]);
  it "should compile only bounded projections of the last parameter" (fun () ->
      let rec bind n body =
        if n = 0 then body else bind (n - 1) (Term.Bind body)
      in
      let body = Term.Body (Term.Proj (Term.Var 0, 1, 7)) in
      List.iter
        (fun arity ->
          let tree = bind arity body in
          match (tree, Term.compile_call tree) with
          | Term.Bind next, Term.Field_call plan ->
              require (plan.after_first == next) "lost the installed tree";
              assert_eq
                ~expected:(arity - 1, 1, 7)
                (plan.remaining_binders, plan.field, plan.projection)
          | _ -> fail "missing field call")
        [ 1; 2; 32 ];
      List.iter
        (fun tree ->
          match Term.compile_call tree with
          | Term.Field_call _ -> fail "compiled an unsupported field call"
          | _ -> ())
        [
          body;
          bind 33 body;
          bind 2 (Term.Body (Term.Proj (Term.Var 1, 0, 7)));
          bind 2 (Term.Bound (Term.Var 0, body));
        ])
