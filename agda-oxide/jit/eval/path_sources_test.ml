let describe, assert_eq, fail = Test.(describe, assert_eq, fail)

module Sources = Eval_jit.Path_sources

let rigid n = Term.VRigid (n, [])
let cell operand_raw = { Term.operand_raw }
let inputs ns = List.map (fun n -> cell (rigid n)) ns
let app = Term.App (Term.Var 0, Term.Var 1)

let projection ?(field = 1) ?(second = 0) ?(p = 7) ?(q = 8) i =
  let receiver = Term.Proj (Term.Var i, field, p) in
  let pair =
    Term.App (Term.App (receiver, Term.Var (i + 1)), Term.Var (i + 2))
  in
  Term.App (Term.Proj (pair, second, q), Term.Var (i + 3))

let inspect ?(mode = Term.Native) check =
  let st = Term.create ~eval_mode:mode ~max_depth:512 () in
  Eval.with_record_lines st (fun () -> check st (Sources.create st))

(* Keep the cost and peak witnesses independent of the small test terms. *)
let read ?(price = Sources.minimum_ticks) ?(rise = 1) ?(safe = true) t st site
    env =
  let observe () =
    Term.charge st price;
    #(Eval.eval st env site, if safe then st.depth + rise else -1)
  in
  let #(_, peak) = Sources.fetch t st site env observe in
  peak

let rec repeat n f x = if n = 0 then x else repeat (n - 1) f (f x)

let define st name width body =
  let tree = repeat width (fun child -> Term.Bind child) (Term.Body body) in
  Term.add_global st ~name ~type_:(Term.Def Term.level_type)
    ~type_value:Term.set_zero
    (Term.Function { tree = Some tree; builtin = None; constant = None })

let rec variables low i fn =
  if i < low then fn else variables low (i - 1) (Term.App (fn, Term.Var i))

let select ?(extra = 0) st width i =
  let id = Term.fresh_meta st in
  let code =
    repeat (width + extra)
      (fun x -> Term.Lam (Term.explicit "x", x))
      (Term.Var i)
  in
  st.metas.(id).solution <- Some (Eval.eval st [] code);
  variables 0 (width - 1) (Term.Meta id)

let forwarding ?(width = 7) ?(last = 3) id left right =
  let prefix = variables 1 (width - 1) (Term.Def id) in
  Term.App (Term.App (Term.App (prefix, left), right), Term.Var last)

let forwarder st =
  let sink = define st "sink" 2 (Term.App (Term.Var 1, Term.Var 0)) in
  let first = select st 6 0 in
  define st "forward" 6 (Term.App (Term.App (Term.Def sink, first), Term.Var 5))

let check_source st check =
  Eval.with_record_lines st (fun () -> check (Sources.create st))

let () =
  describe "EvalJIT path sources" @@ fun it ->
  it "should share a completed path and still apply each current point"
    (fun () ->
      let st = Term.create ~eval_mode:Term.Native ~max_depth:512 () in
      let id =
        Term.add_global st ~name:"id" ~type_:(Term.Def Term.level_type)
          ~type_value:Term.set_zero
          (Term.Function
             {
               tree = Some (Term.Bind (Term.Body (Term.Var 0)));
               builtin = None;
               constant = None;
             })
      in
      let rec nest n x =
        if n = 0 then x else nest (n - 1) (Term.App (Term.Def id, x))
      in
      let path = nest Sources.minimum_ticks (Term.Var 0) in
      let calls = ref 0 in
      Eval.with_record_lines st (fun () ->
          let t = Sources.create st in
          let use level =
            let env = inputs [ 4 ] in
            let before = st.fuel in
            let #(value, peak) =
              Sources.fetch t st path env (fun () ->
                  incr calls;
                  #(Eval.eval st env path, st.max_depth))
            in
            let result = Eval.apply st value (rigid level) in
            assert_eq
              ~expected:(Term.VRigid (4, [ Term.EApp (cell (rigid level)) ]))
              result;
            (peak, before - st.fuel)
          in
          assert_eq ~expected:(-1, Sources.minimum_ticks) (use 5);
          assert_eq ~expected:(st.max_depth, 1) (use 9);
          assert_eq ~expected:1 !calls));
  it "should follow all four live inputs through a changed environment layout"
    (fun () ->
      inspect (fun st t ->
          let site = projection 0 and shifted = projection 1 in
          let xs = inputs [ 1; 2; 3; 4; 5 ] and ys = inputs [ 9; 1; 2; 3; 4 ] in
          assert_eq ~expected:(Eval.eval st xs site) (Eval.eval st ys shifted);
          assert_eq ~expected:(-1) (read t st site xs);
          assert_eq ~expected:(st.depth + 1) (read t st shifted ys);
          List.iter
            (fun ns -> assert_eq ~expected:(-1) (read t st site (inputs ns)))
            [ [ 6; 2; 3; 4 ]; [ 1; 6; 3; 4 ]; [ 1; 2; 6; 4 ]; [ 1; 2; 3; 6 ] ]));
  it "should guard both field numbers and both projection identifiers"
    (fun () ->
      inspect (fun st t ->
          let env = inputs [ 1; 2; 3; 4 ] in
          List.iter
            (fun site -> assert_eq ~expected:(-1) (read t st site env))
            [
              projection 0;
              projection ~field:2 0;
              projection ~second:2 0;
              projection ~p:9 0;
              projection ~q:9 0;
            ]));
  it
    "should require exact syntax and a complete ready environment for other \
     applications" (fun () ->
      inspect (fun st t ->
          let actual = inputs [ 1; 2; 3 ] in
          assert_eq ~expected:(-1) (read t st app actual);
          assert_eq ~expected:(-1) (read t st app (inputs [ 1; 2; 4 ]));
          assert_eq ~expected:(-1) (read t st app (inputs [ 1; 2 ]));
          let changed = Term.App (Term.Var 1, Term.Var 0) in
          assert_eq ~expected:(-1) (read t st changed actual);
          let spine = Term.EProj (0, 1) in
          let other () =
            cell (Term.VRigid (Sys.opaque_identity 1, [ spine ]))
            :: inputs [ 2; 3 ]
          in
          assert_eq ~expected:(-1) (read t st app (other ()));
          assert_eq ~expected:(-1) (read t st app (other ()))));
  it
    "should drop the fresh variable and an unused binder across different \
     solved spines" (fun () ->
      let st = Term.create ~eval_mode:Term.Native () in
      let id = forwarder st in
      let site () = forwarding id (select st 7 2) (select st 7 4) in
      let original = site () and other = site () in
      let xs = inputs [ 0; 1; 2; 3; 4; 5; 6 ]
      and ys = inputs [ 9; 1; 2; 3; 4; 8; 6 ] in
      check_source st (fun t ->
          let calls = ref 0 in
          let use term env =
            Sources.fetch t st term env (fun () ->
                incr calls;
                Term.charge st Sources.minimum_ticks;
                #(Eval.eval st env term, st.depth + 10))
          in
          let #(before, p) = use original xs in
          let #(after, q) = use other ys in
          assert_eq ~expected:(-1) p;
          assert_eq ~expected:(st.depth + 10) q;
          assert_eq ~expected:1 !calls;
          assert_eq ~expected:before after;
          assert_eq ~expected:(Eval.eval st ys other) after));
  it
    "should retain direct and solved body reads and all three surplus arguments"
    (fun () ->
      let st = Term.create ~eval_mode:Term.Native () in
      let id = forwarder st in
      let site = forwarding id (select st 7 2) (select st 7 4) in
      List.iter
        (fun changed ->
          check_source st (fun t ->
              let env = List.init 7 Fun.id in
              let other =
                List.map (fun x -> if x = changed then 9 else x) env
              in
              assert_eq ~expected:(-1) (read t st site (inputs env));
              assert_eq ~expected:(-1) (read t st site (inputs other))))
        [ 1; 2; 3; 4; 6 ]);
  it "should distinguish the callee, selector order and final index" (fun () ->
      let st = Term.create ~eval_mode:Term.Native () in
      let a = forwarder st and b = forwarder st in
      let x = select st 7 2 and y = select st 7 4 in
      let env = inputs [ 0; 1; 2; 3; 4; 5; 6 ] in
      check_source st (fun t ->
          List.iter
            (fun site -> assert_eq ~expected:(-1) (read t st site env))
            [
              forwarding a x y;
              forwarding b x y;
              forwarding a y x;
              forwarding ~last:1 a x y;
            ]));
  it
    "should decline an unsolved, partial, reordered or point-dependent argument"
    (fun () ->
      let st = Term.create ~eval_mode:Term.Native () in
      let id = forwarder st in
      let x = select st 7 2 and y = select st 7 4 in
      let unresolved = variables 0 6 (Term.Meta (Term.fresh_meta st)) in
      let reordered =
        match x with
        | Term.App (fn, _) -> Term.App (fn, Term.Var 1)
        | _ -> fail "expected an application"
      in
      let partial = select ~extra:1 st 7 2 in
      let sites =
        [
          forwarding id unresolved y;
          forwarding id partial y;
          forwarding id reordered y;
          forwarding id x (select st 7 0);
          forwarding ~last:0 id x y;
        ]
      in
      List.iter
        (fun site ->
          check_source st (fun t ->
              assert_eq ~expected:(-1)
                (read t st site (inputs [ 0; 1; 2; 3; 4; 5; 6 ]));
              assert_eq ~expected:(-1)
                (read t st site (inputs [ 9; 1; 2; 3; 4; 5; 6 ]))))
        sites);
  it
    "should keep outer bindings when the evaluator retains the call or can \
     defer work" (fun () ->
      List.iter
        (fun retain ->
          let st = Term.create ~eval_mode:Term.Native () in
          st.retain_calls <- retain;
          let id = forwarder st in
          if not retain then st.globals.(id).demand_sites <- Term.Sites_present;
          let site = forwarding id (select st 7 2) (select st 7 4) in
          check_source st (fun t ->
              assert_eq ~expected:(-1)
                (read t st site (inputs [ 0; 1; 2; 3; 4; 5; 6 ]));
              assert_eq ~expected:(st.depth + 1)
                (read t st site (inputs [ 9; 1; 2; 3; 4; 5; 6 ]));
              assert_eq ~expected:(-1)
                (read t st site (inputs [ 9; 1; 2; 3; 4; 8; 6 ]))))
        [ true; false ]);
  it
    "should refuse to narrow a body with an open meta, a lambda or too many \
     arguments" (fun () ->
      let st = Term.create ~eval_mode:Term.Native () in
      let f = Term.Def (define st "use" 1 (Term.Var 0)) in
      let open_meta = variables 0 5 (Term.Meta (Term.fresh_meta st)) in
      let wide = repeat 9 (fun fn -> Term.App (fn, Term.Var 0)) f in
      let bodies =
        [
          Term.App (f, open_meta);
          Term.Lam (Term.explicit "x", Term.Var 0);
          wide;
        ]
      in
      List.iter
        (fun body ->
          let id = define st "wrapper" 6 body in
          (* Force the shape guard to make the decision even for an unused binder. *)
          st.globals.(id).call_plan <- Term.Ordinary_call;
          let site = forwarding id (select st 7 2) (select st 7 4) in
          check_source st (fun t ->
              assert_eq ~expected:(-1)
                (read t st site (inputs [ 0; 1; 2; 3; 4; 5; 6 ]));
              assert_eq ~expected:(-1)
                (read t st site (inputs [ 0; 1; 2; 3; 4; 9; 6 ]))))
        bodies);
  it
    "should check the highest admitted slot and reject an oversized environment"
    (fun () ->
      let st = Term.create ~eval_mode:Term.Native () in
      let width = Sources.max_inputs in
      let id = define st "outer" (width - 1) (Term.Var 0) in
      let site =
        forwarding ~width id (select st width (width - 1)) (select st width 1)
      in
      let xs = List.init width Fun.id in
      let changed = List.map (fun i -> if i = width - 1 then i + 1 else i) xs in
      check_source st (fun t ->
          assert_eq ~expected:(-1) (read t st site (inputs xs));
          assert_eq ~expected:(st.depth + 1)
            (read t st site (inputs (40 :: List.tl xs)));
          assert_eq ~expected:(-1) (read t st site (inputs changed));
          let wider = inputs (xs @ [ 50 ]) in
          for _ = 1 to 2 do
            assert_eq ~expected:(-1) (read t st site wider)
          done));
  it "should bound slot walks and environment width" (fun () ->
      inspect (fun st t ->
          let env =
            List.init (Sources.max_inputs + 4) (fun i -> cell (rigid i))
          in
          let limit = projection (Sources.max_inputs - 4) in
          let wider = projection (Sources.max_inputs - 3) in
          assert_eq ~expected:(-1) (read t st limit env);
          assert_eq ~expected:(st.depth + 1) (read t st limit env);
          for _ = 1 to 2 do
            assert_eq ~expected:(-1) (read t st wider env);
            assert_eq ~expected:(-1) (read t st app env)
          done));
  it
    "should keep the two replacement queues independent and clear them together"
    (fun () ->
      inspect (fun st t ->
          let env = inputs [ 0; 1; 2; 3 ] in
          ignore (read t st (projection 0) env);
          for i = 0 to Sources.capacity do
            assert_eq ~expected:(-1) (read t st app (inputs [ i; 1 ]))
          done;
          assert_eq ~expected:(-1) (read t st app (inputs [ 0; 1 ]));
          assert_eq ~expected:(st.depth + 1)
            (read t st app (inputs [ Sources.capacity; 1 ]));
          assert_eq ~expected:(st.depth + 1) (read t st (projection 0) env);
          Sources.clear t;
          assert_eq ~expected:(-1)
            (read t st app (inputs [ Sources.capacity; 1 ]));
          assert_eq ~expected:(-1) (read t st (projection 0) env)));
  it "should reject cheap, vetoed and unbalanced observations" (fun () ->
      inspect (fun st t ->
          let env = inputs [ 1; 2 ] in
          assert_eq ~expected:(-1)
            (read ~price:(Sources.minimum_ticks - 1) t st app env);
          assert_eq ~expected:(-1) (read ~safe:false t st app env);
          assert_eq ~expected:(-1) (read ~rise:(st.max_depth + 1) t st app env);
          let #(_, peak) =
            Sources.fetch t st app env (fun () ->
                Term.charge st Sources.minimum_ticks;
                st.scope.line_count <- st.scope.line_count + 1;
                #(rigid 2, st.depth))
          in
          assert_eq ~expected:(-1) peak;
          assert_eq ~expected:(-1) (read t st app env)));
  it
    "should decline another owner, a stale solution, a rollback and a \
     different evaluation mode" (fun () ->
      List.iter
        (fun mode ->
          inspect ~mode (fun st t ->
              let env = inputs [ 1; 2 ] in
              ignore (read t st app env);
              assert_eq ~expected:(-1) (read t st app env)))
        [ Term.Reference; Term.Cached; Term.Projection ];
      inspect (fun st t ->
          let env = inputs [ 1; 2 ] in
          ignore (read t st app env);
          inspect (fun other _ ->
              assert_eq ~expected:(-1) (read t other app env));
          st.demand_depth <- 1;
          assert_eq ~expected:(-1) (read t st app env);
          st.demand_depth <- 0;
          st.call_inference <- Term.Lossy;
          assert_eq ~expected:(-1) (read t st app env);
          st.call_inference <- Term.Unique;
          st.scope.reading_line <- true;
          assert_eq ~expected:(-1) (read t st app env);
          st.scope.reading_line <- false;
          st.solved <- st.solved + 1;
          assert_eq ~expected:(-1) (read t st app env);
          st.solved <- st.solved - 1;
          let count = st.meta_count in
          ignore (Term.fresh_meta st);
          Term.retract st [] ~count;
          assert_eq ~expected:(-1) (read t st app env)));
  it "should guard both budgets and propagate a resource failure once"
    (fun () ->
      inspect (fun st t ->
          let env = inputs [ 0; 1 ] in
          ignore (read ~rise:4 t st app env);
          st.depth <- st.max_depth - 4;
          st.fuel <- Sources.minimum_ticks;
          assert_eq ~expected:st.max_depth (read t st app env);
          assert_eq ~expected:(Sources.minimum_ticks - 1) st.fuel;
          let calls = ref 0 in
          let exhausted kind () =
            incr calls;
            #(raise (Term.Resource_exhausted kind), -1)
          in
          let check kind =
            match Sources.fetch t st app env (exhausted kind) with
            | #(_, _) -> fail "expected exhaustion"
            | exception Term.Resource_exhausted reason ->
                assert_eq ~expected:kind reason
          in
          check Term.Steps;
          st.fuel <- 10000;
          st.depth <- 0;
          assert_eq ~expected:(-1) (read ~rise:4 t st app env);
          st.depth <- st.max_depth - 3;
          check Term.Depth;
          assert_eq ~expected:2 !calls))
