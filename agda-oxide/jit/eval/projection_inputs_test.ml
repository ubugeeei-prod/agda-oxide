module Field = Eval_jit.Projection_inputs

let describe, assert_eq, fail = Test.(describe, assert_eq, fail)
let binder = Term.explicit "x"
let lam x = Term.Lam (binder, x)
let cell operand_raw = { Term.operand_raw }
let rigid i = Term.VRigid (i, [])
let rec repeat n f x = if n = 0 then x else repeat (n - 1) f (f x)

let define st name arity body =
  let f = { Term.tree = None; builtin = None; constant = None } in
  let id =
    Term.add_global st ~name ~type_:(Term.Def Term.level_type)
      ~type_value:Term.set_zero (Term.Function f)
  in
  let tree = repeat arity (fun t -> Term.Bind t) (Term.Body (body id)) in
  f.tree <- Some tree;
  st.globals.(id).call_plan <- Term.compile_call tree;
  id

let fixture ?(mode = Term.Native) () =
  let st = Term.create ~max_depth:8 ~eval_mode:mode () in
  let field = define st "field" 5 (fun id -> Term.Proj (Term.Var 0, 0, id)) in
  (st, field)

let argument st width leaf =
  let id = Term.fresh_meta st in
  st.metas.(id).solution <- Some (Eval.eval st [] (repeat width lam leaf));
  let rec apply n fn =
    if n = 0 then fn else apply (n - 1) (Term.App (fn, Term.Var (n - 1)))
  in
  apply width (Term.Meta id)

let call id args =
  List.fold_left (fun head arg -> Term.App (head, arg)) (Term.Def id) args

let env = [ cell (rigid 8); cell (rigid 9) ]
let record = rigid 7

let miss ?(env = env) t (st : Term.t) head expected =
  let before = (st.fuel, st.depth) in
  let #(result, event) = Field.dispatch t st ~env ~head ~record in
  assert_eq ~expected event;
  (match result with Null -> () | This _ -> fail "unexpected projection");
  assert_eq ~expected:before (st.fuel, st.depth)

let warm st head =
  let t = Field.create () in
  miss t st head Field.Cold;
  miss t st head Field.Prepared;
  t

let compare t (st : Term.t) head env record =
  let measure depth fuel action =
    st.depth <- depth;
    st.fuel <- fuel;
    let result =
      try Ok (action ()) with Term.Resource_exhausted r -> Error r
    in
    (result, st.fuel, st.depth)
  in
  for depth = st.max_depth - 5 to st.max_depth do
    for fuel = 0 to 6 do
      let expected =
        measure depth fuel (fun () ->
            Eval.eval_application st env head record [])
      in
      let actual =
        measure depth fuel (fun () ->
            match Field.dispatch t st ~env ~head ~record with
            | #(This x, Field.Hit) -> x
            | _ -> fail "expected a guarded field application")
      in
      assert_eq ~expected actual
    done
  done;
  st.depth <- 0;
  st.fuel <- 100

let path_fixture () =
  let st, field = fixture () in
  let selector = define st "select" 4 (fun _ -> Term.Var 1) in
  let add name definition =
    Term.add_global st ~name ~type_:(Term.Def Term.level_type)
      ~type_value:Term.set_zero definition
  in
  let path = add "path" Term.Axiom in
  let path_elim = add "apply" (Term.Primitive Term.Path_apply) in
  st.faces <- { st.faces with path; path_elim };
  let invoke i = Term.App (Term.Var i, Term.Var 0) in
  let head =
    call field
      (List.map (argument st 8) [ Term.Var 1; Term.Var 0; invoke 5; invoke 4 ])
  in
  let maximum = call Term.level_max [ Term.Var 7; Term.Var 6 ] in
  let body =
    Term.App
      ( head,
        call path_elim
          [
            maximum;
            lam (Term.Var 0);
            Term.Var 3;
            Term.Var 2;
            Term.Var 1;
            Term.Var 0;
          ] )
  in
  (st, selector, head, body)

let path_env st selector value =
  let path = Term.VDef (selector, Term.spine_of [ rigid 5; rigid 4; value ]) in
  let capture i = Eval.eval st env (lam (Term.Var i)) in
  let atom = rigid (Sys.opaque_identity 6) in
  let level offset = Term.VLevel (0, [ (atom, offset) ]) in
  List.map cell
    [ path; rigid 2; rigid 3; capture 1; capture 0; level 0; level 2 ]

let warm_path st selector head =
  let t = warm st head in
  let env = cell (rigid 8) :: path_env st selector record in
  (match Field.dispatch t st ~env ~head ~record with
  | #(This _, Field.Hit) -> ()
  | _ -> fail "expected a recent projection");
  t

let decline_path t (st : Term.t) env body point =
  let before = (st.fuel, st.depth) in
  (match Field.resume_body t st ~env ~body ~point with
  | Null -> ()
  | This _ -> fail "unexpected path projection");
  (match Field.instantiate t st { Term.env; body } point with
  | Null -> ()
  | This _ -> fail "unexpected direct instantiation");
  assert_eq ~expected:before (st.fuel, st.depth)

let () =
  describe "EvalJIT field calls" @@ fun it ->
  it
    "should project each current record with the ordinary fuel and depth limits"
    (fun () ->
      let st, id = fixture () in
      let head =
        call id
          (List.map (argument st 2)
             [
               Term.Var 1;
               Term.Sort (Term.Universe (Term.Var 0));
               Term.Pi (binder, Term.Var 1, Term.Var 2);
               lam (Term.Var 1);
             ])
      in
      let t = warm st head in
      List.iter (compare t st head env)
        [
          record;
          Term.VCon (id, [ cell (rigid 5) ]);
          Term.VFlex (Term.fresh_meta st, []);
        ]);
  it "should run live applications and projections on the current operands"
    (fun () ->
      let st, id = fixture () in
      let unary = define st "unary" 1 (fun _ -> Term.Var 0) in
      let binary = define st "binary" 2 (fun _ -> Term.Var 1) in
      let charge = Term.App (Term.Def unary, Term.Var 0) in
      let head =
        call id
          (List.map (argument st 2)
             [
               Term.Proj (Term.Var 0, 0, id);
               Term.App (Term.Var 1, Term.Var 0);
               call binary [ Term.Var 1; Term.Var 0 ];
               charge;
             ])
      in
      let t = warm st head in
      compare t st head env record;
      let fn = Eval.eval st [] (lam charge) in
      compare t st head [ cell (rigid 1); cell fn ] record);
  it "should recheck adjacent functions and preserve nested depth on a miss"
    (fun () ->
      let st, id = fixture () in
      let tick = define st "tick" 1 (fun _ -> Term.Var 0) in
      let value = rigid 6 in
      let closed i =
        Eval.eval st (List.init i (fun _ -> cell value)) (lam (Term.Var i))
      in
      let invoke i = Term.App (Term.Var i, Term.Var 2) in
      let head =
        call id
          (List.map (argument st 3)
             [ Term.Var 1; Term.Var 0; invoke 1; invoke 0 ])
      in
      let t = warm st head in
      let run right left =
        compare t st head [ cell right; cell left; cell value ] record
      in
      let costly = Eval.eval st [] (lam (call tick [ Term.Var 0 ])) in
      let partial = Eval.eval st [] (lam (lam (Term.Var 1))) in
      run (closed 7) (closed 9);
      run (closed 0) (closed 32);
      run (closed 33) (closed 1);
      run costly (closed 2);
      run (closed 1) costly;
      run partial (closed 1);
      run (closed 1) partial;
      run (closed 7) (closed 9));
  it "should read both captures inside the lambda frame" (fun () ->
      let st, id = fixture () in
      let drop = argument st 2 (Term.Var 0) in
      let invoke i = argument st 2 (Term.App (Term.Var i, Term.Var 0)) in
      let head = call id [ drop; drop; invoke 1; invoke 0 ] in
      let t = warm st head in
      let missing = Eval.eval st [] (lam (Term.Var 1)) in
      let present = Eval.eval st env (lam (Term.Var 1)) in
      let check values =
        st.depth <- 0;
        let fuel = st.fuel in
        (match Field.dispatch t st ~env:values ~head ~record with
        | exception Term.Internal "unbound variable" -> ()
        | _ -> fail "skipped a missing capture");
        assert_eq ~expected:(fuel, 2) (st.fuel, st.depth)
      in
      check [ cell present; cell missing ];
      check [ cell missing; cell present ]);
  it "should retain both comparison ticks per maximum when sharing changes"
    (fun () ->
      let st, id = fixture () in
      let max () =
        argument st 2 (call Term.level_max [ Term.Var 1; Term.Var 0 ])
      in
      let drop = argument st 2 (Term.Var 0) in
      let head = call id [ max (); max (); drop; drop ] in
      let t = warm st head in
      let x = rigid (Sys.opaque_identity 12)
      and y = rigid (Sys.opaque_identity 12) in
      assert_eq ~expected:false (x == y);
      let values l r = [ cell r; cell l ] in
      let run l r = compare t st head (values l r) record in
      let cost l r =
        let before = st.fuel in
        match Field.dispatch t st ~env:(values l r) ~head ~record with
        | #(This _, Field.Hit) -> before - st.fuel
        | _ -> fail "expected a guarded field application"
      in
      (* One field tick and zero, two or four atom comparisons. *)
      assert_eq ~expected:1 (cost x x);
      assert_eq ~expected:3 (cost x (rigid 7));
      assert_eq ~expected:5 (cost x y);
      run x x;
      run x y;
      run x (rigid 7);
      run x x;
      let fn = define st "changed" 2 (fun _ -> Term.Var 1) in
      st.globals.(Term.level_max).definition <- st.globals.(fn).definition;
      run x x);
  it "should force live levels and run a replacement successor" (fun () ->
      let st, id = fixture () in
      let tick = define st "tick" 1 (fun _ -> Term.Var 0) in
      let head =
        call id
          (List.map (argument st 2)
             [
               Term.Var 0;
               Term.Var 1;
               call Term.level_max [ Term.Var 0; Term.Var 1 ];
               call Term.level_suc [ Term.Var 0 ];
             ])
      in
      let t = warm st head in
      let x = rigid 8 in
      let run value = compare t st head [ cell value; cell x ] record in
      run x;
      let meta = Term.fresh_meta st in
      st.metas.(meta).solution <-
        Some (Eval.eval st [] (lam (call tick [ Term.Var 0 ])));
      run (Term.VFlex (meta, [ Term.EApp (cell x) ]));
      run (Term.VLevel (0, [ (x, 1) ]));
      st.globals.(Term.level_suc).definition <- st.globals.(tick).definition;
      run x);
  it "should invalidate either recent slot without changing the other"
    (fun () ->
      let st, id = fixture () in
      let source () =
        let arg = argument st 2 (Term.Var 1) in
        call id [ arg; arg; arg; arg ]
      in
      let a = source () in
      let b = source () in
      let t = warm st a in
      compare t st a env record;
      miss t st b Field.Cold;
      miss t st b Field.Prepared;
      compare t st b env record;
      let saved = st.metas.(0).solution in
      st.metas.(0).solution <- None;
      miss t st a Field.Invalidated;
      st.metas.(0).solution <- saved;
      compare t st b env record;
      miss t st a Field.Prepared;
      compare t st a env record;
      miss ~env:[] t st b Field.Invalidated;
      compare t st a env record;
      miss t st b Field.Prepared;
      compare t st b env record);
  it "should follow replacement of a recent slot on a last-meta collision"
    (fun () ->
      let st, id = fixture () in
      let source arg = call id [ arg; arg; arg; arg ] in
      let a = source (argument st 2 (Term.Var 1)) in
      let t = warm st a in
      compare t st a env record;
      for _ = 1 to 31 do
        ignore (Term.fresh_meta st)
      done;
      let b = source (argument st 2 (Term.Var 0)) in
      miss t st b Field.Cold;
      miss t st b Field.Prepared;
      compare t st b env record;
      miss t st a Field.Cold;
      miss t st b Field.Cold);
  it "should enable the body entry only after preparing a candidate" (fun () ->
      let st, selector, head, body = path_fixture () in
      let t = Field.create () in
      let closure = { Term.env = path_env st selector record; body } in
      let point = rigid 9 in
      assert_eq ~expected:false (Field.has_body_candidate t);
      miss t st head Field.Cold;
      assert_eq ~expected:false (Field.has_body_candidate t);
      miss t st head Field.Prepared;
      assert_eq ~expected:true (Field.has_body_candidate t);
      let env = cell point :: closure.env in
      (match Field.dispatch t st ~env ~head ~record with
      | #(This _, Field.Hit) -> ()
      | _ -> fail "expected a recent plan");
      let expected = Eval.instantiate st closure point in
      (match Field.instantiate t st closure point with
      | This actual -> assert_eq ~expected actual
      | Null -> fail "expected an early projection");
      (* Evict the last-meta slot. The scope hint survives. The old plan
         cannot be used, even if the original closure is still live. *)
      for _ = 1 to 31 do
        ignore (Term.fresh_meta st)
      done;
      let other =
        match head with
        | Term.App (prefix, _) -> Term.App (prefix, argument st 8 (Term.Var 0))
        | _ -> fail "expected a projection"
      in
      miss t st other Field.Cold;
      assert_eq ~expected:true (Field.has_body_candidate t);
      st.depth <- st.max_depth;
      st.fuel <- 0;
      (match Field.instantiate t st closure point with
      | Null -> ()
      | This _ -> fail "used a displaced plan");
      assert_eq ~expected:(0, st.max_depth) (st.fuel, st.depth);
      assert_eq ~expected:false (Field.has_body_candidate (Field.create ())));
  it "should keep the body entry dormant for incompatible field schedules"
    (fun () ->
      let st, id = fixture () in
      let inputs width slot =
        let invoke i = Term.App (Term.Var i, Term.Var 0) in
        call id
          (List.map (argument st width)
             [ Term.Var 1; Term.Var 0; invoke (slot + 1); invoke slot ])
      in
      let check head =
        let t = warm st head in
        assert_eq ~expected:false (Field.has_body_candidate t)
      in
      check (inputs 3 1);
      check (inputs 8 0);
      let drop = argument st 8 (Term.Var 0) in
      check (call id [ drop; drop; drop; drop ]));
  it "should resume a path body at each depth and fuel boundary" (fun () ->
      let st, selector, head, body = path_fixture () in
      let t = warm_path st selector head in
      let measure depth fuel action =
        st.depth <- depth;
        st.fuel <- fuel;
        let result =
          try Ok (action ()) with Term.Resource_exhausted r -> Error r
        in
        (result, st.fuel, st.depth)
      in
      let run env point =
        let closure = { Term.env; body } in
        for depth = st.max_depth - 4 to st.max_depth do
          for fuel = 0 to 5 do
            let expected =
              measure depth fuel (fun () ->
                  Eval.instantiate_body st env body point)
            in
            let actual =
              measure depth fuel (fun () ->
                  Term.enter st;
                  match Field.resume_body t st ~env ~body ~point with
                  | Null -> fail "expected a path projection"
                  | This value ->
                      st.depth <- st.depth - 1;
                      value)
            in
            assert_eq ~expected actual;
            let direct =
              measure depth fuel (fun () ->
                  match Field.instantiate t st closure point with
                  | This value -> value
                  | Null -> fail "expected a direct instantiation")
            in
            assert_eq ~expected direct
          done
        done;
        st.depth <- 0;
        st.fuel <- 100
      in
      let tail = path_env st selector (Term.VCon (selector, [ cell record ])) in
      run tail (rigid 8);
      run tail (rigid 9);
      run (path_env st selector (rigid 11)) (rigid 10));
  it "should reject a changed point, capture or level without forcing"
    (fun () ->
      let st, selector, head, body = path_fixture () in
      let t = warm_path st selector head in
      let env = path_env st selector record in
      let point = rigid 9 in
      let decline ?(point = point) env = decline_path t st env body point in
      let replace i v =
        List.mapi (fun j x -> if i = j then cell v else x) env
      in
      decline [];
      decline (List.take 6 env);
      decline ~point:(Term.VDef (st.faces.path, [])) env;
      decline ~point:(Term.VFlex (Term.fresh_meta st, [])) env;
      decline (replace 0 (Term.VDef (selector, [ Term.EApp (cell record) ])));
      decline (replace 3 (Eval.eval st [] (lam (Term.Var 1))));
      decline (replace 4 (Eval.eval st [] (lam (Term.Def selector))));
      decline
        (replace 5 (Term.VLevel (0, [ (rigid (Sys.opaque_identity 6), 0) ])));
      decline (replace 6 (Term.VLevel (0, [ (rigid 7, 0) ])));
      decline (replace 6 (Term.VFlex (Term.fresh_meta st, [])));
      match Field.resume_body t st ~env ~body ~point with
      | This _ -> ()
      | Null -> fail "a declined body displaced its plan");
  it "should check the path syntax even with the same prepared head" (fun () ->
      let st, selector, head, _ = path_fixture () in
      let t = warm_path st selector head in
      let env = path_env st selector record in
      let decline level family path =
        let args =
          [ level; family; Term.Var 3; Term.Var 2; path; Term.Var 0 ]
        in
        let body = Term.App (head, call st.faces.path_elim args) in
        decline_path t st env body (rigid 9)
      in
      let maximum i = call Term.level_max [ Term.Var i; Term.Var 6 ] in
      let family = lam (Term.Var 0) in
      decline (maximum 0) family (Term.Var 1);
      decline (maximum 8) family (Term.Var 1);
      decline (maximum 7) (call selector [ Term.Var 0 ]) (Term.Var 1);
      decline (maximum 7) family (Term.Var 2));
  it "should check the current selector, primitives, solutions and field"
    (fun () ->
      let st, selector, head, body = path_fixture () in
      let env = path_env st selector record in
      let point = rigid 8 in
      let decline t = decline_path t st env body point in
      decline (Field.create ());
      let t = warm_path st selector head in
      let changed = define st "other" 4 (fun _ -> Term.Var 2) in
      let replace id =
        let g = st.globals.(id) in
        let saved = g.definition in
        g.definition <- st.globals.(changed).definition;
        decline t;
        g.definition <- saved
      in
      replace selector;
      replace st.faces.path_elim;
      replace Term.level_max;
      st.call_inference <- Term.Lossy;
      decline t;
      st.call_inference <- Term.Unique;
      let saved = st.metas.(0).solution in
      st.metas.(0).solution <- None;
      decline t;
      st.metas.(0).solution <- saved;
      match Term.spine4 head with
      | Term.Applied4 (Term.Def id, _, _, _, _) -> replace id
      | _ -> fail "expected a field head");
  it "should recheck a recent global even after its index leaves scope"
    (fun () ->
      let st, id = fixture () in
      let arg = argument st 2 (Term.Var 1) in
      let head = call id [ arg; arg; arg; arg ] in
      let t = warm st head in
      compare t st head env record;
      let count = st.global_count in
      st.global_count <- id;
      miss t st head Field.Bypass;
      st.global_count <- count;
      compare t st head env record);
  it "should guard all four solutions before entering any live body" (fun () ->
      let st, id = fixture () in
      let unary = define st "tick" 1 (fun _ -> Term.Var 0) in
      let head =
        call id
          (List.init 4 (fun _ ->
               argument st 2 (Term.App (Term.Def unary, Term.Var 1))))
      in
      for meta = 0 to 3 do
        let t = warm st head in
        let saved = st.metas.(meta).solution in
        st.metas.(meta).solution <-
          Some (Eval.eval st [] (lam (lam (Term.Var 0))));
        miss t st head Field.Invalidated;
        st.metas.(meta).solution <- saved
      done);
  it "should allow new unused captures but reject a withdrawn meta" (fun () ->
      let st, id = fixture () in
      let arg = argument st 2 (Term.App (Term.Var 1, Term.Var 0)) in
      let head = call id [ arg; arg; arg; arg ] in
      let t = warm st head in
      let meta = st.metas.(0) in
      (match meta.solution with
      | Some (Term.VLam (b, c)) ->
          meta.solution <-
            Some (Term.VLam (b, { c with env = [ cell (rigid 12) ] }))
      | _ -> fail "expected a lambda");
      compare t st head env record;
      st.meta_count <- 0;
      miss t st head Field.Invalidated);
  it "should decline a stale projection tree and use a refreshed field"
    (fun () ->
      let st, id = fixture () in
      let arg = argument st 2 (Term.Var 0) in
      let head = call id [ arg; arg; arg; arg ] in
      let t = warm st head in
      let pair = Term.VCon (id, [ cell (rigid 1); cell (rigid 2) ]) in
      compare t st head env pair;
      let tree =
        repeat 5
          (fun t -> Term.Bind t)
          (Term.Body (Term.Proj (Term.Var 0, 1, id)))
      in
      let global = st.globals.(id) in
      (match global.definition with
      | Term.Function f -> f.tree <- Some tree
      | _ -> fail "expected a projection");
      miss t st head Field.Bypass;
      global.call_plan <- Term.compile_call tree;
      compare t st head env pair);
  it "should bound slices and check the longest one before replay" (fun () ->
      let st, id = fixture () in
      let arg = argument st 2 (Term.Var 0) in
      let prefix n =
        call id [ arg; argument st n (Term.Var (n - 1)); arg; arg ]
      in
      let head = prefix 32 in
      let t = warm st head in
      compare t st head (List.init 32 (fun i -> cell (rigid i))) record;
      miss t st head Field.Invalidated;
      let long = prefix 33 in
      miss t st long Field.Cold;
      miss t st long Field.Rejected;
      miss t st long Field.Skipped;
      miss t st head Field.Cold);
  it "should decline unsolved, captured, partial and nonconsecutive inputs"
    (fun () ->
      let st, id = fixture () in
      let arg = argument st 2 (Term.Var 0) in
      let unsolved = call id [ arg; arg; arg; arg ] in
      let t = Field.create () in
      let saved = st.metas.(0).solution in
      st.metas.(0).solution <- None;
      miss t st unsolved Field.Cold;
      miss t st unsolved Field.Rejected;
      st.metas.(0).solution <- saved;
      st.solved <- st.solved + 1;
      miss t st unsolved Field.Cold;
      miss t st unsolved Field.Prepared;
      List.iter
        (fun input ->
          let head = call id [ arg; input; arg; arg ] in
          miss t st head Field.Cold;
          miss t st head Field.Rejected)
        [
          argument st 2 (Term.Var 2);
          argument st 1 (Term.Var 0);
          Term.App (Term.App (Term.Meta 0, Term.Var 2), Term.Var 0);
          argument st 2 (Term.App (Term.Var 1, lam (Term.Var 0)));
        ]);
  it "should recheck the direct field entry and evaluation mode" (fun () ->
      let st, id = fixture () in
      let arg = argument st 2 (Term.Var 1) in
      let head = call id [ arg; arg; arg; arg ] in
      let t = warm st head in
      st.call_inference <- Term.Lossy;
      miss t st head Field.Bypass;
      st.call_inference <- Term.Unique;
      st.demand_depth <- 1;
      miss t st head Field.Bypass;
      st.demand_depth <- 0;
      miss t st (Term.App (head, arg)) Field.Bypass;
      st.globals.(id).call_plan <- Term.Ordinary_call;
      miss t st head Field.Bypass;
      List.iter
        (fun mode ->
          let st, _ = fixture ~mode () in
          miss t st head Field.Bypass)
        [ Term.Reference; Term.Cached; Term.Projection ])
