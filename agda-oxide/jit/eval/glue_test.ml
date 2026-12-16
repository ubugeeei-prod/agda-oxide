module Fixture = Glue_fixture_test

let describe, require, fail, assert_eq =
  Test.(describe, require, fail, assert_eq)

module Glue = Eval_jit.Glue

let cell, binder, lam, app, point = Fixture.(cell, binder, lam, app, point)

let fixture, ordinary, install, measure, check_hit, check_miss =
  Fixture.(fixture, ordinary, install, measure, check_hit, check_miss)

let path_fixture () =
  let st, transport, names, _, family = fixture () in
  let add name definition =
    Term.add_global st ~name ~type_:(Term.Def Term.level_type)
      ~type_value:Term.set_zero definition
  in
  let function_ name tree =
    add name
      (Term.Function { tree = Some tree; builtin = None; constant = None })
  in
  let path_elim = add "apply" (Term.Primitive Term.Path_apply) in
  let path = add "PathP" Term.Axiom in
  st.faces <- { st.faces with path_elim; path };
  let wrap fn path args =
    let arg = Term.Var (1 + List.length args) in
    let operand = app path_elim [ arg; lam arg; arg; arg; path; point ] in
    Term.VLam
      (binder, { env = fn :: args; body = Term.App (Term.Var 1, operand) })
  in
  match family with
  | Term.VLam (_, { env = identity :: line :: [ ty; level ]; _ }) ->
      (st, transport, names, function_, wrap, identity, line, ty, level)
  | _ -> assert false

let () =
  describe "EvalJIT Glue openings" @@ fun it ->
  it "should forward only the computed path on a miss without reading slots"
    (fun () ->
      let st, transport, names, size, _ = fixture () in
      let t = Glue.create () in
      let family path point =
        let call = Term.App (Term.App (Term.Var 6, path), point) in
        Term.VLam (binder, { env = []; body = Term.App (Term.Var 1, call) })
      in
      let miss family =
        let initial = (st.fuel, st.depth) in
        let #(value, hint) =
          Glue.dispatch t st ~transport ~names ~size ~family
            ~base:Term.zero_level
        in
        assert_eq ~expected:initial (st.fuel, st.depth);
        require (value = Null) "unexpected hit";
        hint
      in
      let no_hint family =
        match miss family with Null -> () | This _ -> fail "unexpected path"
      in
      let path first second witness =
        let head = Term.Proj (Term.Var 2, first, 0) in
        let args = Term.App (Term.App (head, Term.Var 3), Term.Var 4) in
        Term.App (Term.Proj (args, second, 1), witness)
      in
      let check expected arg =
        match miss (family arg point) with
        | Null -> fail "lost the computed path"
        | This term ->
            require (term == arg) "copied the path";
            assert_eq ~expected (Eval_jit.Glue_opening.projected_candidate term)
      in
      check true (path 1 0 (Term.Var 5));
      check false (path 0 0 (Term.Var 5));
      check false (path 1 1 (Term.Var 5));
      check false (path 1 0 (Term.Def 5));
      no_hint (family (Term.Var 2) point);
      no_hint (family (path 1 0 (Term.Var 5)) (Term.Var 1));
      no_hint Term.zero_level);
  it
    "should rebuild both endpoints with fresh spines and the current blocked \
     base" (fun () ->
      let st, transport, names, size, family = fixture () in
      let t = Glue.create () in
      install t st transport names size family;
      let copy =
        match family with
        | Term.VLam (p, c) ->
            Term.VLam
              ( p,
                {
                  body = Term.App (Term.Var 1, Term.App (Term.Var 2, Term.Var 0));
                  env = List.map Fun.id c.env;
                } )
        | _ -> assert false
      in
      let run base () =
        match Glue.run t st ~transport ~names ~size ~family:copy ~base with
        | This value -> value
        | Null -> fail "miss on copied cells"
      in
      let rigid = Term.VRigid (3, [])
      and blocked = Term.VFlex (Term.fresh_meta st, []) in
      List.iter
        (fun base ->
          let expected =
            measure st 128 0 (fun () ->
                ordinary st transport names size copy base)
          in
          assert_eq ~expected (measure st 128 0 (run base)))
        [ rigid; blocked ];
      match (run blocked (), run blocked ()) with
      | Term.VCon (_, a), Term.VCon (_, b) ->
          require (a != b) "shared result spine"
      | _ -> fail "missing endpoint marks");
  it "should preserve fuel and depth on every exit including residual failures"
    (fun () ->
      let st, transport, names, size, family = fixture () in
      let t = Glue.create () and base = Term.VRigid (2, []) in
      let start = st.fuel in
      install t st transport names size family;
      let opening = start - st.fuel in
      let generic () = ordinary st transport names size family base in
      let hit () =
        match Glue.run t st ~transport ~names ~size ~family ~base with
        | This value -> value
        | Null -> fail "miss at the exact opening budget"
      in
      let exhausted = (Error Term.Steps, 0, 0) in
      assert_eq ~expected:exhausted (measure st opening 0 generic);
      assert_eq ~expected:exhausted (measure st opening 0 hit);
      let resumed () =
        match Glue.run t st ~transport ~names ~size ~family ~base with
        | This value -> value
        | Null -> generic ()
      in
      for fuel = 0 to 48 do
        assert_eq
          ~expected:(measure st fuel 0 generic)
          (measure st fuel 0 resumed)
      done;
      for available = 0 to 12 do
        let depth = st.max_depth - available in
        Glue.clear t;
        ignore
          (measure st 100 depth (fun () ->
               install t st transport names size family));
        assert_eq
          ~expected:(measure st 100 depth generic)
          (measure st 100 depth resumed)
      done);
  it "should ignore unused cells and pin every residual input" (fun () ->
      let st, transport, names, size, family = fixture () in
      let t = Glue.create () in
      match family with
      | Term.VLam (p, ({ env = [ f; g; ty; level ]; _ } as c)) ->
          let extend ty x =
            Term.VLam (p, { c with env = [ f; g; ty; level; cell x ] })
          in
          install t st transport names size (extend ty Term.zero_level);
          let fresh = Term.VFlex (Term.fresh_meta st, []) in
          check_hit t st transport names size (extend ty fresh);
          check_miss t st transport names size (extend (cell fresh) fresh)
      | _ -> assert false);
  it "should read branch arguments from the current direct path" (fun () ->
      let st, transport, names, function_, wrap, identity, line, ty, level =
        path_fixture ()
      in
      let body =
        match Eval.force_operand st line with
        | Term.VLam (_, c) -> c.body
        | _ -> assert false
      in
      let tree = Term.Bind (Term.Bind (Term.Bind (Term.Body body))) in
      let head = function_ "line" tree and other = function_ "other" tree in
      let path fn id spine unused =
        wrap fn (Term.Var 2)
          [ cell (Term.VDef (id, spine)); level; cell unused ]
      in
      let args () = [ Term.EApp ty; Term.EApp level ] in
      let first = path identity head (args ()) Term.zero_level in
      let size = Eval.transport_bound st first in
      let t = Glue.create () in
      install t st transport names size first;
      let id = cell (Eval.eval st [ line ] (lam point)) in
      let fresh = Term.VFlex (Term.fresh_meta st, []) in
      let next = path id head (args ()) fresh in
      assert_eq ~expected:size (Eval.transport_bound st next);
      check_hit t st transport names size next;
      let miss fn head args =
        check_miss t st transport names size (path fn head args fresh)
      in
      miss line head (args ());
      miss id other (args ());
      miss id head [ Term.EApp line; Term.EApp level ];
      miss id head [ Term.EApp ty; Term.EApp line ];
      miss id head (Term.EProj (0, other) :: args ());
      miss id head [ Term.EApp ty ];
      Glue.clear t;
      check_miss t st transport names size next);
  it "should guard a single copattern receiver through its rigid argument"
    (fun () ->
      let st, transport, names, function_, wrap, identity, line, ty, level =
        path_fixture ()
      in
      let field = function_ "field" (Term.Bind (Term.Bind (Term.Body point))) in
      let tree =
        Term.Bind (Term.Copattern { record = field; fields = [: field :] })
      in
      let owner = function_ "record" tree and other = function_ "other" tree in
      let path = Term.App (Term.Proj (Term.Var 2, 0, field), Term.Var 3) in
      let source head arg blocker unused =
        let record = cell (Term.VBlocked (head, [ Term.EApp arg ], blocker)) in
        wrap identity path [ record; line; ty; level; cell unused ]
      in
      let t = Glue.create () in
      let first = source owner level Term.rigid Term.zero_level in
      let size = Eval.transport_bound st first in
      install t st transport names size first;
      let fresh = Term.fresh_meta st in
      let make head arg blocker =
        source head arg blocker (Term.VFlex (fresh, []))
      in
      let next = make owner level Term.rigid in
      assert_eq ~expected:size (Eval.transport_bound st next);
      check_hit t st transport names size next;
      let base = Term.VRigid (3, []) in
      let resumed () =
        match Glue.dispatch t st ~transport ~names ~size ~family:next ~base with
        | #(This value, Null) -> value
        | _ -> fail "expected a complete transport without a residual path"
      in
      let expected =
        measure st 128 0 (fun () -> ordinary st transport names size next base)
      in
      assert_eq ~expected (measure st 128 0 resumed);
      let miss family = check_miss t st transport names size family in
      miss (make owner ty Term.rigid);
      miss (make other level Term.rigid);
      miss (make owner level fresh));
  it "should keep the ordinary guard when the direct path is a closure"
    (fun () ->
      let st, transport, names, _, wrap, identity, line, ty, level =
        path_fixture ()
      in
      let direct x = wrap identity (Term.Var 2) [ line; ty; level; x ] in
      let other args =
        Term.VLam
          ( binder,
            {
              env = identity :: line :: ty :: level :: args;
              body = Term.App (Term.Var 1, Term.App (Term.Var 2, point));
            } )
      in
      let first = direct level in
      let t = Glue.create () and size = Eval.transport_bound st first in
      List.iter
        (install t st transport names size)
        [ other []; first; other [ line ] ];
      List.iter
        (check_hit t st transport names size)
        [ first; other []; other [ line ] ];
      check_miss t st transport names size (direct ty));
  it "should retain a projected receiver read by a second operand" (fun () ->
      let st, transport, names, function_, wrap, identity, line, ty, level =
        path_fixture ()
      in
      let field = function_ "field" (Term.Bind (Term.Bind (Term.Body point))) in
      let tree =
        Term.Bind (Term.Copattern { record = field; fields = [: field :] })
      in
      let owner = function_ "record" tree in
      let argument = Term.App (lam (Term.Var 4), Term.Var 2) in
      let path = Term.App (Term.Proj (Term.Var 2, 0, field), argument) in
      let source () =
        let arg = Sys.opaque_identity level in
        let record =
          cell (Term.VBlocked (owner, [ Term.EApp arg ], Term.rigid))
        in
        wrap identity path [ record; line; ty; level ]
      in
      let t = Glue.create () and first = source () in
      let size = Eval.transport_bound st first in
      install t st transport names size first;
      check_hit t st transport names size first;
      check_miss t st transport names size (source ()));
  it "should require headroom for every nested entry of the observed prefix"
    (fun () ->
      let st, transport, names, size, family = fixture () in
      let t = Glue.create () in
      let observe peak =
        st.depth <- 3;
        let #(ok, _) =
          Glue.observe
            ~peak_depth:(fun () -> peak)
            t st ~transport ~names ~size ~family
            ~stable:(fun () -> true)
        in
        require ok "missing depth observation"
      in
      observe 35;
      st.depth <- st.max_depth - 31;
      check_miss t st transport names size family;
      let base = Term.VRigid (2, []) in
      let depth = st.max_depth - 32 in
      let expected =
        measure st 128 depth (fun () ->
            ordinary st transport names size family base)
      in
      let actual =
        measure st 128 depth (fun () ->
            match Glue.run t st ~transport ~names ~size ~family ~base with
            | This value -> value
            | Null -> fail "miss at observed peak")
      in
      assert_eq ~expected actual;
      List.iter
        (fun peak ->
          observe peak;
          st.depth <- 4;
          check_miss t st transport names size family)
        [ 3; st.max_depth + 1 ]);
  it "should bound input discovery and evict the oldest of two computed paths"
    (fun () ->
      let st, transport, names, size, family = fixture () in
      let t = Glue.create () in
      let source =
        match family with Term.VLam (_, c) -> c | _ -> assert false
      in
      let variant env body = Term.VLam (binder, { env; body }) in
      let extend n =
        variant
          (source.env
          @ List.init
              (n - List.length source.env)
              (fun _ -> cell Term.zero_level))
          source.body
      in
      let rec nest depth body =
        if depth = 0 then body
        else nest (depth - 1) (Term.App (Term.Var 1, body))
      in
      let deep n = variant source.env (nest n source.body) in
      let observe family =
        let #(ok, _) =
          Glue.observe t st ~transport ~names ~size ~family ~stable:(fun () ->
              true)
        in
        ok
      in
      let hits family =
        match
          Glue.run t st ~transport ~names ~size ~family ~base:Term.zero_level
        with
        | Null -> false
        | This _ -> true
      in
      (* The second closure can still open, but two selected inputs have
         no corresponding slot in the caller. *)
      let missing =
        match source.env with
        | a :: b :: _ -> variant [ a; b ] source.body
        | _ -> assert false
      in
      assert_eq ~expected:false (observe missing);
      assert_eq ~expected:false (observe (extend (Glue.max_slots + 1)));
      let n = (Glue.max_nodes - 5) / 2 in
      assert_eq ~expected:false (observe (deep (n + 1)));
      let wide = extend Glue.max_slots and long = deep n in
      List.iter (install t st transport names size) [ family; wide ];
      assert_eq ~expected:true (hits family);
      install t st transport names size long;
      assert_eq ~expected:false (hits family);
      assert_eq ~expected:true (hits wide);
      assert_eq ~expected:true (hits long));
  it "should reject changed captures, stale scopes and incomplete observations"
    (fun () ->
      let st, transport, names, size, family = fixture () in
      let t = Glue.create () in
      let miss st size family = check_miss t st transport names size family in
      let #(installed, _) =
        Glue.observe t st ~transport ~names ~size ~family ~stable:(fun () ->
            false)
      in
      require (not installed) "cached stateful observation";
      miss st size family;
      let failure =
        measure st 0 0 (fun () -> install t st transport names size family)
      in
      (match failure with
      | Error Term.Steps, _, _ -> ()
      | _ -> fail "missing step limit");
      st.fuel <- 1000;
      st.depth <- 0;
      miss st size family;
      install t st transport names size family;
      miss st (size + 1) family;
      (match family with
      | Term.VLam (p, c) ->
          miss st size (Term.VLam (p, { c with body = Term.Var 0 }));
          let fresh = Eval.eval st [] (lam point) in
          miss st size
            (Term.VLam (p, { c with env = cell fresh :: List.tl c.env }))
      | _ -> assert false);
      let fork = Term.fork st ~fuel:128 in
      fork.scope.opening_at <- fork.solved;
      miss fork size family;
      st.scope.reading_line <- true;
      miss st size family;
      st.scope.reading_line <- false;
      st.call_inference <- Term.Lossy;
      miss st size family;
      st.call_inference <- Term.Unique;
      st.demand_depth <- st.demand_depth + 1;
      miss st size family;
      st.demand_depth <- st.demand_depth - 1;
      st.solved <- st.solved + 1;
      miss st size family;
      st.solved <- st.solved - 1;
      st.globals.(transport).sealed <- true;
      miss st size family;
      st.globals.(transport).sealed <- false;
      Glue.clear t;
      miss st size family)
