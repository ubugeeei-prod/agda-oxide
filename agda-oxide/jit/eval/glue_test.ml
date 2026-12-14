let describe, require, fail, assert_eq =
  Test.(describe, require, fail, assert_eq)

module Glue = Eval_jit.Glue

let cell operand_raw = { Term.operand_raw }
let binder = Term.explicit "i"
let lam body = Term.Lam (binder, body)
let app id args = List.fold_left (fun f x -> Term.App (f, x)) (Term.Def id) args
let point = Term.Var 0

(* Both endpoints mark the current base. The identity and the line are
   separate live calls. The line's two constant inputs also occur in the
   outer environment, which lets the plan address them by slot. *)
let fixture () =
  let st = Term.create ~eval_mode:Term.Native () in
  let add name definition =
    Term.add_global st ~name ~type_:(Term.Def Term.level_type)
      ~type_value:Term.set_zero definition
  in
  let prim name p = add name (Term.Primitive p) in
  let interval = prim "I" Term.Interval_type in
  let zero = prim "zero" Term.Interval_zero
  and one = prim "one" Term.Interval_one in
  let min = prim "min" Term.Interval_min
  and max = prim "max" Term.Interval_max in
  let endpoints = { Term.zero; one; min; max } in
  let negation = prim "neg" (Term.Interval_negation endpoints) in
  let names = { Term.interval; endpoints; negation } in
  let transport = prim "transport" (Term.Kan (Term.Transport, names)) in
  let union = prim "union" (Term.Partial_union endpoints) in
  st.faces <- { st.faces with union; transport; endpoints };
  let field = { Term.tree = None; builtin = None; constant = None } in
  let fst = add "fst" (Term.Function field) and snd = add "snd" Term.Axiom in
  let tree = Term.Bind (Term.Body (Term.Proj (point, 0, fst))) in
  field.tree <- Some tree;
  st.globals.(fst).call_plan <- Term.compile_call tree;
  let body = Term.Body (Term.App (Term.Def fst, point)) in
  let tree = Term.Bind (Term.Bind (Term.Bind (Term.Bind (Term.Bind body)))) in
  let equiv_fun =
    add "forward"
      (Term.Function { tree = Some tree; builtin = None; constant = None })
  in
  let kit = { Term.equiv_fun; fst; snd; proof = fst } in
  let glue = prim "Glue" (Term.Kan (Term.Glue_type kit, names)) in
  let pair_info =
    {
      Term.parameters = 0;
      indices = 0;
      constructors = [||];
      record = true;
      eta = true;
      projections = [| fst; snd |];
      transport_parameters = [||];
      irrelevant = [||];
      positive = [||];
      defined = true;
    }
  in
  let datatype = add "Pair" (Term.Datatype pair_info) in
  let ctor =
    add "pair"
      (Term.Constructor
         {
           datatype;
           ordinal = 0;
           parameters = 0;
           fields = 2;
           index_fields = None;
         })
  in
  pair_info.constructors <- [| ctor |];
  let pair x y = Term.App (Term.App (Term.Con ctor, x), y) in
  let mark = pair point (Term.Var 2) in
  let ty = Term.Def Term.level_type and level = Term.Def Term.level_zero in
  let branch image centre =
    let proof = lam (pair (pair centre ty) ty) in
    lam (pair ty (pair (lam image) (pair proof ty)))
  in
  let neg = app negation [ point ] in
  let face = app max [ neg; point ] in
  let system =
    app union
      [ level; neg; point; lam ty; branch mark point; branch point mark ]
  in
  let project = lam (Term.Proj (Term.App (Term.Var 1, point), 1, snd)) in
  let equiv = Term.App (lam project, system) in
  let args =
    [ cell (Term.VDef (Term.level_type, [])); cell (Term.VRigid (1, [])) ]
  in
  let line =
    Eval.eval st args
      (lam (app glue [ Term.Var 2; level; Term.Var 1; face; lam ty; equiv ]))
  in
  let identity = Eval.eval st [] (lam point) in
  let family =
    Term.VLam
      ( binder,
        {
          env = cell identity :: cell line :: args;
          body = Term.App (Term.Var 1, Term.App (Term.Var 2, Term.Var 0));
        } )
  in
  st.scope.opening_at <- st.solved;
  let size = Eval.transport_bound st family in
  (st, transport, names, size, family)

let ordinary st id names size family base =
  let line = Eval.force st (Eval.apply st family (Term.VRigid (size, []))) in
  match Eval.transport_line st names size line with
  | `Glue (kit, la, lt, a, side, equiv) ->
      Term.enter st;
      let value =
        Eval.transport_glue st id names size kit family la lt a side equiv base
      in
      st.depth <- st.depth - 1;
      value
  | _ -> fail "missing endpoint line"

let install t st transport names size family =
  let #(ok, _) =
    Glue.observe t st ~transport ~names ~size ~family ~stable:(fun () -> true)
  in
  require ok "missing guarded opening"

let measure st fuel depth f =
  st.Term.fuel <- fuel;
  st.depth <- depth;
  let outcome = try Ok (f ()) with Term.Resource_exhausted r -> Error r in
  (outcome, st.Term.fuel, st.depth)

let () =
  describe "EvalJIT Glue openings" @@ fun it ->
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
      install t st transport names size family;
      let generic () = ordinary st transport names size family base in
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
  it "should bound input discovery and evict the oldest of two openings"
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
      let t = Glue.create () and base = Term.VRigid (0, []) in
      let miss st size family =
        let start = (st.Term.fuel, st.depth) in
        (match Glue.run t st ~transport ~names ~size ~family ~base with
        | Null -> ()
        | This _ -> fail "unguarded transport");
        assert_eq ~expected:start (st.Term.fuel, st.depth)
      in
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
      st.Term.fuel <- 1000;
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
