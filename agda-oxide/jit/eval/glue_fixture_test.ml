let require, fail, assert_eq = Test.(require, fail, assert_eq)

module Glue = Eval_jit.Glue

let cell operand_raw = { Term.operand_raw }
let binder = Term.explicit "i"
let lam body = Term.Lam (binder, body)
let app id args = List.fold_left (fun f x -> Term.App (f, x)) (Term.Def id) args
let point = Term.Var 0

(* Both endpoints mark the current base. The identity and the line are
   separate live calls. The line's two constant inputs also occur in the
   outer environment, which lets the plan address them by slot. *)
let fixture ?endpoints:recipe ?(applied_record = true) () =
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
  let kit =
    {
      Term.equiv_fun;
      fst;
      snd;
      proof = fst;
      centre = fst;
      uniform_paths = Some snd;
    }
  in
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
  let args, left, right, body =
    match recipe with
    | None ->
        ( [ cell (Term.VDef (Term.level_type, [])); cell (Term.VRigid (1, [])) ],
          branch mark point,
          branch point mark,
          Term.App (Term.Var 1, Term.App (Term.Var 2, point)) )
    | Some recipe ->
        let record =
          add "Family" (Term.Datatype { pair_info with parameters = 1 })
        in
        let level = cell (Term.VRigid (1, [])) in
        let ty =
          if applied_record then cell (Term.VDef (record, [ Term.EApp level ]))
          else cell (Term.VDef (Term.level_type, []))
        in
        let eq, right = recipe st add pair in
        (* Read the record and equivalence explicitly. Both must be
         witnessed by the caller's fresh-variable bound. *)
        let read i arg = Term.App (lam (Term.Var (i + 1)), Term.Var arg) in
        ( [ ty; level; eq ],
          lam (pair (Term.Var 2) (Term.Var 4)),
          lam right,
          Term.App (read 1 5, Term.App (read 2 3, point)) )
  in
  let system = app union [ level; neg; point; lam ty; left; right ] in
  let project = lam (Term.Proj (Term.App (Term.Var 1, point), 1, snd)) in
  let equiv = Term.App (lam project, system) in
  let line =
    Eval.eval st args
      (lam (app glue [ Term.Var 2; level; Term.Var 1; face; lam ty; equiv ]))
  in
  let identity = Eval.eval st [] (lam point) in
  let family =
    Term.VLam (binder, { env = cell identity :: cell line :: args; body })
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

let measure (st : Term.t) fuel depth f =
  st.fuel <- fuel;
  st.depth <- depth;
  let outcome = try Ok (f ()) with Term.Resource_exhausted r -> Error r in
  (outcome, st.fuel, st.depth)

let check_hit t st transport names size family =
  let base = Term.VRigid (3, []) in
  let expected =
    measure st 128 0 (fun () -> ordinary st transport names size family base)
  in
  let actual =
    measure st 128 0 (fun () ->
        match Glue.run t st ~transport ~names ~size ~family ~base with
        | This value -> value
        | Null -> fail "missing selective guard hit")
  in
  assert_eq ~expected actual

let check_miss t (st : Term.t) transport names size family =
  let start = (st.fuel, st.depth) in
  (match
     Glue.run t st ~transport ~names ~size ~family ~base:Term.zero_level
   with
  | Null -> ()
  | This _ -> fail "unguarded transport");
  assert_eq ~expected:start (st.fuel, st.depth)

(* The path consumes a full captured telescope and then three more
   arguments. Select each surplus position in turn for the differential. *)
let opening ?(n = 3) ?(result = 2) () =
  let st, _, _, _, family = fixture () in
  let identity, line =
    match family with
    | Term.VLam (_, { env = fn :: line :: _; _ }) -> (fn, line)
    | _ -> assert false
  in
  let add name definition =
    Term.add_global st ~name ~type_:(Term.Def Term.level_type)
      ~type_value:Term.set_zero definition
  in
  let elim = add "apply" (Term.Primitive Term.Path_apply) in
  st.faces <- { st.faces with path_elim = elim; path = add "PathP" Term.Axiom };
  let rec bind n b = if n = 0 then b else bind (n - 1) (Term.Bind b) in
  let tree = bind n (Term.Body (lam (lam (lam (Term.Var result))))) in
  let f = { Term.tree = Some tree; builtin = None; constant = None } in
  let id = add "path" (Term.Function f) in
  let rec vars head i last =
    if i < last then head else vars (Term.App (head, Term.Var i)) (i - 1) last
  in
  let meta slot =
    let m = Term.fresh_meta st in
    let rec wrap i t = if i = 0 then t else wrap (i - 1) (lam t) in
    st.metas.(m).solution <-
      Some (Eval.eval st [] (wrap (n + 1) (Term.Var slot)));
    (m, vars (Term.Meta m) n 0)
  in
  let m, x = meta (if result = 2 then 2 else 0) in
  let _, y = meta (if result = 1 then 2 else 0) in
  let path =
    Term.App (Term.App (Term.App (vars (Term.Def id) n 1, x), y), Term.Var 2)
  in
  let arg = Term.Var 2 in
  let body =
    Term.App (Term.Var 1, app elim [ arg; lam arg; arg; arg; path; Term.Var 0 ])
  in
  let env = identity :: List.init (n - 1) (fun _ -> line) in
  let left = { Term.body; env } and fresh = Term.VRigid (9, []) in
  let right = Eval.instantiate st left fresh in
  st.scope.opening_at <- st.solved;
  (st, left, right, fresh, m, f)

let direct_right (st : Term.t) opened ?(slot = 2) ?(base = Term.Var 1) () =
  let glue, names =
    match opened with
    | Term.VDef (id, _) -> (
        match st.globals.(id).definition with
        | Term.Primitive (Term.Kan (Term.Glue_type _, names)) -> (id, names)
        | _ -> assert false)
    | _ -> assert false
  in
  let level = Term.Var slot in
  let face = app names.endpoints.max [ app names.negation [ point ]; point ] in
  let body =
    app glue [ level; level; base; face; lam (Term.Var 2); lam (Term.Var 1) ]
  in
  let env = List.init slot (fun i -> cell (Term.VRigid (23 + i, []))) in
  ({ Term.body; env }, glue, names)
