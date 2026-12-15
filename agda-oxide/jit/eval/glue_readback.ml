(* Each observed branch closes over the current point and four parameters.
   The application after readback remains live. Never retain its result or
   a strong reference to the path's operand graph. *)
type version = {
  level : int;
  projection : int;
  branch : Term.term;
  inputs : Term.value Weak.t;
  body : Term.term;
  headroom : int;
  ticks : int;
}

type t = {
  scope : Term.evaluation_scope;
  faces : Term.faces;
  globals : int;
  solved : int;
  metas : int;
  transp_proof : bool;
  level_universe : bool;
  omega_in_omega : bool;
  versions : version or_null array;
}

let create (st : Term.t) =
  {
    scope = st.scope;
    faces = st.faces;
    globals = st.global_count;
    solved = st.solved;
    metas = st.meta_count;
    transp_proof = st.transp_proof;
    level_universe = st.level_universe;
    omega_in_omega = st.omega_in_omega;
    versions = Array.make 4 Null;
  }

let eligible t (st : Term.t) =
  match st.evaluation with
  | Term.Families { mode = Term.Native; _ } ->
      t.scope == st.scope && t.solved = st.solved && t.metas = st.meta_count
      && t.globals = st.global_count
      && t.faces == st.faces
      && t.transp_proof = st.transp_proof
      && t.level_universe = st.level_universe
      && t.omega_in_omega = st.omega_in_omega
      && st.call_inference = Term.Unique
      && st.demand_depth = 0 && Eval.can_reuse_opening st
  | _ -> false

(* Bound both syntax trees, including the level annotations that quotation
   preserves on binders. Ordinary readback can be larger than the graph. *)
let max_nodes = 256

let rec count n = function
  | _ when n <= 0 -> 0
  | Term.Var _ | Term.Def _ | Term.Con _ | Term.Meta _ -> n - 1
  | Term.App (f, x) -> count (count (n - 1) f) x
  | Term.Proj (x, _, _) -> count (n - 1) x
  | Term.Lam ({ tactic = None; transport_levels; name; _ }, body)
    when String.length name <= 128 ->
      let rest =
        match transport_levels with
        | Term.Unknown_levels | Term.Closed_levels _ -> n - 1
        | Term.Open_levels (d, c) -> count (count (n - 1) d) c
      in
      count rest body
  | _ -> 0

let small body = count (max_nodes + 1) body > 0

let same inputs i value =
  match Weak.get inputs i with Some old -> old == value | None -> false

let erase = Term.VDef (Term.erased, [])

let ordinary st level env projected =
  let quoted = Eval.quote st level projected in
  #(Eval.apply st (Eval.eval st env quoted) erase, false)

let resume st env body = Eval.instantiate_body st env body erase

let read t (st : Term.t) level env projected (observe @ local) slot projection
    branch a b c d =
  let depth = st.depth in
  let start = st.fuel in
  match t.versions.(slot) with
  | This v
    when v.level = level && v.projection = projection && v.branch == branch
         && v.headroom <= st.max_depth - depth
         && v.ticks <= start && same v.inputs 0 a && same v.inputs 1 b
         && same v.inputs 2 c && same v.inputs 3 d ->
      Term.charge st v.ticks;
      #(resume st env v.body, true)
  | old ->
      let #(quoted, peak) = observe st level projected in
      let ticks = start - st.fuel in
      let valid = depth = st.depth && eligible t st in
      let result = Eval.apply st (Eval.eval st env quoted) erase in
      (match quoted with
      | Term.Lam (_, body)
        when valid && peak >= depth && peak <= st.max_depth && depth = st.depth
             && ticks > 0 && ticks <= 64 && eligible t st && small branch
             && small body ->
          let inputs =
            match old with Null -> Weak.create 4 | This v -> v.inputs
          in
          (* A partial replacement must never expose the old body with
             new inputs, even if an allocation in Weak.set fails. *)
          t.versions.(slot) <- Null;
          Weak.set inputs 0 (Some a);
          Weak.set inputs 1 (Some b);
          Weak.set inputs 2 (Some c);
          Weak.set inputs 3 (Some d);
          t.versions.(slot) <-
            This
              {
                level;
                projection;
                branch;
                inputs;
                body;
                headroom = peak - depth;
                ticks;
              }
      | _ -> ());
      #(result, false)

let apply t st ~level ~point ~env ~projected ~(observe @ local) =
  match projected with
  | Term.VLam
      ( _,
        {
          env = [ cell ];
          body =
            Term.Proj (Term.App (Term.Var 1, Term.Def proof), field, projection);
        } )
    when (field = 0 || field = 1)
         && proof = Term.erased && level > 0 && eligible t st -> (
      match Eval.peek_operand cell with
      | This (Term.VLam (_, { env = [ i; a; b; c; d ]; body = branch })) -> (
          match
            ( Eval.peek_operand i,
              Eval.peek_operand a,
              Eval.peek_operand b,
              Eval.peek_operand c,
              Eval.peek_operand d )
          with
          | This (Term.VRigid (k, [])), This a, This b, This c, This d
            when k = level - 1 ->
              let slot = (2 * Bool.to_int point) + field in
              read t st level env projected observe slot projection branch a b c
                d
          | _ -> ordinary st level env projected)
      | _ -> ordinary st level env projected)
  | _ -> ordinary st level env projected
