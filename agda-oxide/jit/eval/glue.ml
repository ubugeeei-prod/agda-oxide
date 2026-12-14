(* An activation owns two completed openings. The retained environment is
   evidence for the guard. The residual program names its inputs by slot. *)
type plan = {
  scope : Term.evaluation_scope;
  solved : int;
  faces : Term.faces;
  transp_proof : bool;
  demand_depth : int;
  level_universe : bool;
  depth : int;
  cost : int;
  id : int;
  primitive : Term.definition;
  names : Term.kan_names;
  size : int;
  source : Term.closure;
  kit : Term.glue_names;
  left : Term.term;
  right : Term.term;
  arguments : int list;
  level : int;
  type_ : int;
}

type t = { mutable last : plan or_null; mutable previous : plan or_null }

let create () = { last = Null; previous = Null }

let clear t =
  t.last <- Null;
  t.previous <- Null

let max_slots = 16
let max_nodes = 48

let eligible st =
  match st.Term.evaluation with
  | Term.Families { mode = Term.Native; _ } ->
      st.call_inference = Term.Unique && Eval.can_reuse_opening st
  | _ -> false

(* Bound a subsequent comparison by checking the recorded side once. Exclude
   the binary application whose cost depends on physical operand sharing. *)
let rec budget n term =
  if n <= 0 then -1
  else
    match term with
    | Term.Var _ | Term.Def _ -> n - 1
    | Term.Proj (x, _, _) | Term.Lam (_, (Term.Var _ as x)) -> budget (n - 1) x
    | Term.App (Term.App (Term.Def _, Term.App _), _) -> -1
    | Term.App (f, x) -> budget (budget (n - 1) f) x
    | _ -> -1

let rec same_body a b =
  a == b
  ||
  match (a, b) with
  | Term.Var i, Term.Var j | Term.Def i, Term.Def j -> i = j
  | Term.Proj (x, i, p), Term.Proj (y, j, q) -> i = j && p = q && same_body x y
  | Term.Lam (p, x), Term.Lam (q, y) -> p == q && same_body x y
  | Term.App (f, x), Term.App (g, y) -> same_body f g && same_body x y
  | _ -> false

let rec same_cells a b =
  a == b
  ||
  match (a, b) with
  | x :: xs, y :: ys -> x == y && same_cells xs ys
  | _ -> false

(* Only inspect literal endpoints. General endpoint recognition can force
   another reduction, which would need a separate observation. *)
let endpoints st size face =
  let point = function Term.VRigid (k, []) -> k = size | _ -> false in
  let negative = function
    | Term.VDef (_, [ _ ]) as value -> (
        match Eval.interval_view st value with
        | Eval.Interval_complement x -> point x
        | _ -> false)
    | _ -> false
  in
  match Eval.interval_view st face with
  | Eval.Interval_join (x, y) ->
      (point x && negative y) || (point y && negative x)
  | _ -> false

(* Match cells by identity. Searching a capture list must never demand an
   unrelated operand. *)
let rec slot cell i = function
  | [] -> raise Exit
  | x :: xs -> if x == cell then i else slot cell (i + 1) xs

let prepare st id names size family source cost line =
  if id < 0 || id >= st.Term.global_count then raise Exit;
  let primitive = st.globals.(id).definition in
  (match primitive with
  | Term.Primitive (Term.Kan (Term.Transport, system))
    when system = names && not st.globals.(id).sealed ->
      ()
  | _ -> raise Exit);
  match line with
  | Term.VDef
      ( head,
        [
          Term.EApp equiv;
          Term.EApp _;
          Term.EApp face;
          Term.EApp a;
          Term.EApp _;
          Term.EApp la;
        ] )
    when head >= 0
         && head < st.Term.global_count
         && List.compare_length_with source.Term.env max_slots <= 0 -> (
      match st.globals.(head).definition with
      | Term.Primitive (Term.Kan (Term.Glue_type kit, other))
        when other = names && endpoints st size (Eval.force_operand st face)
        -> (
          match Eval.glue_image_field st kit.equiv_fun with
          | Term.Field_call _ -> (
              let equiv = Eval.force_operand st equiv in
              match Eval.glue_branches st names size family kit.snd equiv with
              | #(This left, This right, inputs)
                when budget max_nodes source.body >= 0 ->
                  let index x = slot x 0 source.env in
                  let captured x =
                    ignore (slot x 0 inputs);
                    index x
                  in
                  let level = captured la and type_ = captured a in
                  let arguments = List.map index inputs in
                  {
                    scope = st.scope;
                    solved = st.solved;
                    faces = st.faces;
                    transp_proof = st.transp_proof;
                    demand_depth = st.demand_depth;
                    level_universe = st.level_universe;
                    depth = st.depth;
                    cost;
                    id;
                    primitive;
                    names;
                    size;
                    source;
                    kit;
                    left;
                    right;
                    arguments;
                    level;
                    type_;
                  }
              | _ -> raise Exit)
          | _ -> raise Exit)
      | _ -> raise Exit)
  | _ -> raise Exit

let observe t st ~transport ~names ~size ~family ~(stable @ local) =
  let start = st.Term.fuel in
  let line = Eval.force st (Eval.apply st family (Term.VRigid (size, []))) in
  let cost = start - st.fuel in
  let installed =
    match family with
    | Term.VLam (_, source) when cost > 0 && stable () && eligible st -> (
        match prepare st transport names size family source cost line with
        | plan ->
            t.previous <- t.last;
            t.last <- This plan;
            true
        | exception Exit -> false)
    | _ -> false
  in
  #(installed, line)

(* Rebuild only the selected bindings. Each occurrence owns a fresh list,
   constant closures, endpoints and application spines. A failure after the
   charge belongs to this call and must never restart the opening. *)
let resume st p env base field projection =
  let read = Eval.read_cell st env in
  let kit = p.kit in
  Term.charge st p.cost;
  Term.enter st;
  let zero = Term.VDef (p.names.endpoints.zero, []) in
  let one = Term.VDef (p.names.endpoints.one, []) in
  let erased = Term.VDef (Term.erased, []) in
  let inputs = List.map (Term.lookup env) p.arguments in
  let select body point =
    Eval.glue_select st kit.snd inputs body point erased
  in
  let levels = Eval.constant_line (read p.level) in
  let types = Eval.constant_line (read p.type_) in
  let image = Eval.glue_forward st field projection base (select p.left zero) in
  let moved = Eval.apply_global st p.id [ levels; types; zero; image ] in
  let result = Eval.glue_centre st kit moved (select p.right one) in
  st.depth <- st.depth - 1;
  result

let try_plan opt st ~transport ~names ~size ~family ~base =
  match (opt, family) with
  | This p, Term.VLam (_, c)
    when p.scope == st.Term.scope && p.solved = st.solved && eligible st
         && p.size = size && p.id = transport && p.names = names
         && transport < st.global_count
         && st.globals.(transport).definition == p.primitive
         && (not st.globals.(transport).sealed)
         && p.faces == st.faces
         && p.transp_proof = st.transp_proof
         && p.demand_depth = st.demand_depth
         && p.level_universe = st.level_universe
         && st.depth <= p.depth && st.fuel >= p.cost
         && same_cells p.source.env c.env
         && same_body p.source.body c.body -> (
      match Eval.glue_image_field st p.kit.equiv_fun with
      | Term.Field_call f -> This (resume st p c.env base f.field f.projection)
      | _ -> Null)
  | _ -> Null

let run t st ~transport ~names ~size ~family ~base =
  match try_plan t.last st ~transport ~names ~size ~family ~base with
  | This _ as value -> value
  | Null -> try_plan t.previous st ~transport ~names ~size ~family ~base
