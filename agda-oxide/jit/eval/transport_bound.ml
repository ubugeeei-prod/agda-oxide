(* A private live bound walk does not consult its local seen table for the
   first 256 visits. The root lambda and its first live child therefore
   contribute no identity or hash to that table. Below those two nodes
   require the original values, including the sharing between siblings. *)
type frame = {
  code : Term.term Weak.t;
  selective : bool;
  mask : int;
  suffix : int; (* First live shared suffix, or -1 without a cut. *)
  values : Term.value Weak.t;
}

type leading =
  | Exact
  | Point of int
  | Closure of frame
  | Applied of int * Term.value Weak.t

type plan = {
  solved : int;
  metas : int;
  demand_depth : int;
  root : frame;
  leading : leading;
  bound : int;
  ticks : int;
  headroom : int;
}

type t = {
  scope : Term.evaluation_scope;
  entry : int;
  globals : int;
  level_universe : bool;
  transp_proof : bool;
  omega_in_omega : bool;
  mutable plans : plan or_null array;
}

let ways = 12
let buckets = 8
let capacity = ways * buckets
let max_slots = 16
let min_ticks = 256

let create (st : Term.t) =
  {
    scope = st.scope;
    entry = st.scope.opening_at;
    globals = st.global_count;
    level_universe = st.level_universe;
    transp_proof = st.transp_proof;
    omega_in_omega = st.omega_in_omega;
    plans = [||];
  }

let eligible t (st : Term.t) =
  match st.evaluation with
  | Term.Families { mode = Term.Native; _ } ->
      t.entry >= 0 && t.scope == st.scope
      && t.entry = st.scope.opening_at
      && t.entry = st.scope.bounds_at
      && st.solved > t.entry && st.solution_trail = None
      && t.globals = st.global_count
      && t.level_universe = st.level_universe
      && t.transp_proof = st.transp_proof
      && t.omega_in_omega = st.omega_in_omega
      && st.call_inference = Term.Unique
      && st.operand_capture = None
      && (not st.scope.reading_line)
      && not (Eval.rewriting_active st)
  | _ -> false

let selective (b : Term.binder) =
  b.tactic = None
  && match b.transport_levels with Term.Open_levels _ -> false | _ -> true

let same keys i value =
  match Weak.get keys i with None -> false | Some key -> key == value

let bucket code = ways * (Hashtbl.hash code land (buckets - 1))

let rec arguments values i = function
  | [] -> i = Weak.length values
  | Term.EApp op :: tail when i < Weak.length values -> (
      match Eval.peek_operand op with
      | Null -> false
      | This v -> same values i v && arguments values (i + 1) tail)
  | _ -> false

(* A rebuilt leading wrapper consumes the same second visit. Require
   identity below it and for every later capture. A later capture's
   first visit may already use the private table. *)
let rec matches frame leading binder (c : Term.closure) =
  selective binder = frame.selective
  && same frame.code 0 c.body
  && slots frame leading frame.mask 0 c.env

and slots frame leading mask i env =
  let values = frame.values in
  if mask = 0 then true
  else if i = Weak.length values then mask = -1 && env = []
  else
    match env with
    | [] -> false
    | cell :: tail -> (
        let rest = mask asr 1 in
        if mask land 1 = 0 then slots frame leading rest (i + 1) tail
        else
          match Eval.peek_operand cell with
          | Null -> false
          | This value ->
              (same values i value
              ||
              match (leading, value) with
              | Point level, Term.VRigid (k, []) -> level = k
              | Closure inner, Term.VLam (b, c) -> matches inner Exact b c
              | Applied (id, args), Term.VDef (h, spine) ->
                  h = id && arguments args 0 spine
              | _ -> false)
              (* Copying just the list spine preserves the values but
                 can change the number of visits in the ordinary walk. *)
              &&
              if rest <> 0 && Eval.Identity_environment.is_shared env then
                i = frame.suffix
              else i <> frame.suffix && slots frame Exact rest (i + 1) tail)

let run t (st : Term.t) family =
  match family with
  | Term.VLam (binder, c) when Array.length t.plans <> 0 && eligible t st ->
      let start = bucket c.body in
      let rec find i =
        if i = start + ways then Null
        else
          match t.plans.(i) with
          | Null -> Null
          | This p ->
              if
                p.solved = st.solved && p.metas = st.meta_count
                && p.demand_depth = st.demand_depth
                && p.ticks <= st.fuel
                && p.headroom <= st.max_depth - st.depth
                && matches p.root p.leading binder c
              then (
                Term.charge st p.ticks;
                This p.bound)
              else find (i + 1)
      in
      find start
  | _ -> Null

let save keys i op =
  match Eval.peek_operand op with
  | Null -> raise Exit
  | This v ->
      Weak.set keys i (Some v);
      v

let length xs =
  if List.compare_length_with xs max_slots > 0 then raise Exit;
  List.length xs

let frame binder (c : Term.closure) =
  let selective = selective binder in
  let mask = if selective then Eval.closure_slots c.body else -1 in
  let n = length c.env in
  if mask = 0 || (mask <> -1 && mask lsr n <> 0) then raise Exit;
  let code = Weak.create 1 and values = Weak.create n in
  Weak.set code 0 (Some c.body);
  let rec capture first i mask env =
    match (mask, env) with
    | 0, _ | _, [] -> #(first, -1)
    | _, _ :: tail when mask land 1 = 0 ->
        capture first (i + 1) (mask asr 1) tail
    | _, op :: tail ->
        let value = save values i op in
        let first = match first with Null -> This value | This _ -> first in
        if mask <> 1 && Eval.Identity_environment.is_shared env then #(first, i)
        else capture first (i + 1) (mask asr 1) tail
  in
  let #(first, suffix) = capture Null 0 mask c.env in
  #({ code; selective; mask; suffix; values }, first)

let specialize = function
  | This (Term.VRigid (k, [])) -> Point k
  | This (Term.VLam (b, c)) -> (
      try
        let #(inner, _) = frame b c in
        Closure inner
      with Exit -> Exact)
  | This (Term.VDef (id, (_ :: _ :: _ :: _ as spine))) -> (
      (* The evaluator's special natural addition force has two arguments. *)
      try
        let values = Weak.create (length spine) in
        List.iteri
          (fun i -> function
            | Term.EApp op -> ignore (save values i op)
            | Term.EProj _ -> raise Exit)
          spine;
        Applied (id, values)
      with Exit -> Exact)
  | _ -> Exact

let install t (st : Term.t) binder (c : Term.closure) bound ticks headroom =
  try
    let #(root, first) = frame binder c in
    let leading = specialize first in
    let plan =
      This
        {
          root;
          leading;
          bound;
          ticks;
          headroom;
          solved = st.solved;
          metas = st.meta_count;
          demand_depth = st.demand_depth;
        }
    in
    if Array.length t.plans = 0 then t.plans <- Array.make capacity Null;
    let start = bucket c.body in
    Array.blit t.plans start t.plans (start + 1) (ways - 1);
    t.plans.(start) <- plan
  with Exit -> ()

let observe t (st : Term.t) family ~(walk @ local) =
  let depth = st.depth
  and start = st.fuel
  and solved = st.solved
  and demand = st.demand_depth
  and metas = st.meta_count in
  let active = eligible t st in
  let #(bound, peak) = walk () in
  let ticks = start - st.fuel in
  (match family with
  | Term.VLam (binder, c)
    when active && ticks >= min_ticks && bound >= 0 && depth = st.depth
         && peak >= depth && peak <= st.max_depth && solved = st.solved
         && metas = st.meta_count && demand = st.demand_depth && eligible t st
    ->
      install t st binder c bound ticks (peak - depth)
  | _ -> ());
  bound
