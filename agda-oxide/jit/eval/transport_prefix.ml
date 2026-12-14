(* An inspection compares the levels and families before the faces and
   bases. Repeated partial applications often rebuild the same closures
   around different bases. Specialize only the completed prefix. *)
type version = {
  level : int;
  headroom : int;
  ticks : int;
  captures : bool;
  left_level : Term.value;
  right_level : Term.value;
  left_family : Term.value;
  right_family : Term.value;
}

type bucket = { versions : version or_null array; mutable next : int }

type t = {
  scope : Term.evaluation_scope;
  solved : int;
  globals : int;
  faces : Term.faces;
  inference : Term.call_inference;
  flexible : Term.value or_null;
  demand_depth : int;
  transp_proof : bool;
  level_universe : bool;
  omega_in_omega : bool;
  buckets : bucket array;
}

let probes = 8
let level_groups = 2
let capacity = 2 * level_groups * probes
let max_ticks = 64

module Warmup = struct
  type t = int

  let required = 32
  let cold = 0
  let[@inline] ready n = n = required

  let[@inline] completed n ~ticks =
    if ready n then n
    else if ticks > 0 && ticks <= max_ticks then n + 1
    else cold
end

let create (st : Term.t) =
  {
    scope = st.scope;
    solved = st.solved;
    globals = st.global_count;
    faces = st.faces;
    inference = st.call_inference;
    flexible = st.scope.flexible_scrutinee;
    demand_depth = st.demand_depth;
    transp_proof = st.transp_proof;
    level_universe = st.level_universe;
    omega_in_omega = st.omega_in_omega;
    buckets =
      Array.init (2 * level_groups) (fun _ ->
          { versions = Array.make probes Null; next = 0 });
  }

let eligible t (st : Term.t) =
  match st.evaluation with
  | Term.Families { mode = Term.Native; _ } ->
      t.scope == st.scope && t.solved = st.solved
      && t.globals = st.global_count
      && t.faces == st.faces
      && t.inference == st.call_inference
      && t.flexible == st.scope.flexible_scrutinee
      && t.demand_depth = st.demand_depth
      && t.transp_proof = st.transp_proof
      && t.level_universe = st.level_universe
      && t.omega_in_omega = st.omega_in_omega
      && Eval.can_reuse_opening st
  | _ -> false

(* Inspect no captured graph. A rebuilt constant line can also have a
   fresh singleton environment containing exactly the original cell. *)
let[@zero_alloc] same x y =
  x == y
  ||
  match (x, y) with
  | Term.VLam (a, c), Term.VLam (b, d) ->
      a == b && c.body == d.body
      && (c.env == d.env
         || match (c.env, d.env) with [ x ], [ y ] -> x == y | _ -> false)
  | Term.VRigid (i, []), Term.VRigid (j, [])
  | Term.VDef (i, []), Term.VDef (j, []) ->
      i = j
  | _ -> false

(* Preserve the two reflexivity shortcuts as well as operand order. *)
let[@inline] same_alias a b x y = Bool.equal (a == b) (x == y)

let[@zero_alloc] rec find versions i level left_level right_level left_family
    right_family =
  if i < 0 then Null
  else
    match versions.(i) with
    | This p
      when p.level = level
           && same left_family p.left_family
           && same right_family p.right_family
           && same left_level p.left_level
           && same right_level p.right_level
           && same_alias left_family right_family p.left_family p.right_family
           && same_alias left_level right_level p.left_level p.right_level ->
        This p
    | _ ->
        find versions (i - 1) level left_level right_level left_family
          right_family

(* A failed capture comparison temporarily disables graph comparisons.
   Never publish across that transition or move a charge across the point
   at which they resume. *)
let same_phase fuel threshold ticks active =
  if active then fuel <= threshold else fuel - ticks > threshold

let lambda = function Term.VLam _ -> true | _ -> false

(* Variable lines and other families recur at adjacent binder levels.
   Route them separately before comparing any environments. These two
   bits affect eviction only. Every hit still checks the full key. *)
let variable = function
  | Term.VLam (_, { body = Term.Var _; _ }) -> true
  | _ -> false

let read t st ~level ~left_level ~right_level ~left_family ~right_family
    (ordinary @ local) =
  if not (lambda left_family && lambda right_family && eligible t st) then (
    ignore (ordinary () : int);
    false)
  else
    let has_variable = variable left_family || variable right_family in
    let group =
      (level land (level_groups - 1) * 2) + Bool.to_int has_variable
    in
    let b = t.buckets.(group) in
    match
      find b.versions (probes - 1) level left_level right_level left_family
        right_family
    with
    | This p
      when st.fuel >= p.ticks
           && st.max_depth - st.depth >= p.headroom
           && same_phase st.fuel st.scope.capture_after p.ticks p.captures ->
        Term.charge st p.ticks;
        true
    | This _ ->
        ignore (ordinary ());
        false
    | Null ->
        let start = st.fuel and depth = st.depth in
        let threshold = st.scope.capture_after in
        let captures = start <= threshold in
        let peak = ordinary () in
        let ticks = start - st.fuel in
        if
          peak >= depth && peak <= st.max_depth && st.depth = depth && ticks > 0
          && ticks <= max_ticks
          && st.scope.capture_after = threshold
          && same_phase start threshold ticks captures
          && eligible t st
        then (
          b.versions.(b.next) <-
            This
              {
                level;
                headroom = peak - depth;
                ticks;
                captures;
                left_level;
                right_level;
                left_family;
                right_family;
              };
          b.next <- (b.next + 1) mod probes);
        false
