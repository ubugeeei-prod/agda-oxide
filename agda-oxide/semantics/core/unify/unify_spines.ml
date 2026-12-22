(* Recognize closed successors of infinity without solving an open size. *)
let rec infinite_size st id spine =
  Term.tick st;
  match spine with
  | [] -> id >= 0 && id = st.Term.size_inf
  | [ Term.EApp arg ] when id >= 0 && id = st.size_suc -> (
      match Eval.force st (Eval.force_operand st arg) with
      | Term.VDef (id, spine) -> infinite_size st id spine
      | _ -> false)
  | _ -> false

type lambda_read = {
  cost : int;
  mutable holds : int;
  left_binder : Term.binder;
  left_closure : Term.closure;
  right_binder : Term.binder;
  right_closure : Term.closure;
  level_at : int;
  depth_at : int;
  stack_bound : int;
}

exception Replay_required

(* Optional inspections can stop as soon as a branch depends on the mode. *)
type comparison =
  | Read
  | Solve
  | Inspect of {
      mutable replay : bool;
      stop_at : int;
      mutable spine_delay : int;
      mutable spine_shift : int;
      mutable after : int;
      mutable lambdas : lambda_read or_null array;
      mutable calls : Term.transport_read list;
      mutable weakened : Unify_weakening.read or_null;
    }

let[@inline] inspect_with ~stop_on_replay st @ local =
  if st.Term.operand_capture = None && not (Eval.rewriting_active st) then
    exclave_
    Inspect
      {
        replay = false;
        stop_at = (if stop_on_replay then max 0 (st.fuel - 16384) else -1);
        spine_delay = 0;
        spine_shift = 0;
        after = st.fuel - 4096;
        lambdas = [||];
        calls = [];
        weakened = Null;
      }
  else Read

let[@inline] inspect st @ local = exclave_ inspect_with ~stop_on_replay:false st

let[@inline] can_solve (mode @ local) =
  match mode with
  | Read -> false
  | Solve -> true
  | Inspect probe ->
      if probe.stop_at >= 0 then raise Replay_required;
      probe.replay <- true;
      false

type retention = Transient | Captured | Compared

type graph_pair =
  | Captures of Term.closure @@ global * Term.closure @@ global
  | Spines of Term.spine @@ global * Term.spine @@ global
  | Equations of
      Term.value @@ global
      * Term.value @@ global
      * Term.value @@ global
      * Term.value @@ global

(* Compare independently built copies before opening identical lambdas.
   Only direct conversion may use solutions. Saved comparisons require
   solution-independent evidence. Local limits defer to conversion. *)
let matching_graph st ~project budget (pair @ local) =
  let scope = st.Term.scope in
  let retain =
    match pair with
    | Captures _ -> Captured
    | Spines _ -> Transient
    | Equations _ -> Compared
  in
  let start = st.fuel in
  let step () =
    if start - st.fuel >= budget then false
    else (
      Term.tick st;
      true)
  in
  (* Every successful use of a solution also marks all enclosing
     comparisons. This includes hits on previously solved pairs. *)
  let reads = ref 0 in
  let dependent equal =
    if equal then incr reads;
    equal
  in
  let after_solve () = project && Unify_bodies.can_compare_copies st in
  let rec known a b = function
    | [] -> false
    | Term.Stable_capture (x, y) :: rest -> (a == x && b == y) || known a b rest
    | Term.Solved_capture (x, y, solved, epoch) :: rest ->
        a == x && b == y && solved = st.solved && epoch = st.retractions
        && dependent (after_solve ())
        || known a b rest
  in
  let rec same depth a b =
    a == b
    || depth > 0 && step ()
       &&
       match (a, b) with
       | Term.VRigid (i, []), Term.VRigid (j, [])
       | Term.VDef (i, []), Term.VDef (j, []) ->
           i = j
       | Term.VLit i, Term.VLit j -> (
           i == j
           || retain = Compared
              &&
              match (i, j) with Term.Nat x, Term.Nat y -> x = y | _ -> false)
       | Term.VFlex (id, args), Term.VRigid (level, [])
       | Term.VRigid (level, []), Term.VFlex (id, args) ->
           project && dependent (Unify_bodies.selects st step id args level)
       | _
         when retain = Transient
              || (start - st.fuel < 96 && Array.length scope.Term.captures = 0)
         ->
           node (depth - 1) a b
       | _ ->
           if Array.length scope.captures = 0 then
             scope.captures <- Array.make 2048 [];
           (* A short structural hash selects the bucket; both identities
              still determine a hit. *)
           let slot = Hashtbl.hash_param 32 32 a land 2047 in
           known a b scope.captures.(slot)
           ||
           let before = st.fuel in
           let count = !reads in
           let equal = node (depth - 1) a b in
           (if equal && before - st.fuel >= 8 then
              let dependent = count <> !reads in
              if (not dependent) || after_solve () then
                Unify_bodies.remember st ~dependent slot a b);
           equal
  and node depth a b =
    match (a, b) with
    | Term.VRigid (i, s), Term.VRigid (j, t)
    | Term.VDef (i, s), Term.VDef (j, t)
    | Term.VField_transport (i, s), Term.VField_transport (j, t) ->
        i = j && spine depth s t
    | Term.VFlex (i, s), Term.VFlex (j, t) ->
        (i = j
        || after_solve ()
           && dependent
                (Unify_bodies.forwards st step i s j
                || Unify_bodies.forwards st step j t i))
        && spine depth s t
    | Term.VCall (i, s, x), Term.VCall (j, t, y) ->
        i = j && spine depth s t && same depth x y
    (* The reduct cache belongs to the evaluator. A deferred application
       is determined by its completed function and original arguments.
       Only equation keys pay for this walk. In captures, failed pairs
       would repeat it at every enclosing comparison. *)
    | Term.VPending p, Term.VPending q when retain = Compared ->
        p.callee = q.callee && p.callee >= 0
        && p.callee < scope.completed_globals
        && spine depth p.arguments q.arguments
    | Term.VBlocked (i, s, k), Term.VBlocked (j, t, l) ->
        k = l && i = j && spine depth s t
    | Term.VCon (i, xs), Term.VCon (j, ys) -> i = j && values depth xs ys
    | Term.VLam (p, c), Term.VLam (q, d) -> p == q && closure depth c d
    | Term.VPi (p, x, c), Term.VPi (q, y, d) ->
        p == q && same depth x y && closure depth c d
    | Term.VSort (Term.VUniverse x), Term.VSort (Term.VUniverse y) ->
        same depth x y
    | Term.VLevel (i, xs), Term.VLevel (j, ys) -> i = j && levels depth xs ys
    | _ -> false
  and levels depth xs ys =
    xs == ys
    ||
    match (xs, ys) with
    | (x, i) :: xs, (y, j) :: ys ->
        i = j && step () && same depth x y && levels depth xs ys
    | _ -> false
  and values depth xs ys =
    xs == ys
    ||
    match (xs, ys) with
    | x :: xs, y :: ys ->
        step ()
        && same depth (Eval.force_operand st x) (Eval.force_operand st y)
        && values depth xs ys
    | _ -> false
  and spine depth xs ys =
    xs == ys
    ||
    match (xs, ys) with
    | Term.EApp x :: xs, Term.EApp y :: ys ->
        let x = Eval.force_operand st x in
        let y = Eval.force_operand st y in
        step () && same depth x y && spine depth xs ys
    | Term.EProj (i, j) :: xs, Term.EProj (k, l) :: ys ->
        i = k && j = l && step () && spine depth xs ys
    | _ -> false
  and closure depth (c : Term.closure) d =
    Unify_bodies.same_body st ~project ~depth
      ~remaining:(budget - (start - st.fuel))
      c.Term.body d.Term.body
    && values depth c.env d.env
  in

  let depth = min 256 (st.max_depth - st.depth) in
  match pair with
  | Captures (left, right) -> closure depth left right
  | Spines (left, right) -> spine depth left right
  | Equations (a, b, x, y) -> same depth a x && same depth b y

let matching_equations st budget left right x y =
  matching_graph st ~project:false budget
    (stack_ Equations (left, right, x, y)) [@nontail]

let matching_captures st budget left right =
  matching_graph st ~project:false budget
    (stack_ Captures (left, right)) [@nontail]

(* Exact agreement of the unforced arguments proves reflexivity without
   walking the clauses for polarity. Keep this probe below the threshold
   for retaining pairs. A difference still needs ordinary comparison,
   including the special treatment of erased arguments. *)
let matching_spines st left right =
  st.Term.call_inference = Term.Unique
  && st.operand_capture = None
  && (not (Eval.rewriting_active st))
  && (matching_graph st ~project:false 64
        (stack_ Spines (left, right)) [@nontail])

(* Failed spine tests cost up to 64 ticks. During one read-only inspection
   space further tests by both the last miss cost and the run of misses.
   Always sample again within 256 candidates. A hit restores full sampling.
   A bypass runs ordinary polarity and argument comparison. *)
let probe_spines st (mode @ local) left right =
  match mode with
  | Read | Solve -> matching_spines st left right
  | Inspect p when p.spine_delay > 0 ->
      p.spine_delay <- p.spine_delay - 1;
      false
  | Inspect p ->
      let before = st.Term.fuel in
      if matching_spines st left right then (
        p.spine_shift <- 0;
        true)
      else
        let cost = before - st.fuel in
        if cost > 0 then (
          p.spine_delay <- min 255 (cost lsl p.spine_shift);
          p.spine_shift <- min 5 (p.spine_shift + 1));
        false

let same_captures st left right =
  let start = st.Term.fuel in
  let project = Unify_bodies.can_project st in
  let equal =
    matching_graph st ~project 65_536 (stack_ Captures (left, right)) [@nontail]
  in
  if not equal then Unify_bodies.delay st ~start;
  equal

(* A completed lambda inspection is evidence for this ordered pair only.
   Require the same code and exact captured graphs at this binder level.
   Keep the relative depth needed by each completed visit.
   The enclosing inspection keeps any replay request, including one from a
   child of a failed comparison. No entry crosses into a solving walk. *)
let lambda_buckets = 32
let lambda_ways = 4
let costly_read = 262_144
let max_holds = 64

let lambda_slot (left : Term.closure) =
  let bucket = Hashtbl.hash_param 16 48 left land (lambda_buckets - 1) in
  bucket * lambda_ways

(* The binder level fixes the interpretation of the captures. A deeper
   read in unique or lossy inference needs room for the previous walk,
   including reused children, plus the bounded capture probes. Keep
   marked inference on the original same-or-shallower rule. *)
let room_for_read st p =
  st.Term.depth <= p.depth_at
  || (st.call_inference = Term.Unique || st.call_inference = Term.Lossy)
     && p.stack_bound <= st.max_depth - st.depth - 256

let seen_lambda st table level a (l : Term.closure) b (r : Term.closure) =
  let slot = lambda_slot l in
  let rec find i =
    if i = lambda_ways then false
    else
      match table.(slot + i) with
      | Null -> false
      | This p
        when p.level_at = level && room_for_read st p && a == p.left_binder
             && b == p.right_binder
             && l.Term.body == p.left_closure.body
             && r.Term.body == p.right_closure.body
             && (l == p.left_closure
                || matching_captures st 512 l p.left_closure)
             && (r == p.right_closure
                || matching_captures st 512 r p.right_closure) ->
          if st.depth > p.depth_at then
            st.scope.depth_bound <-
              max st.scope.depth_bound (st.depth + p.stack_bound);
          true
      | This _ -> find (i + 1)
  in
  find 0

(* Keep the most expensive completed body at the front for at most
   [max_holds] cheaper insertions. The other slots keep rotating. Once
   displaced, a protected entry ages out normally. Hits never renew it. *)
let save_lambda st table level a l b r cost =
  let slot = lambda_slot l in
  let keep =
    match table.(slot) with
    | This p when p.cost >= costly_read && p.cost > cost && p.holds < max_holds
      ->
        p.holds <- p.holds + 1;
        1
    | _ -> 0
  in
  let first = slot + keep in
  Array.blit table first table (first + 1) (lambda_ways - 1 - keep);
  table.(first) <-
    This
      {
        cost;
        holds = 0;
        left_binder = a;
        left_closure = l;
        right_binder = b;
        right_closure = r;
        level_at = level;
        depth_at = st.Term.depth;
        stack_bound = max 255 (st.scope.depth_bound - st.depth);
      }

let applied_type st entry spine =
  Eval.Application.applied_type Eval.engine st entry.Term.type_value spine

type convert =
  Term.t -> comparison @ local -> int -> Term.value -> Term.value -> unit

type engine = {
  unify : convert @@ portable;
  same : Term.t -> int -> Term.value -> Term.value -> bool @@ portable;
  postpone : convert @@ portable;
  unify_spine :
    Term.t -> comparison @ local -> int -> Term.spine -> Term.spine -> unit
  @@ portable;
  same_spine : Term.t -> int -> Term.spine -> Term.spine -> bool @@ portable;
  unify_call_spines : Term.t -> int -> int -> Term.spine -> Term.spine -> unit
  @@ portable;
  unify_stuck_spines :
    Term.t ->
    comparison @ local ->
    int ->
    int ->
    Term.spine ->
    Term.spine ->
    unit
  @@ portable;
  compare_partial_spine :
    Term.t -> comparison @ local -> int -> Term.spine -> Term.spine -> bool
  @@ portable;
  unify_argument : convert @@ portable;
  unify_values :
    Term.t ->
    comparison @ local ->
    int ->
    Term.operand list ->
    Term.operand list ->
    unit
  @@ portable;
}

let path_application st id =
  match (Term.global st id).Term.definition with
  | Term.Primitive Term.Path_apply -> true
  | _ -> false

let checked_absurd st id =
  id >= 0
  &&
  match Term.global st id with
  | {
   Term.absurd_lambda = true;
   Term.sealed = false;
   Term.definition =
     Term.Function
       { Term.tree = Some _; Term.builtin = None; Term.constant = None };
   _;
  } ->
      true
  | _ -> false

(* After inversion has had its chance, congruence of two blocked calls
   only reads the arguments. A flexible head opposite a rigid variable
   or a permanently stuck call cannot pass that read. Look for a witness
   near the end without opening either argument or comparing dependent
   types out of order. The caller still postpones the entire equation. *)
let blocked_read st left right =
  let different input other =
    match input with
    | Term.VFlex (m, _) ->
        (match other with
        | Term.VRigid _ -> true
        | Term.VBlocked (_, _, blocker) -> blocker = Term.rigid
        | _ -> false)
        && ((not (Term.meta_solved st m))
           ||
           match st.scope.flexible_scrutinee with
           | This arg -> input == arg
           | Null -> false)
    | _ -> false
  in
  let rec check remaining left right =
    if remaining = 0 then false
    else
      match (left, right) with
      | Term.EApp x :: xs, Term.EApp y :: ys ->
          let x = Eval.force_operand st x in
          let y = Eval.force_operand st y in
          Term.tick st;
          different x y || different y x || check (remaining - 1) xs ys
      | _ -> false
  in
  Eval.can_reuse_opening st && check 8 left right

(* A lifted alias can pass its parameters on to a projection. A call
   under the lambda must forward captures in de Bruijn order, starting
   at slot one. The inner helper only supplies parameters to a field.
   Require the exact number of plain binders in both current trees. *)
let rec projection_alias st ~captures count = function
  | Term.App (prefix, arg)
    when count < 32
         && ((not captures)
            || match arg with Term.Var i -> i = count + 1 | _ -> false) ->
      projection_alias st ~captures (count + 1) prefix
  | Term.Def id when count > 0 && id >= 0 && id < st.Term.global_count -> (
      let rec body n = function
        | Term.Bind next when n > 0 -> body (n - 1) next
        | Term.Body term when n = 0 -> This term
        | _ -> Null
      in
      let global = st.globals.(id) in
      match global.definition with
      | Term.Function { tree = Some tree; builtin = None; _ }
        when not global.sealed ->
          #(count, body count tree)
      | _ -> #(0, Null))
  | _ -> #(0, Null)

let matches_field st index projection term =
  match Eval.pending_field st 0 term with
  | Term.Field_call plan -> plan.field = index && plan.projection = projection
  | _ -> false

(* Match r.i.j against another direct projection or an alias computing
   outer (getter r). The getter returns the inner field awaiting its
   receiver. Its parameters and the outer field's parameters cannot
   affect either selection. Slot zero denotes a miss, never a capture. *)
let projected_receiver st i p j q = function
  | Term.Proj (Term.Proj (Term.Var v, a, u), b, w)
    when a = i && u = p && b = j && w = q ->
      v
  | Term.App _ as head -> (
      match projection_alias st ~captures:true 0 head with
      | #(n, This (Term.App (outer, Term.App (getter, Term.Var r))))
        when r >= 0 && r < n && matches_field st j q outer -> (
          match projection_alias st ~captures:false 0 getter with
          | #(_, This inner) when matches_field st i p inner -> r + 1
          | _ -> 0)
      | _ -> 0)
  | _ -> 0

(* A relation's own argument is slot zero. A deferred opening supplies
   slot one separately, so its original environment starts at slot two.
   Only the deferred side can reuse the receiver verified by the caller
   at the given index. A materialized closure ignores that input. *)
let[@inline] relation_capture env fresh slot cached n =
  match fresh with
  | Null -> Eval.peek_operand (Term.lookup env (n - 1))
  | This _ when n = slot -> cached
  | This _ when n = 1 -> fresh
  | This _ -> Eval.peek_operand (Term.lookup env (n - 2))

let[@inline always] same_rigid_capture slot cached xs xf x ys yf y =
  x > 0 && y > 0 && x <= 32 && y <= 32
  &&
  match
    #(relation_capture xs xf slot cached x, relation_capture ys yf slot cached y)
  with
  | #(This (Term.VRigid (i, [])), This (Term.VRigid (j, []))) -> i = j
  | _ -> false

(* Both bodies project the same rigid variable, apply the result to
   the same fresh argument and then to the same captured variable.
   No elimination can reduce or ask for solving permission. *)
let[@inline always] same_projected_relation_in st #(left, xs, xf)
    #(right, ys, yf) ~receiver:#(slot, cached) =
  match (left, right) with
  | ( Term.App (Term.App (lh, Term.Var 0), Term.Var x),
      Term.App (Term.App (rh, Term.Var 0), Term.Var y) )
    when st.Term.call_inference = Term.Unique
         && Eval.can_reuse_opening st
         && same_rigid_capture slot cached xs xf x ys yf y -> (
      match (lh, rh) with
      | Term.Proj (Term.Proj (Term.Var v, i, p), j, q), _ ->
          same_rigid_capture slot cached xs xf v ys yf
            (projected_receiver st i p j q rh)
      | _, Term.Proj (Term.Proj (Term.Var v, i, p), j, q) ->
          same_rigid_capture slot cached ys yf v xs xf
            (projected_receiver st i p j q lh)
      | _ -> false)
  | _ -> false

let same_projected_relation st (l : Term.closure) (r : Term.closure) =
  same_projected_relation_in st #(l.body, l.env, Null) #(r.body, r.env, Null)
    ~receiver:#(0, Null)

(* The partner can be open or waiting for the same point. A nonzero
   slot is valid in every deferred environment. Materialized closures
   use their own complete lists regardless of that index. *)
let same_projected_relation_under st ~deferred_left partner ~body ~env ~fresh
    ~receiver:#(slot, value) =
  let delayed = #(body, env, This fresh) in
  let receiver = #(slot, This value) in
  if deferred_left then same_projected_relation_in st delayed partner ~receiver
  else same_projected_relation_in st partner delayed ~receiver

(* A datatype can take a projected relation as its final parameter.
   Discharge the application together only for a short rigid prefix.
   Comparing these variables and single projections cannot request
   solving or change the answer for any later parameter. Both spines are
   observed. *)
let rec same_rigid_parameters remaining left right =
  match (left, right) with
  | [], [] -> true
  | ( Term.EApp { Term.operand_raw = Term.VRigid (i, []) } :: xs,
      Term.EApp { Term.operand_raw = Term.VRigid (j, []) } :: ys )
    when remaining > 0 && i = j ->
      same_rigid_parameters (remaining - 1) xs ys
  | ( Term.EApp { Term.operand_raw = Term.VRigid (i, [ Term.EProj (a, p) ]) }
      :: xs,
      Term.EApp { Term.operand_raw = Term.VRigid (j, [ Term.EProj (b, q) ]) }
      :: ys )
    when remaining > 0 && i = j && a = b && p = q ->
      same_rigid_parameters (remaining - 1) xs ys
  | _ -> false

let projected_family st (mode @ local) left right =
  match (mode, Eval.observed_spine st left, Eval.observed_spine st right) with
  | ( Inspect _,
      Term.EApp { Term.operand_raw = Term.VLam (_, l) } :: xs,
      Term.EApp { Term.operand_raw = Term.VLam (_, r) } :: ys ) ->
      same_projected_relation st l r && same_rigid_parameters 8 xs ys
  | _ -> false

(* Congruence is sufficient even if transporting the function would
   expand a large dependent type. Never solve its inputs by inversion.
   When the read fails, ordinary forcing exposes the pointwise rule. *)
let same_field_transport engine st level left right =
  match (left, right) with
  | Term.VField_transport (i, xs), Term.VField_transport (j, ys)
    when i = j
         && st.Term.operand_capture = None
         && not (Eval.rewriting_active st) ->
      Term.tick st;
      Term.enter st;
      let equal = engine.same_spine st level xs ys in
      st.depth <- st.depth - 1;
      equal
  | _ -> false

(* Keep one inspection so evidence anywhere still requests replay.
   Before a solution changes, limit optional congruence to 32 arguments.
   Long captured environments can duplicate whole proofs at every step.
   A bypass or mismatch leaves the ordinary image comparison in charge. *)
let congruent engine st (mode @ local) level left right =
  match (mode, left, right) with
  | Inspect _, Term.VCall (i, xs, _), Term.VCall (j, ys, _)
    when i = j
         && (st.Term.call_inference = Term.Lossy
            || st.faces.path < 0 && st.retain_calls && i >= 0
               && i < st.scope.completed_globals
               && (Unify_bodies.can_compare_copies st
                  ||
                  match (xs, ys) with
                  | _ :: _ :: _ :: _, _ :: _ :: _ :: _ ->
                      Unify_bodies.can_project st
                      && (not st.scope.reading_endpoint)
                      && Eval.can_reuse_opening st
                      && List.compare_length_with xs 32 <= 0
                      && List.compare_length_with ys 32 <= 0
                  | _ -> false))
         && st.operand_capture = None
         && not (Eval.rewriting_active st) ->
      Term.tick st;
      Term.enter st;
      let equal = engine.compare_partial_spine st mode level xs ys in
      st.depth <- st.depth - 1;
      equal
  | _ -> same_field_transport engine st level left right

let open_lambdas engine st (mode @ local) level (a : Term.binder) left
    (b : Term.binder) right =
  let fresh =
    if a.Term.irrelevant && b.Term.irrelevant then Term.VDef (Term.erased, [])
    else Term.VRigid (level, [])
  in
  engine.unify st mode (level + 1)
    (Eval.instantiate st left fresh)
    (Eval.instantiate st right fresh)

(* A readback of a pair can be compared first under an extra point,
   then against exactly the same function outside that binder. *)
let unify_lambdas engine st (mode @ local) level a (l : Term.closure) b
    (r : Term.closure) =
  let inspect ~right pair fn =
    match mode with
    | Inspect p when (not p.replay) && Unify_weakening.enabled st ->
        Unify_weakening.inspect st level ~right a b pair fn p.weakened
          ~remember:(fun entry -> p.weakened <- entry)
          (fun () ->
            open_lambdas engine st mode level a l b r;
            p.replay) [@nontail]
    | _ -> open_lambdas engine st mode level a l b r
  in
  match (l.body, r.body) with
  | Term.App (Term.App (Term.Con _, _), _), Term.App (_, Term.Lam _) ->
      inspect ~right:false l r [@nontail]
  | Term.App (_, Term.Lam _), Term.App (Term.App (Term.Con _, _), _) ->
      inspect ~right:true r l [@nontail]
  | _ -> open_lambdas engine st mode level a l b r

let unify_eta engine st (mode @ local) level constructor fields other
    constructor_left =
  let info =
    Term.datatype_info st (Term.constructor_info st constructor).Term.datatype
  in
  let count = List.length fields in
  let rec each index = function
    | [] -> ()
    | field :: rest ->
        (* An irrelevant field is the same whatever it holds. *)
        let field = Eval.force_operand st field in
        (if not (Term.irrelevant_field info index) then
           let projected =
             Eval.project st other index info.Term.projections.(index)
           in
           if constructor_left then engine.unify st mode level field projected
           else engine.unify st mode level projected field);
        each (index - 1) rest
  in
  each (count - 1) fields [@nontail]
