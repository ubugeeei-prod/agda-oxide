type lambda_read = {
  cost : int;
  mutable holds : int;
  left_binder : Term.binder;
  left_closure : Term.closure;
  right_binder : Term.binder;
  right_closure : Term.closure;
  level_at : int;
  depth_at : int;
}

(* A read can certify that solving would follow exactly the same branches.
   Any decision depending on the mode invalidates that certificate, even
   when the read later succeeds through another branch. *)
type comparison =
  | Read
  | Solve
  | Inspect of {
      mutable replay : bool;
      mutable spine_delay : int;
      mutable spine_shift : int;
      mutable after : int;
      mutable lambdas : lambda_read or_null array;
    }

(* Direct Glue reductions shorten repeated inspections. Admit a completed
   body after 192 steps, keeping the initial delay, table size and probe
   backoff independent of the admission cost. *)
let[@inline] inspect st @ local =
  if st.Term.operand_capture = None && not (Eval.rewriting_active st) then
    exclave_
    Inspect
      {
        replay = false;
        spine_delay = 0;
        spine_shift = 0;
        after = st.fuel - 4096;
        lambdas = [||];
      }
  else Read

let[@inline] can_solve (mode @ local) =
  match mode with
  | Read -> false
  | Solve -> true
  | Inspect probe ->
      probe.replay <- true;
      false

type graph_pair =
  | Captures of Term.closure @@ global * Term.closure @@ global
  | Spines of Term.spine @@ global * Term.spine @@ global

(* Identical lambda code can close over independently built copies of the
   same value graph. Establish reflexivity on that graph before opening the
   bodies. Only direct conversion can inspect a projection solution. Neither
   spine comparison nor retained evidence depends on the current solutions.
   A different capture or a local limit leaves ordinary unification in charge. *)
let matching_graph st ~project budget (pair @ local) =
  let scope = st.Term.scope in
  let retain = match pair with Captures _ -> true | Spines _ -> false in
  let start = st.fuel in
  let step () =
    if start - st.fuel >= budget then false
    else (
      Term.tick st;
      true)
  in
  (* A solved meta can select one of its arguments without evaluating
     any of them. The spine is newest first, just like de Bruijn indices.
     Require exactly the supplied number of lambdas and a bare variable
     in the selected slot. Count successful projections so no enclosing
     pair can publish evidence that a trial might roll back. *)
  let projections = ref 0 in
  let selects id spine level =
    let rec body arity args term =
      arity <= 32 && step ()
      &&
      match (args, term) with
      | Term.EApp _ :: rest, Term.Lam (_, inner) -> body (arity + 1) rest inner
      | [ Term.EApp _ ], Term.Var index when index >= 0 && index < arity -> (
          match List.nth (Eval.observed_spine st spine) index with
          | Term.EApp { Term.operand_raw = Term.VRigid (slot, []) }
            when slot = level ->
              incr projections;
              true
          | _ -> false)
      | _ -> false
    in
    match st.metas.(id).solution with
    | Some (Term.VLam (_, { Term.body = term; env = [] })) -> body 1 spine term
    | _ -> false
  in
  let rec same depth a b =
    a == b
    || depth > 0 && step ()
       &&
       match (a, b) with
       | Term.VRigid (i, []), Term.VRigid (j, [])
       | Term.VDef (i, []), Term.VDef (j, []) ->
           i = j
       | Term.VLit i, Term.VLit j -> i == j
       | Term.VFlex (id, args), Term.VRigid (level, [])
       | Term.VRigid (level, []), Term.VFlex (id, args) ->
           project && selects id args level
       | _
         when (not retain)
              || (start - st.fuel < 96 && Array.length scope.Term.captures = 0)
         ->
           node (depth - 1) a b
       | _ ->
           if Array.length scope.captures = 0 then
             scope.captures <- Array.make 2048 [];
           let slot = Hashtbl.hash_param 128 128 a land 2047 in
           let seen = scope.captures.(slot) in
           List.exists (fun (x, y) -> a == x && b == y) seen
           ||
           let before = st.fuel in
           let count = !projections in
           let equal = node (depth - 1) a b in
           (if equal && count = !projections && before - st.fuel >= 8 then
              let pairs = scope.captures.(slot) in
              (* Repeated copies of the same graph hash alike but have
                 distinct identities. A full bucket must still admit
                 a completed pair for the next shared edge. *)
              let keep =
                if List.length pairs < 16 then pairs else List.take 15 pairs
              in
              scope.captures.(slot) <- (a, b) :: keep);
           equal
  and node depth a b =
    match (a, b) with
    | Term.VRigid (i, s), Term.VRigid (j, t)
    | Term.VDef (i, s), Term.VDef (j, t)
    | Term.VField_transport (i, s), Term.VField_transport (j, t)
    | Term.VFlex (i, s), Term.VFlex (j, t) ->
        i = j && spine depth s t
    | Term.VCall (i, s, x), Term.VCall (j, t, y) ->
        i = j && spine depth s t && same depth x y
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
  and cells depth xs ys =
    xs == ys
    ||
    match (xs, ys) with
    | x :: xs, y :: ys ->
        let x = Eval.force_operand st x in
        let y = Eval.force_operand st y in
        step () && same depth x y && cells depth xs ys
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
    c.Term.body == d.Term.body && cells depth c.env d.env
  in

  let depth = min 256 (st.max_depth - st.depth) in
  match pair with
  | Captures (left, right) -> closure depth left right
  | Spines (left, right) -> spine depth left right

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
  let project =
    st.Term.call_inference = Term.Unique
    && st.scope.flexible_scrutinee = Null
    && not st.scope.reading_line
  in
  let equal =
    matching_graph st ~project 65_536 (stack_ Captures (left, right)) [@nontail]
  in
  if not equal then st.Term.scope.capture_after <- st.fuel - 256;
  equal

(* A completed lambda inspection is evidence for this ordered pair only.
   Require the same code and exact captured graphs at this binder level.
   A shallower caller has at least the depth available on the first visit.
   The enclosing inspection keeps any replay request, including one from a
   child of a failed comparison. No entry crosses into a solving walk. *)
let lambda_buckets = 32
let lambda_ways = 4
let costly_read = 262_144
let max_holds = 64

let lambda_slot (left : Term.closure) =
  let bucket = Hashtbl.hash_param 16 48 left land (lambda_buckets - 1) in
  bucket * lambda_ways

let seen_lambda st table level a (l : Term.closure) b (r : Term.closure) =
  let slot = lambda_slot l in
  let rec find i =
    if i = lambda_ways then false
    else
      match table.(slot + i) with
      | Null -> false
      | This p ->
          p.level_at = level
          && st.Term.depth <= p.depth_at
          && a == p.left_binder && b == p.right_binder
          && l.Term.body == p.left_closure.body
          && r.Term.body == p.right_closure.body
          && (l == p.left_closure || matching_captures st 512 l p.left_closure)
          && (r == p.right_closure || matching_captures st 512 r p.right_closure)
          || find (i + 1)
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
      }

include Unify_interval

let applied_type st entry spine =
  let consume type_ = function
    | Term.EApp argument -> (
        let argument = Eval.force_operand st argument in
        Term.tick st;
        match Eval.force st type_ with
        | Term.VPi (_, _, closure) -> Eval.instantiate st closure argument
        | Term.VDef (id, [ _; _; Term.EApp family; _ ])
          when id = st.Term.faces.path ->
            let family = Eval.force_operand st family in
            Eval.apply st family argument
        | _ -> raise Term.Mismatch)
    | Term.EProj _ -> raise Term.Mismatch
  in
  Eval.force st (List.fold_left consume entry.Term.type_value (List.rev spine))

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
  unify_stuck_spines :
    Term.t ->
    comparison @ local ->
    int ->
    int ->
    Term.spine ->
    Term.spine ->
    unit
  @@ portable;
}

let path_application st id =
  match (Term.global st id).Term.definition with
  | Term.Primitive Term.Path_apply -> true
  | _ -> false
