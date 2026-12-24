(* The polarity walk only needs uses outside its accumulated mask.
   For a closed solution applied to the entire context in order,
   a syntactic upper bound on reads suffices to rule out new uses. *)
let covered_solution st slots mask term =
  let rec covered bits = function
    | [] -> bits = 0
    | slot :: rest ->
        (bits land 1 = 0 || slot land lnot mask = 0)
        && covered (bits lsr 1) rest
  in
  let rec body n t =
    if n = 0 then (
      let budget = ref 64 in
      let bits = Term.term_reads budget 0 t in
      Term.charge st (64 - !budget);
      bits >= 0 && covered bits slots)
    else match t with Term.Lam (_, t) -> body (n - 1) t | _ -> false
  in
  let rec spine i remaining = function
    | Term.App (fn, Term.Var k) when i = k && i < 32 -> (
        match remaining with
        | _ :: rest ->
            Term.tick st;
            spine (i + 1) rest fn
        | [] -> false)
    | Term.Meta m when i > 0 && remaining = [] -> (
        match st.Term.metas.(m).solution with
        | Some (Term.VLam (_, { env = []; body = t })) -> body (i - 1) t
        | _ -> false)
    | _ -> false
  in
  (* Once every clause slot is used, even a non-identity application
     cannot add another use. Keep the same bound on the telescope. *)
  let rec full left = function
    | [] -> true
    | slot :: rest ->
        left > 0 && slot land lnot mask = 0 && full (left - 1) rest
  in
  (st.Term.call_inference = Term.Lossy && st.faces.path < 0 && full 32 slots)
  || spine 0 slots term

(* During a polarity walk the checked arguments of a completed
   family include all the inputs to its neutral result. Count their
   uses without unfolding the proof inside the index. Ordinary
   solution instantiation still reads back the result. *)
let read_solution ~polarity (st : Term.t) size term =
  let env =
    List.init size (fun index ->
        { Term.operand_raw = Term.VRigid (size - 1 - index, []) })
  in
  let value = Eval.eval st env term in
  match value with
  | Term.VCall
      (id, Term.EApp _ :: _, (Term.VRigid (_, _ :: _) | Term.VDef (_, _ :: _)))
    when polarity
         && st.call_inference = Term.Lossy
         && st.faces.path < 0 && st.operand_capture = None
         && (not
               (st.scope.reading_line || st.scope.reading_endpoint
              || Eval.rewriting_active st))
         && id >= 0
         && id < st.scope.completed_globals
         && not (Term.global st id).sealed ->
      Eval.quote_signature st size value
  | _ -> Eval.quote st size value

(* A sufficient test for identical syntax under the same substitution.
   Projection names, binder quantities, tactics and transport levels are
   observable here. One tick covers at most four applications and their
   immediate leaves. Only exact pairs of previously checked nodes can
   hit the private table. A miss still needs ordinary conversion. *)
let with_comparison st ~depth ~budget
    (check : ((Term.term -> Term.term -> bool) @ local -> bool) @ local) =
  let fuel = st.Term.fuel in
  let buckets = 8192 and ways = 8 in
  let table = ref [||] in
  let rec term d a b =
    if a == b then true
    else
      match (a, b) with
      | Term.Var a, Term.Var b
      | Term.Def a, Term.Def b
      | Term.Con a, Term.Con b
      | Term.Meta a, Term.Meta b ->
          a = b
      | _ ->
          if d = 0 || fuel - st.fuel >= budget then false
          else (
            Term.tick st;
            let start = st.fuel in
            let large =
              fuel - start > 4096
              &&
              match a with
              | Term.App (Term.App _, _) | Term.Lam _ | Term.Pi _ -> true
              | _ -> false
            in
            let key =
              if large then Hashtbl.hash_param 6 24 a land (buckets - 1) else 0
            in
            let next = key * ways in
            let rec hit i =
              if i = ways then false
              else
                match !table.(next + i) with
                | None -> false
                | Some (x, y) -> (x == a && y == b) || hit (i + 1)
            in
            if large && Array.length !table > 0 && hit 0 then true
            else
              let result =
                match (a, b) with
                | ( Term.App (Term.App (Term.App (Term.App (f, i), j), x), a),
                    Term.App (Term.App (Term.App (Term.App (g, k), l), y), b) )
                  ->
                    term (d - 1) f g
                    && term (d - 1) i k
                    && term (d - 1) j l
                    && term (d - 1) x y
                    && term (d - 1) a b
                | Term.App (Term.App (f, x), a), Term.App (Term.App (g, y), b)
                  ->
                    term (d - 1) f g && term (d - 1) x y && term (d - 1) a b
                | Term.App (f, a), Term.App (g, b) ->
                    term (d - 1) f g && term (d - 1) a b
                | Term.Proj (a, i, p), Term.Proj (b, j, q) ->
                    i = j && p = q && term (d - 1) a b
                | Term.Lam (x, a), Term.Lam (y, b) ->
                    binder (d - 1) x y && term (d - 1) a b
                | Term.Pi (x, t, a), Term.Pi (y, u, b) ->
                    binder (d - 1) x y && term (d - 1) t u && term (d - 1) a b
                | Term.Sort (Term.Universe a), Term.Sort (Term.Universe b)
                | Term.Sort (Term.Proposition a), Term.Sort (Term.Proposition b)
                | Term.Sort (Term.Strict a), Term.Sort (Term.Strict b) ->
                    term (d - 1) a b
                | Term.Sort (Term.Omega x), Term.Sort (Term.Omega y)
                | ( Term.Sort (Term.Proposition_omega x),
                    Term.Sort (Term.Proposition_omega y) )
                | ( Term.Sort (Term.Strict_omega x),
                    Term.Sort (Term.Strict_omega y) ) ->
                    x = y
                | ( Term.Sort Term.Interval_universe,
                    Term.Sort Term.Interval_universe )
                | Term.Sort Term.Size_universe, Term.Sort Term.Size_universe
                | Term.Sort Term.Level_universe, Term.Sort Term.Level_universe
                  ->
                    true
                | Term.Lit a, Term.Lit b -> Term.equal_literals a b
                | _ -> false
              in
              if result && large && start - st.fuel > 8 then (
                if Array.length !table = 0 then
                  table := Array.make (buckets * ways) None;
                Array.blit !table next !table (next + 1) (ways - 1);
                !table.(next) <- Some (a, b));
              result)
  and binder d a b =
    a == b
    || a.Term.visibility = b.Term.visibility
       && a.irrelevant = b.irrelevant
       && a.erased = b.erased && a.flat = b.flat
       && (match (a.tactic, b.tactic) with
          | None, None -> true
          | Some a, Some b -> term d a b
          | _ -> false)
       &&
       match (a.transport_levels, b.transport_levels) with
       | Term.Unknown_levels, Term.Unknown_levels -> true
       | Term.Closed_levels (a, b), Term.Closed_levels (c, e) -> a = c && b = e
       | Term.Open_levels (a, b), Term.Open_levels (c, e) ->
           term d a c && term d b e
       | _ -> false
  in
  check (stack_ fun x y -> term depth x y) [@nontail]

let[@inline] can_project st =
  st.Term.call_inference = Term.Unique
  && st.scope.flexible_scrutinee = Null
  && not st.scope.reading_line

(* Strip exactly the supplied lambdas. Both tests below inspect a closed
   solution without evaluating it or following another meta. *)
let solved_application st (step @ local) id spine (accept @ local) =
  let rec body arity args term =
    arity <= 32 && step ()
    &&
    match (args, term) with
    | Term.EApp _ :: rest, Term.Lam (_, inner) -> body (arity + 1) rest inner
    | [ Term.EApp _ ], _ -> accept arity term
    | _ -> false
  in
  id >= 0 && id < st.Term.meta_count
  &&
  match st.metas.(id).solution with
  | Some (Term.VLam (_, { Term.body = term; env = [] })) ->
      body 1 spine term [@nontail]
  | _ -> false

(* The spine is newest first, just like de Bruijn indices. *)
let selects st (step @ local) id spine level =
  solved_application st step id spine (fun arity -> function
    | Term.Var index when index >= 0 && index < arity -> (
        match List.nth (Eval.observed_spine st spine) index with
        | Term.EApp { Term.operand_raw = Term.VRigid (slot, []) } ->
            slot = level
        | _ -> false)
    | _ -> false)
  [@nontail]

(* For λ x₁ … xₙ → ?target x₁ … xₙ the outermost argument must be
   Var 0. Check every position, including the final head. The caller
   still compares the two actual spines. *)
let forwards st (step @ local) id spine target =
  let rec apps i n term =
    step ()
    &&
    match term with
    | Term.App (f, Term.Var j) when i < n && j = i -> apps (i + 1) n f
    | Term.Meta m -> i = n && m = target
    | _ -> false
  in
  target >= 0
  && target < st.Term.meta_count
  && (solved_application st step id spine (apps 0) [@nontail])

(* Retain at most 16 completed pairs per bucket. A nested walk may
   have populated this bucket since the lookup. *)
let remember st ~dependent slot a b =
  let table = st.Term.scope.captures in
  let pairs = table.(slot) in
  let keep = if List.length pairs < 16 then pairs else List.take 15 pairs in
  let pair =
    if dependent then Term.Solved_capture (a, b, st.solved, st.retractions)
    else Term.Stable_capture (a, b)
  in
  table.(slot) <- pair :: keep

(* After a solve, repeated readbacks produce separate syntax for the
   same closure. The caller must still check the captured values. Keep
   the cheap physical identity test available in every comparison. *)
let[@inline] can_compare_copies st =
  let scope = st.Term.scope in
  scope.opening_at >= 0
  && scope.opening_at < st.solved
  && can_project st
  && (not scope.reading_endpoint)
  && st.operand_capture = None
  && not (Eval.rewriting_active st)

(* A bounded read can spend its whole allowance on hidden inputs of
   a product or projection. Prefer the two fields or the eliminations
   of a common variable when the builder has a long argument list. *)
let small_images (st : Term.t) id xs ys left right =
  match (left, right) with
  | Term.VCon (a, [ _; _ ]), Term.VCon (b, [ _; _ ])
  | Term.VRigid (a, _), Term.VRigid (b, _) ->
      a = b && id >= 0
      && id < st.scope.completed_globals
      && st.faces.path < 0 && st.retain_calls
      && (not (Term.global st id).sealed)
      && List.compare_length_with xs 6 >= 0
      && List.compare_length_with ys 6 >= 0
  | _ -> false

let[@inline] candidate st (l : Term.closure) (r : Term.closure) =
  st.Term.fuel <= st.scope.capture_after
  && st.scope.opening_at >= 0
  &&
  if l.body == r.body then
    st.operand_capture = None && not (Eval.rewriting_active st)
  else can_compare_copies st

(* Once a costly pair has matched, a long fixed delay can hide other
   copies in the same comparison. Retry sooner after cheap misses, but
   always wait for at least the work spent on the failed graph walk. *)
let delay st ~start =
  let steps =
    if can_compare_copies st then
      let floor = if Array.length st.scope.body_pairs = 0 then 256 else 32 in
      max floor (start - st.fuel)
    else 256
  in
  st.scope.capture_after <- st.fuel - steps

(* Retain the last 16 expensive matches in this comparison. Each pair
   holds only immutable syntax. Adjacent slots store the left and right
   objects in order. An unused pair holds the same object twice, which
   cannot match distinct inputs. Hits still require fresh capture checks. *)
let copied_body st depth budget left right =
  let scope = st.Term.scope in
  let pairs = scope.body_pairs in
  let rec known i =
    i < Array.length pairs
    && ((pairs.(i) == left && pairs.(i + 1) == right) || known (i + 2))
  in
  if known 0 then (
    Term.tick st;
    true)
  else
    let before = st.fuel in
    let equal =
      with_comparison st ~depth ~budget (fun same -> same left right) [@nontail]
    in
    if equal && before - st.fuel >= 64 then (
      if Array.length pairs = 0 then
        scope.body_pairs <- Array.make (2 * 16) (Term.Var 0)
      else Array.blit pairs 0 pairs 2 (Array.length pairs - 2);
      scope.body_pairs.(0) <- left;
      scope.body_pairs.(1) <- right);
    equal

(* Share the graph walk's remaining depth and step budget. A single
   code comparison stops before the large syntax table would be needed. *)
let same_body st ~project ~depth ~remaining left right =
  left == right
  || project && depth > 0 && remaining > 0 && can_compare_copies st
     && copied_body st depth (min 4096 remaining) left right

(* A signature read back twice gives two copies of the syntax of a lambda
   over the same captured values. Lossy sessions keep such proofs inside
   calls, where opening the lambda compares their normal forms. Identical
   captures and identical syntax agree in every mode, so solve nothing.
   The syntax of one proof can have fifty million nodes, most of them
   shared, and still be far smaller than its normal form. *)
let copied_steps = 16_777_216

let copied_closure st (l : Term.closure) (r : Term.closure) =
  let rec same_cells n xs ys =
    xs == ys
    || n > 0
       &&
       match (xs, ys) with
       | x :: xs, y :: ys ->
           (x == y || x.Term.operand_raw == y.Term.operand_raw)
           && same_cells (n - 1) xs ys
       | _ -> false
  in
  st.Term.call_inference = Term.Lossy
  && st.faces.path >= 0
  && st.fuel <= st.scope.capture_after
  && st.operand_capture = None
  && (not (st.scope.reading_line || st.scope.reading_endpoint))
  && (not (Eval.rewriting_active st))
  && l.body != r.body && same_cells 64 l.env r.env
  &&
  let start = st.fuel in
  copied_body st 1024 copied_steps l.body r.body
  ||
  (* Do at least as much ordinary work before the next attempt. *)
  (st.scope.capture_after <- st.fuel - max 256 (start - st.fuel);
   false)
