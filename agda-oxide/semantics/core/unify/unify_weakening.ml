(* One inspection can encounter a quoted pair under a fresh point,
   then compare it again outside that binder. Keep one successful
   comparison only when the extra cell is the newest rigid variable.
   The partner must keep exactly the same code and environment. *)
type read = {
  right : bool;
  first : Term.binder;
  second : Term.binder;
  wide : Term.term;
  tail : Term.operand list;
  width : int;
  partner : Term.closure;
  level : int;
  origin : int;
  inversion : int;
  solved : int;
  epoch : int;
  metas : int;
  pending : Term.postponed list;
  reads : int;
  bound : int;
  budget : int;
}

let admission = 65_536
let width_limit = 64
let capture_reserve = 8192

(* A small admission funds at most a quarter of its cost. For large
   comparisons allow one eighth, capped even for a very expensive read.
   Reserve enough of every probe to check both environments. *)
let probe_budget cost = min 32_768 (max 16_384 (cost / 8))

let enabled st =
  st.Term.call_inference = Term.Unique
  && Eval.can_reuse_opening st
  && (not st.scope.reading_endpoint)
  && st.scope.flexible_scrutinee = Null

(* Under [d] binders a local index stays put. Every capture in the
   smaller term moves past the extra cell. Even identical nodes need
   this check. A shared pair may occur at different binder depths.
   Charge up to four applications and their immediate leaves together. *)
let syntax st limit size wide short =
  let table = Array.make 1024 Null in
  let rec term d remaining a b =
    match (a, b) with
    | Term.Var i, Term.Var j ->
        j >= 0 && j < size + d && i = if j < d then j else j + 1
    | Term.Con i, Term.Con j | Term.Def i, Term.Def j -> i = j
    | _ ->
        if remaining = 0 || st.Term.fuel <= limit then false
        else (
          Term.tick st;
          let before = st.fuel in
          let key =
            match a with
            | Term.App (Term.App _, _) | Term.Lam _ | Term.Pi _ ->
                Hashtbl.hash_param 10 32 a lxor d land 255 * 4
            | _ -> -1
          in
          let rec find i =
            i < 4
            &&
            match table.(key + i) with
            | Null -> false
            | This (n, x, y) -> (d = n && a == x && b == y) || find (i + 1)
          in
          if key >= 0 && find 0 then true
          else
            let f = remaining - 1 in
            let result =
              match (a, b) with
              | ( Term.App (Term.App (Term.App (Term.App (fn, x), y), z), u),
                  Term.App (Term.App (Term.App (Term.App (gn, v), w), p), q) )
                ->
                  term d f fn gn && term d f x v && term d f y w && term d f z p
                  && term d f u q
              | Term.App (fn, x), Term.App (gn, y) ->
                  term d f fn gn && term d f x y
              | Term.Proj (a, i, p), Term.Proj (b, j, q) ->
                  i = j && p = q && term d f a b
              (* Quotation carries a lambda binder verbatim. A Pi evaluates
                 its open transport levels in the surrounding environment. *)
              | Term.Lam (p, a), Term.Lam (q, b) ->
                  p == q && p.tactic = None && term (d + 1) f a b
              | Term.Pi (p, t, a), Term.Pi (q, u, b) ->
                  p.visibility = q.visibility
                  && p.erased = q.erased
                  && p.irrelevant = q.irrelevant
                  && p.tactic = None && q.tactic = None
                  && (match (p.transport_levels, q.transport_levels) with
                     | Term.Open_levels (a, b), Term.Open_levels (x, y) ->
                         term d f a x && term d f b y
                     | Term.Closed_levels (i, j), Term.Closed_levels (k, l) ->
                         i = k && j = l
                     | Term.Unknown_levels, Term.Unknown_levels -> true
                     | _ -> false)
                  && term d f t u
                  && term (d + 1) f a b
              | Term.Sort (Term.Universe a), Term.Sort (Term.Universe b)
              | Term.Sort (Term.Proposition a), Term.Sort (Term.Proposition b)
              | Term.Sort (Term.Strict a), Term.Sort (Term.Strict b) ->
                  term d f a b
              | Term.Lit (Term.Nat i), Term.Lit (Term.Nat j) -> i = j
              | _ -> false
            in
            if result && key >= 0 && before - st.fuel >= 6 then (
              Array.blit table key table (key + 1) 3;
              table.(key) <- This (d, a, b));
            result)
  in
  term 1 128 wide short

(* Both shared environments must fit below the removed point. Inspect
   raw cells without forcing calls or solutions. The table only remembers
   values already checked against this level during this probe. *)
let scoped st limit level env other =
  let seen = Array.make 256 Null in
  let step () =
    if st.Term.fuel <= limit then false
    else (
      Term.tick st;
      true)
  in
  let rec cells d = function
    | [] -> true
    | x :: xs -> step () && cell d x && cells d xs
  and cell d x =
    match Eval.peek_operand x with Null -> false | This v -> value d v
  and spine d = function
    | [] -> true
    | Term.EApp x :: xs -> step () && cell d x && spine d xs
    | Term.EProj _ :: xs -> step () && spine d xs
  and atoms d = function
    | [] -> true
    | (x, _) :: xs -> step () && value d x && atoms d xs
  and value d x =
    match x with
    | Term.VRigid (i, []) -> i >= 0 && i < level
    | Term.VDef (_, []) | Term.VLit _ -> true
    | _ ->
        d > 0 && step ()
        &&
        let key = Hashtbl.hash_param 8 32 x land 255 in
        (match seen.(key) with This y -> x == y | Null -> false)
        ||
        let before = st.fuel in
        let f = d - 1 in
        let ok =
          match x with
          | Term.VRigid (i, s) -> i >= 0 && i < level && spine f s
          | Term.VDef (_, s)
          | Term.VBlocked (_, s, _)
          | Term.VField_transport (_, s) ->
              spine f s
          | Term.VFlex (id, s) -> (
              id >= 0 && id < st.meta_count && spine f s
              &&
              match st.metas.(id).solution with
              | None -> true
              | Some v -> value f v)
          | Term.VCon (_, xs) -> cells f xs
          | Term.VLam (_, c) -> cells f c.env
          | Term.VPi (_, t, c) -> value f t && cells f c.env
          | Term.VLevel (_, xs) -> atoms f xs
          | Term.VSort (Term.VUniverse v | Term.VProposition v | Term.VStrict v)
            ->
              value f v
          | Term.VSort _ -> true
          | Term.VCall _ | Term.VPending _ | Term.VLit _ -> false
        in
        if ok && before - st.fuel >= 4 then seen.(key) <- This x;
        ok
  in
  cells 128 env && cells 128 other

let matches st level ~right a b (pair : Term.closure) (fn : Term.closure) entry
    =
  entry.level = level && entry.right = right && a == entry.first
  && b == entry.second && pair.env == entry.tail
  && fn.body == entry.partner.body
  && fn.env == entry.partner.env
  && entry.origin = st.Term.origin
  && entry.inversion = st.inversion_depth
  && entry.solved = st.solved
  && entry.epoch = st.retractions
  && entry.metas = st.meta_count
  && entry.pending == st.postponed
  && entry.reads = st.scope.argument_reads
  && entry.bound <= st.max_depth - st.depth - 256

(* Consume the entry before either walk. One admission pays for at
   most one probe, including a local limit or a late mismatch. *)
let verify st level (pair : Term.closure) entry =
  let start = st.Term.fuel in
  let equal =
    syntax st
      (start - entry.budget + capture_reserve)
      entry.width entry.wide pair.body
    && scoped st (start - entry.budget) level pair.env entry.partner.env
  in
  if equal then (
    Term.tick st;
    st.scope.depth_bound <- max st.scope.depth_bound (st.depth + entry.bound));
  equal

(* The ordinary comparison reports whether it requested solving replay.
   Never publish a failure, a replay or a depth-dependent decision. *)
let inspect st level ~right a b (pair : Term.closure) (fn : Term.closure)
    previous ~(remember @ local) (compare @ local) =
  let hit =
    match previous with
    | This entry when matches st level ~right a b pair fn entry ->
        remember Null;
        verify st level pair entry
    | _ -> false
  in
  if not hit then
    let before = st.fuel and reads = st.scope.argument_reads in
    let epoch = st.retractions
    and metas = st.meta_count
    and pending = st.postponed in
    let replay = compare () in
    let cost = before - st.fuel in
    if
      cost >= admission && (not replay)
      && reads = st.scope.argument_reads
      && epoch = st.retractions && metas = st.meta_count
      && pending == st.postponed && enabled st
    then
      match pair.env with
      | head :: tail
        when level > 0
             && List.compare_length_with tail width_limit <= 0
             && List.compare_length_with fn.env width_limit <= 0 -> (
          match Eval.peek_operand head with
          | This (Term.VRigid (i, [])) when i = level - 1 ->
              remember
                (This
                   {
                     right;
                     first = a;
                     second = b;
                     wide = pair.body;
                     tail;
                     width = List.length tail;
                     partner = fn;
                     level = i;
                     origin = st.origin;
                     inversion = st.inversion_depth;
                     solved = st.solved;
                     epoch;
                     metas;
                     pending;
                     reads;
                     bound = max 255 (st.scope.depth_bound - st.depth);
                     budget = probe_budget cost;
                   })
          | _ -> ())
      | _ -> ()
