(* The interval point belongs to the consumer. The key covers only
   the expression that supplies its path. *)
type key =
  | Applied of Term.term * Term.operand list
  | Projected of {
      field : int;
      projection : int;
      next : int;
      outer : int;
      receiver : Term.value;
      left : Term.value;
      right : Term.value;
      argument : Term.value;
    }

type entry = { key : key; value : Term.value; ticks : int; rise : int }
type table = { slots : entry or_null array; mutable cursor : int }

type t = {
  owner : Term.t;
  solved : int;
  retractions : int;
  metas : int;
  globals : int;
  signature : int;
  retain : bool;
  level_universe : bool;
  omega_in_omega : bool;
  transp_proof : bool;
  applied : table;
  projected : table;
}

let capacity = 4
let max_inputs = 32
let minimum_ticks = 256

let create (st : Term.t) =
  let table () = { slots = Array.make capacity Null; cursor = 0 } in
  {
    owner = st;
    solved = st.solved;
    retractions = st.retractions;
    metas = st.meta_count;
    globals = st.global_count;
    signature = st.signature_mark;
    retain = st.retain_calls;
    level_universe = st.level_universe;
    omega_in_omega = st.omega_in_omega;
    transp_proof = st.transp_proof;
    applied = table ();
    projected = table ();
  }

let clear t =
  let reset table =
    Array.fill table.slots 0 capacity Null;
    table.cursor <- 0
  in
  reset t.applied;
  reset t.projected

let eligible t (st : Term.t) =
  st == t.owner && st.solved = t.solved
  && st.retractions = t.retractions
  && st.meta_count = t.metas
  && st.global_count = t.globals
  && st.signature_mark = t.signature
  && st.retain_calls = t.retain
  && st.level_universe = t.level_universe
  && st.omega_in_omega = t.omega_in_omega
  && st.transp_proof = t.transp_proof
  && st.call_inference = Term.Unique
  && st.demand_depth = 0
  && st.scope.bounds_at = st.solved
  && Eval.can_reuse_opening st
  &&
  match st.evaluation with
  | Term.Families { mode = Term.Native; _ } -> true
  | _ -> false

(* A freshly allocated bare variable denotes its level. Never equate
   an elimination, a blocker or a closure by its head alone. *)
let same a b =
  a == b
  ||
  match (a, b) with
  | Term.VRigid (i, []), Term.VRigid (j, []) -> i = j
  | _ -> false

let rec ready remaining = function
  | [] -> true
  | x :: xs ->
      remaining > 0 && Eval.peek_operand x <> Null && ready (remaining - 1) xs

let rec matches remaining xs ys =
  xs == ys
  ||
  match (xs, ys) with
  | a :: xs, b :: ys when remaining > 0 -> (
      match (Eval.peek_operand a, Eval.peek_operand b) with
      | This a, This b -> same a b && matches (remaining - 1) xs ys
      | _ -> false)
  | _ -> false

let rec slot index = function
  | x :: _ when index = 0 -> Eval.peek_operand x
  | _ :: xs when index > 0 && index < max_inputs -> slot (index - 1) xs
  | _ -> Null

(* ((r.f x y).g z) has exactly four reads. Keep those values and the
   two field operations. A rebuilt expression can have a different
   environment layout. All other applications need the identical syntax
   and the complete ready environment. *)
let classify t site env =
  match site with
  | Term.App
      ( Term.Proj
          ( Term.App
              ( Term.App (Term.Proj (Term.Var r, field, projection), Term.Var x),
                Term.Var y ),
            next,
            outer ),
        Term.Var z ) -> (
      match (slot r env, slot x env, slot y env, slot z env) with
      | This receiver, This left, This right, This argument ->
          #( t.projected,
             This
               (Projected
                  {
                    field;
                    projection;
                    next;
                    outer;
                    receiver;
                    left;
                    right;
                    argument;
                  }) )
      | _ -> #(t.projected, Null))
  | Term.App _ when ready max_inputs env ->
      #(t.applied, This (Applied (site, env)))
  | _ -> #(t.applied, Null)

let agrees key saved =
  match (key, saved) with
  | Applied (site, env), Applied (other, inputs) ->
      site == other && matches max_inputs env inputs
  | Projected a, Projected b ->
      a.field = b.field
      && a.projection = b.projection
      && a.next = b.next && a.outer = b.outer && same a.receiver b.receiver
      && same a.left b.left && same a.right b.right
      && same a.argument b.argument
  | _ -> false

let rec find (st : Term.t) table key index =
  if index = capacity then Null
  else
    match table.slots.(index) with
    | This e
      when e.ticks <= st.fuel
           && e.rise <= st.max_depth - st.depth
           && agrees key e.key ->
        This e
    | _ -> find st table key (index + 1)

let fetch t (st : Term.t) site env (observe @ local) =
  let before = st.fuel and depth = st.depth and lines = st.scope.line_count in
  let #(table, request) =
    if eligible t st then classify t site env else #(t.applied, Null)
  in
  let cached =
    match request with Null -> Null | This key -> find st table key 0
  in
  match cached with
  | This e ->
      (* The bound walk depends on the current scratch table. The observed
         price is an admission threshold and an entry guard.
         Charge the lookup itself, as for a saved solution instance. *)
      let peak = depth + e.rise in
      Term.tick st;
      if peak > st.scope.depth_bound then st.scope.depth_bound <- peak lor 255;
      #(e.value, peak)
  | Null ->
      let #(value, peak) =
        try observe ()
        with error ->
          clear t;
          #(raise error, -1)
      in
      let ticks = before - st.fuel in
      (match request with
      | This key
        when ticks >= minimum_ticks && peak >= depth && peak <= st.max_depth
             && st.depth = depth
             && lines = st.scope.line_count
             && eligible t st ->
          table.slots.(table.cursor) <-
            This { key; value; ticks; rise = peak - depth };
          table.cursor <- (table.cursor + 1) mod capacity
      | _ -> ());
      #(value, -1)
