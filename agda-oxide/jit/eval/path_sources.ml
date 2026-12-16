(* The interval point belongs to the consumer. The key covers only
   the expression that supplies its path. *)
type key =
  | Applied of Term.term * Term.operand list
  | Forwarded of {
      mutable live : int;
      width : int;
      callee : int;
      left : int;
      right : int;
      last : int;
      inputs : Term.operand list;
    }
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

let rec ready_width i = function
  | [] -> i
  | x :: xs when i < max_inputs && Eval.peek_operand x <> Null ->
      ready_width (i + 1) xs
  | _ -> -1

let rec matches remaining mask xs ys =
  xs == ys || mask = 0
  ||
  match (xs, ys) with
  | a :: xs, b :: ys when remaining > 0 ->
      (mask land 1 = 0
      ||
      match (Eval.peek_operand a, Eval.peek_operand b) with
      | This a, This b -> same a b
      | _ -> false)
      && matches (remaining - 1) (mask asr 1) xs ys
  | _ -> false

let rec slot index = function
  | x :: _ when index = 0 -> Eval.peek_operand x
  | _ :: xs when index > 0 && index < max_inputs -> slot (index - 1) xs
  | _ -> Null

(* A full application of a solved meta to v(n-1) ... v0 can return
   a single supplied slot. Reject partial solutions and reads through
   the solution's own captured environment. *)
let rec selected_slot (st : Term.t) width i = function
  | Term.App (fn, Term.Var j) when i < width && j = i ->
      selected_slot st width (i + 1) fn
  | Term.Meta id when i = width && id >= 0 && id < st.meta_count -> (
      match st.metas.(id).solution with
      | Some (Term.VLam (_, c)) -> (
          match Eval.applied_leaf c.body (width - 1) with
          | This (Term.Var j) when j >= 0 && j < width -> j
          | _ -> -1)
      | _ -> -1)
  | _ -> -1

(* Recognize f v(n-1) ... v1 (m vs) (k vs) vj. When the two
   solutions and j all select outer inputs, the fresh v0 drops out.
   Different metas can then induce the same call. *)
let rec callee_at width i = function
  | Term.App (fn, Term.Var j) when i < width && j = i ->
      callee_at width (i + 1) fn
  | Term.Def id when i = width -> id
  | _ -> -1

let application (st : Term.t) width site env =
  match (site, env) with
  | ( Term.App
        ( Term.App (Term.App (fn, (Term.App _ as x)), (Term.App _ as y)),
          Term.Var last ),
      _ :: inputs )
    when width >= 2 && last > 0 && last < width -> (
      let callee = callee_at width 1 fn in
      if callee < 0 || callee >= st.global_count then Applied (site, env)
      else
        match st.globals.(callee).definition with
        | Term.Function _ ->
            let left = selected_slot st width 0 x in
            let right = selected_slot st width 0 y in
            if left > 0 && right > 0 then
              Forwarded { callee; width; left; right; last; inputs; live = -1 }
            else Applied (site, env)
        | _ -> Applied (site, env))
  | _ -> Applied (site, env)

(* Only inspect a costly completed call. The first n arguments bind
   the outer cells in order. For a flat call through those bindings,
   collect each direct or solved read. Never follow the next global. *)
let max_arguments = 8

let rec body_reads st n remaining mask = function
  | Term.App (fn, arg) when remaining > 0 ->
      let i =
        match arg with
        | Term.Var i -> i
        | Term.App _ -> selected_slot st n 0 arg
        | _ -> -1
      in
      if i >= 0 && i < n then
        body_reads st n (remaining - 1) (mask lor (1 lsl i)) fn
      else -1
  | Term.Def id
    when remaining < max_arguments && id >= 0 && id < st.Term.global_count -> (
      match st.globals.(id).definition with Term.Function _ -> mask | _ -> -1)
  | _ -> -1

let rec bound_reads st n remaining = function
  | Term.Bind next when remaining > 0 -> bound_reads st n (remaining - 1) next
  | Term.Body body when remaining = 0 -> body_reads st n max_arguments 0 body
  | _ -> -1

let live_inputs st id n =
  if n < 2 || n >= Sys.int_size || Eval.retains_calls st then -1
  else
    let g = st.Term.globals.(id) in
    match (g.call_plan, g.definition, g.demand_sites) with
    | ( Term.Ordinary_call,
        Term.Function { tree = Some tree; builtin = None; constant = None },
        Term.Sites_absent )
      when not g.sealed ->
        bound_reads st n n tree
    | _ -> -1

(* Record the read mask once on the private key, before publication.
   The three surplus arguments are always live. Their indices precede
   removal of v0. The sentinel -1 keeps all outer inputs. *)
let prepare st = function
  | Forwarded a ->
      let used = live_inputs st a.callee (a.width - 1) in
      if used >= 0 then
        let extra i = 1 lsl (i - 1) in
        a.live <- used lor extra a.left lor extra a.right lor extra a.last
  | _ -> ()

(* ((r.f x y).g z) has exactly four reads. Keep those values and the
   two field operations. A rebuilt expression can have a different
   environment layout. Unsupported calls keep their full original key. *)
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
  | Term.App _ ->
      let width = ready_width 0 env in
      if width < 0 then #(t.applied, Null)
      else #(t.applied, This (application t.owner width site env))
  | _ -> #(t.applied, Null)

let agrees st key saved =
  match (key, saved) with
  | Applied (site, env), Applied (other, inputs) ->
      site == other && matches max_inputs (-1) env inputs
  | Forwarded a, Forwarded b ->
      a.callee = b.callee && a.left = b.left && a.right = b.right
      && a.last = b.last && a.width = b.width
      &&
      if b.live < 0 then matches max_inputs (-1) a.inputs b.inputs
      else
        (not (Eval.retains_calls st))
        && matches max_inputs b.live a.inputs b.inputs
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
           && agrees st key e.key ->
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
          prepare st key;
          table.slots.(table.cursor) <-
            This { key; value; ticks; rise = peak - depth };
          table.cursor <- (table.cursor + 1) mod capacity
      | _ -> ());
      #(value, -1)
