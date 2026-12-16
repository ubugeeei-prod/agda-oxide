(* One read-only inspection fixes the interpretation of the arguments.
   Only a successful walk that did not request solving can be reused. *)
type entry = {
  head : int;
  level : int;
  (* The spines can lead to large dependent graphs. Only the caller
     determines how long the two inputs remain live. *)
  inputs : Term.spine Weak.t;
  price : int;
  rise : int;
}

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
  mutable entries : entry or_null array;
}

type evidence = Transient | Reusable

let buckets = 16
let ways = 4
let capacity = buckets * ways

(* Price the work left after ordinary lambda reuse. *)
let minimum_ticks = 196_608
let probe_ticks = 512
let max_arguments = 32

let create (st : Term.t) =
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
    entries = [||];
  }

let clear t = t.entries <- [||]

let ready t (st : Term.t) =
  t.owner == st && st.solved = t.solved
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
  && st.scope.flexible_scrutinee == Null
  && Eval.can_reuse_opening st
  &&
  match st.evaluation with
  | Term.Families { mode = Term.Native; _ } -> true
  | _ -> false

let rec bounded n = function
  | [] -> true
  | Term.EApp x :: xs when n > 0 && Eval.peek_operand x <> Null ->
      bounded (n - 1) xs
  | Term.EProj _ :: xs when n > 0 -> bounded (n - 1) xs
  | _ -> false

(* Collisions only choose a bucket. Require both ordered
   spines, including the code and captures of any closures. *)
let index head level =
  let bucket = (head + level) land (buckets - 1) in
  bucket * ways

let matches (st : Term.t) (same @ local) current inputs i =
  match Weak.get inputs i with
  | None -> false
  | Some previous -> same st probe_ticks current previous

let rec find (st : Term.t) entries head level left right (same @ local) i stop =
  if i = stop then false
  else
    match entries.(i) with
    | Null -> false
    | This entry ->
        if
          entry.head = head && entry.level = level && entry.price <= st.fuel
          && entry.rise <= st.max_depth - st.depth - 256
          && matches st same left entry.inputs 0
          && matches st same right entry.inputs 1
        then (
          Term.tick st;
          st.scope.depth_bound <-
            max st.scope.depth_bound (st.depth + entry.rise);
          true)
        else find st entries head level left right same (i + 1) stop

let save t (st : Term.t) slot head level left right price =
  if
    head >= 0 && head < st.global_count && level >= 0
    && bounded max_arguments left
    && bounded max_arguments right
  then (
    if Array.length t.entries = 0 then t.entries <- Array.make capacity Null;
    let rise = max 255 (st.scope.depth_bound - st.depth) in
    let inputs = Weak.create 2 in
    Weak.set inputs 0 (Some left);
    Weak.set inputs 1 (Some right);
    let entry = This { head; level; inputs; price; rise } in
    Array.blit t.entries slot t.entries (slot + 1) (ways - 1);
    t.entries.(slot) <- entry)

let check t (st : Term.t) ~head ~level left right ~(same @ local)
    (observe @ local) =
  let slot = index head level in
  if not (ready t st) then
    let #(result, _) = observe () in
    result
  else if
    Array.length t.entries > 0
    && find st t.entries head level left right same slot (slot + ways)
  then true
  else
    let start = st.fuel and depth = st.depth and pending = st.postponed in
    match observe () with
    | #(result, evidence) ->
        let price = start - st.fuel in
        if
          result && price >= minimum_ticks && evidence = Reusable
          && st.depth = depth && pending == st.postponed && ready t st
        then save t st slot head level left right price;
        result
    | exception exn ->
        clear t;
        raise exn
