type price = { operations : int; saving_per_hit : int; setup : int }

type t = {
  prices : price option iarray;
  limit : int;
  budget : int;
  fixed : int;
  previous : int array;
  recent : int array;
  mutable active : int array;
  mutable width : int;
  mutable left : int;
}

type decision = Continue | Stop | Compile of int iarray

let price ~operations ~saving_per_hit ~setup =
  if
    operations <= 0
    || operations > Admission.max_operations
    || saving_per_hit <= 0 || setup < 0
  then None
  else Some { operations; saving_per_hit; setup }

let create ~initial ~limit ~budget ~fixed prices =
  let n = Iarray.length prices in
  if
    n = 0 || n > Admission.max_sites || initial <= 0 || limit < initial
    || limit > max_int / limit
    || budget <= 0
    || budget > Admission.max_operations
    || fixed < 0
    || not
         (Iarray.exists
            (function Some p -> p.operations <= budget | None -> false)
            prices)
  then None
  else
    let previous = Array.make n 0 in
    Some
      {
        prices;
        limit;
        budget;
        fixed;
        previous;
        recent = Array.make n 0;
        active = previous;
        width = initial;
        left = initial;
      }

let window t = t.width

(* A zero countdown waits for a decision. A negative one is terminal. *)
let[@inline] record t ~slot =
  let active = t.active in
  if t.left <= 0 || slot < 0 || slot >= Array.length active then false
  else (
    active.(slot) <- active.(slot) + 1;
    t.left <- t.left - 1;
    if t.left <> 0 then false
    else if active == t.previous then (
      t.active <- t.recent;
      t.left <- t.width;
      false)
    else true)

let offer t remaining i = function
  | None -> None
  | Some p -> (
      let hits = min t.previous.(i) t.recent.(i) in
      (* Both factors are bounded by the checked maximum window. *)
      let hits =
        if remaining >= t.width then hits else hits * remaining / t.width
      in
      match
        Admission.estimate ~hits ~windows:1 ~misses:0 ~extra_per_miss:0
          ~saving_per_hit:p.saving_per_hit ~setup:p.setup
      with
      | None -> None
      | Some offer -> Some Admission.{ operations = p.operations; offer })

let advance t =
  (* All observations so far form the older half of the next decision.
     The active array remains the newer half. *)
  for i = 0 to Array.length t.recent - 1 do
    t.previous.(i) <- t.previous.(i) + t.recent.(i);
    t.recent.(i) <- 0
  done;
  t.width <- 2 * t.width;
  t.left <- t.width;
  Continue

let decide t ~remaining =
  if t.left < 0 then Stop
  else if t.left > 0 then Continue
  else (
    t.left <- -1;
    if remaining <= 0 then Stop
    else
      let offers = Iarray.mapi (offer t remaining) t.prices in
      match Admission.select_bodies ~budget:t.budget ~fixed:t.fixed offers with
      | Some slots -> Compile slots
      | None when t.width <= t.limit / 2 && t.width <= remaining / 2 ->
          advance t
      | None -> Stop)
