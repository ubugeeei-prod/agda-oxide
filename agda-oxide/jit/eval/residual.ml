(* Observe the actual dispatch population with the preceding versions
   already running. Every reached site pays the miss price unless this
   candidate removes its own work. A hit in an enclosing version never
   reaches this counter. *)
type policy = {
  width : int;
  threshold : int;
  saving_per_hit : int;
  extra_per_miss : int;
  setup : int;
}

let price ~width ~saving_per_hit ~extra_per_miss ~setup =
  if
    width <= 0
    || width > max_int / 2
    || saving_per_hit <= 0 || extra_per_miss < 0 || setup < 0
    || saving_per_hit > max_int / width
    || extra_per_miss > max_int / width
  then None
  else
    (* After checking the worst products, profitability is monotone.
       Prepare one cutoff per policy, outside the inspection loop. *)
    let covers hits =
      Option.is_some
        (Admission.estimate ~hits ~misses:(width - hits) ~windows:1
           ~saving_per_hit ~extra_per_miss ~setup)
    in
    let rec first lo hi =
      if lo = hi then lo
      else
        let mid = lo + ((hi - lo) / 2) in
        if covers mid then first lo mid else first (mid + 1) hi
    in
    if covers width then
      Some
        {
          width;
          threshold = first 1 width;
          saving_per_hit;
          extra_per_miss;
          setup;
        }
    else None

(* Price one more comparable run before attaching a tracker. An
   inspection can restart when an earlier specialization comes online.
   Each nonempty trial then owes the fixed allowance again. *)
let forecast p ~starts ~reached ~credited =
  if
    starts <= 0 || reached < starts || credited <= 0 || credited > reached
    || p.setup > max_int / starts
  then None
  else
    Admission.estimate ~hits:credited ~misses:(reached - credited) ~windows:1
      ~saving_per_hit:p.saving_per_hit ~extra_per_miss:p.extra_per_miss
      ~setup:(p.setup * starts)

type decision = Observe | Keep | Drop
type ticket = int

type t = {
  policy : policy;
  mutable visits : int;
  mutable hits : int;
  mutable pending : bool;
}

(* Positive tickets are consecutive across the two windows. Zero is
   the initial count and never a ticket. Both decisions are final. *)
let keep = -1
let drop = -2
let create policy = { policy; visits = 0; hits = 0; pending = false }

let[@inline] decision ticket =
  if ticket = keep then Keep else if ticket = drop then Drop else Observe

let[@inline] enter t =
  let visits = t.visits in
  if visits < 0 then visits
  else
    let width = t.policy.width in
    let next =
      if visits <> width && visits <> width + width then visits + 1
      else if t.hits < t.policy.threshold then drop
      else if visits = width then (
        t.hits <- 0;
        visits + 1)
      else keep
    in
    t.visits <- next;
    t.pending <- next > 0;
    next

let[@inline] credit t ticket =
  (* Re-entry closes the previous opportunity with zero credit. A
     delayed return cannot count against another window or count twice. *)
  if t.pending && ticket = t.visits then (
    t.pending <- false;
    t.hits <- t.hits + 1)
