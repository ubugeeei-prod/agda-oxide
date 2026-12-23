(* Two probes per pair of blocks. Move the offsets in opposite directions so
    that repeated work at a fixed position is sampled in both lanes. *)
type ticket = int

type t = {
  stride : int;
  seed : int;
  mutable starts : int;
  mutable reached : int;
  mutable next : int;
  mutable left : int;
  mutable right : int;
  mutable last_left : int;
  mutable last_right : int;
}

let max_stride = 1024

(* Even the next probe, up to two blocks ahead, must fit. *)
let limit = max_int - (2 * max_stride)

let create ~stride ~seed =
  if stride < 1 || stride > max_stride || stride land (stride - 1) <> 0 then
    None
  else
    let seed = seed land (stride - 1) in
    Some
      {
        stride;
        seed;
        (* Prepay the initial start. Empty reports remove it. *)
        starts = 1;
        reached = 0;
        next = seed + 1;
        left = 0;
        right = 0;
        last_left = 0;
        last_right = 0;
      }

(* The odd increments visit every offset once per rotation. Compute
   the next position only when a probe falls due. *)
let position t block =
  let s = t.stride in
  let mask = s - 1 in
  let i = (block lsr 1) land mask in
  let offset =
    if block land 1 = 0 then t.seed + (5 * i) else t.seed + (s lsr 1) - (7 * i)
  in
  (block * s) + (offset land mask) + 1

let advance t n =
  t.next <- position t (((n - 1) / t.stride) + 1);
  n

let[@inline] enter t ~first =
  let n = t.reached + 1 in
  if n > limit then 0
  else (
    t.reached <- n;
    if first && n <> 1 then t.starts <- t.starts + 1;
    if n <> t.next then 0
    else if t.stride = 1 then (
      t.next <- n + 1;
      n)
    else advance t n)

let[@inline] due ticket = ticket <> 0

let credit t ticket =
  if due ticket && ticket = t.reached then
    if (ticket - 1) land t.stride = 0 then (
      if t.last_left <> ticket then (
        t.last_left <- ticket;
        t.left <- t.left + 1))
    else if t.last_right <> ticket then (
      t.last_right <- ticket;
      t.right <- t.right + 1)

type advice = Try of Admission.offer | Withhold | Undecided

type report = {
  starts : int;
  reached : int;
  probes : int;
  credited : int;
  low : int;
  high : int;
  advice : advice;
}

let summarize (p : Residual.policy) t ~starts ~reached ~left ~right ~last_left
    ~last_right =
  let span = 2 * t.stride in
  let pairs = reached / span in
  let boundary = span * pairs in
  let tail = reached - boundary in
  let block = reached / t.stride in
  let probes = block + Bool.to_int (position t block <= reached) in
  let credited = left + right in
  (* A partial pair contains at most one credit per lane. Exclude
     both from scaling and price its entire tail both ways. *)
  let low, high =
    if t.stride = 1 then (credited, credited)
    else
      let a = left - Bool.to_int (last_left > boundary)
      and b = right - Bool.to_int (last_right > boundary) in
      (min a b * span, (max a b * span) + tail)
  in
  let advice =
    if
      starts = 0 || t.reached >= limit
      || (t.stride > 1 && pairs < max 32 t.stride)
      || p.setup > max_int / starts
      || p.saving_per_hit > max_int / reached
      || p.extra_per_miss > max_int / reached
    then Undecided
    else
      let price credited = Residual.forecast p ~starts ~reached ~credited in
      match price low with
      | Some offer -> Try offer
      | None -> if Option.is_none (price high) then Withhold else Undecided
  in
  { starts; reached; probes; credited; low; high; advice }

let review p (t : t) =
  let starts = if t.reached = 0 then 0 else t.starts in
  summarize p t ~starts ~reached:t.reached ~left:t.left ~right:t.right
    ~last_left:t.last_left ~last_right:t.last_right

type sample = t

module Shared = struct
  type counter = {
    mutable stops : int;
    mutable phases : int;
    mutable left : int;
    mutable right : int;
    mutable last_left : int;
    mutable last_right : int;
  }

  type t = {
    clock : sample;
    counters : counter array;
    mutable earliest : int;
    mutable widest : int;
    mutable claimed : int;
  }

  type ticket = #{
    owner : t;
    serial : int;
    slot : int;
    previous : int;
    common : int;
    probe : int;
  }

  let create ~slots ~stride ~seed =
    if slots < 1 || slots > Admission.max_sites then None
    else
      match create ~stride ~seed with
      | None -> None
      | Some clock ->
          let counters =
            Array.init slots (fun _ ->
                {
                  stops = 0;
                  phases = 0;
                  left = 0;
                  right = 0;
                  last_left = 0;
                  last_right = 0;
                })
          in
          Some
            { clock; counters; earliest = slots - 1; widest = -1; claimed = 0 }

  type event = Stop | Phase_end

  (* Two Fenwick trees. A stop at slot j excludes slots j+1 and
     higher. A phase ending at maximum j excludes the same suffix
     from the startup charge. Full traversals update neither tree. *)
  let rec exclude counters event i =
    if i < Array.length counters then (
      let c = counters.(i) in
      (match event with
      | Stop -> c.stops <- c.stops + 1
      | Phase_end -> c.phases <- c.phases + 1);
      exclude counters event (i + (i land -i)))

  let rec excluded counters event i acc =
    if i = 0 then acc
    else
      let c = counters.(i) in
      let count = match event with Stop -> c.stops | Phase_end -> c.phases in
      excluded counters event (i land (i - 1)) (acc + count)

  let[@inline] reserve t first =
    let previous =
      if first then (
        if t.widest >= 0 && t.clock.reached < limit then
          exclude t.counters Phase_end (t.widest + 1);
        -1)
      else t.widest
    in
    (* A failed guard, ordinary fallback or nested entry leaves the
       whole dispatch charged. Only a direct completion can shorten it. *)
    t.widest <- Array.length t.counters - 1;
    let probe = enter t.clock ~first in
    #(previous, probe)

  let skip t ~first =
    let #(_, _) = reserve t first in
    ()

  let[@inline] enter t ~first ~slot =
    if slot < 0 || slot >= Array.length t.counters then
      invalid_arg "Sample.Shared.enter";
    let #(previous, common) = reserve t first in
    let serial = t.clock.reached in
    let probe =
      if slot <= t.earliest then common
      else if serial >= limit then 0
      else
        let n = serial - excluded t.counters Stop slot 0 in
        if position t.clock ((n - 1) / t.clock.stride) = n then n else 0
    in
    #{ owner = t; serial; slot; previous; common; probe }

  let[@inline] due k = k.#probe <> 0 || k.#common <> 0

  let finish k ~last =
    let t = k.#owner in
    if last < k.#slot || last >= Array.length t.counters then
      invalid_arg "Sample.Shared.finish";
    if
      k.#serial = t.clock.reached && k.#serial < limit && t.claimed <> k.#serial
    then (
      t.claimed <- k.#serial;
      if last < Array.length t.counters - 1 then (
        t.widest <- Int.max k.#previous last;
        t.earliest <- Int.min t.earliest last;
        exclude t.counters Stop (last + 1));
      (* The group pays one lookup. Its own clock avoids adding
         projections drawn from different residual populations. *)
      if k.#common <> 0 then credit t.clock k.#common;
      if k.#probe <> 0 then
        let c = t.counters.(k.#slot) in
        if (k.#probe - 1) land t.clock.stride = 0 then (
          c.last_left <- k.#probe;
          c.left <- c.left + 1)
        else (
          c.last_right <- k.#probe;
          c.right <- c.right + 1))

  let review_group policy t = review policy t.clock

  let review policy t ~slot =
    let c = t.counters.(slot) in
    let reached = t.clock.reached - excluded t.counters Stop slot 0 in
    let starts =
      if reached = 0 then 0
      else
        t.clock.starts
        - excluded t.counters Phase_end slot 0
        - Bool.to_int (slot > t.widest)
    in
    summarize policy t.clock ~starts ~reached ~left:c.left ~right:c.right
      ~last_left:c.last_left ~last_right:c.last_right
end
