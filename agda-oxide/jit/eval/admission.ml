type offer = { net : int; break_even : int }

let estimate ~hits ~misses ~windows ~saving_per_hit ~extra_per_miss ~setup =
  if
    hits <= 0 || misses < 0 || windows <= 0 || saving_per_hit <= 0
    || extra_per_miss < 0 || setup < 0
    || hits > max_int / saving_per_hit
    || (extra_per_miss > 0 && misses > max_int / extra_per_miss)
  then None
  else
    let gain = (hits * saving_per_hit) - (misses * extra_per_miss) in
    if gain <= 0 || windows > max_int / gain then None
    else
      let net = (windows * gain) - setup in
      if net <= 0 then None else Some { net; break_even = (setup / gain) + 1 }

let max_sites = 512

(* Accumulate against the remaining fixed cost, never a potentially
   overflowing sum of net gains. Rank only when offers compete for slots. *)
let select ~limit ~fixed offers =
  let n = Iarray.length offers in
  if n = 0 || n > max_sites || limit <= 0 || limit > max_sites || fixed < 0 then
    None
  else
    let count = ref 0 and remaining = ref fixed in
    Iarray.iter
      (function
        | None -> ()
        | Some o ->
            incr count;
            if !remaining >= 0 then remaining := !remaining - o.net)
      offers;
    if !remaining >= 0 then None
    else
      (* Both initializers consume the positive indices in input order. *)
      let cursor = ref 0 in
      let next _ =
        while Option.is_none (Iarray.get offers !cursor) do
          incr cursor
        done;
        let i = !cursor in
        incr cursor;
        i
      in
      if !count <= limit then Some (Iarray.init !count next)
      else
        let order = Array.init !count next in
        let score i = (Option.get (Iarray.get offers i)).net in
        let compare i j =
          let c = Int.compare (score j) (score i) in
          if c = 0 then Int.compare i j else c
        in
        Array.sort compare order;
        (* The selected subset must cover the fixed cost on its own. *)
        remaining := fixed;
        for i = 0 to limit - 1 do
          if !remaining >= 0 then remaining := !remaining - score order.(i)
        done;
        if !remaining >= 0 then None
        else
          let sites = Array.sub order 0 limit in
          Array.sort Int.compare sites;
          Some (Iarray.of_array sites)

type body = { operations : int; offer : offer }

let max_operations = 512

(* Each column stores the best total using at most k operations.
   After a prefix of width w, k above w is equivalent to w. Even taking
   the entire suffix leaves k >= w - (used - budget) for that prefix.
   Keep just those choice bits, even when only one body has to be dropped. *)
let pack ~budget ~fixed ~used bodies =
  let n = Iarray.length bodies and excess = used - budget in
  let first width = max 0 (width - excess) in
  let stride = 1 + min budget excess in
  let high = Array.make (budget + 1) 0 and low = Array.make (budget + 1) 0 in
  let score k = #(high.(k), low.(k)) in
  let blocks = (n + Sys.int_size - 1) / Sys.int_size in
  let choices = Array.make (stride * blocks) 0 in
  let row i width = (i / Sys.int_size * stride) - first width
  and bit i = 1 lsl (i mod Sys.int_size) in
  let seen = ref 0 in
  Iarray.iteri
    (fun i -> function
      | Some { operations; offer } when operations <= budget ->
          let previous = !seen in
          seen := previous + operations;
          let last = min budget !seen in
          (* New columns inherit the unconstrained previous optimum.
             Each column is initialized at most once across all rows. *)
          for k = max (first !seen) (previous + 1) to last do
            high.(k) <- high.(previous);
            low.(k) <- low.(previous)
          done;
          let offset = row i !seen and flag = bit i in
          (* Descend so a body cannot pay twice. A tie keeps the old subset. *)
          for k = last downto max operations (first !seen) do
            let total = Score.add (score (k - operations)) #(0, offer.net) in
            if Score.beats total (score k) then (
              let #(h, l) = total in
              high.(k) <- h;
              low.(k) <- l;
              choices.(offset + k) <- choices.(offset + k) lor flag)
          done
      | _ -> ())
    bodies;
  if not (Score.beats (score budget) #(0, fixed)) then None
  else
    let rec recover i width k indices =
      if i < 0 || k = 0 then Some (Iarray.of_list indices)
      else
        match Iarray.get bodies i with
        | Some b when b.operations <= budget ->
            let previous = width - b.operations in
            if choices.(row i width + k) land bit i = 0 then
              recover (i - 1) previous (min k previous) indices
            else recover (i - 1) previous (k - b.operations) (i :: indices)
        | _ -> recover (i - 1) width k indices
    in
    recover (n - 1) used budget []

let select_bodies ~budget ~fixed bodies =
  let n = Iarray.length bodies in
  if
    n = 0 || n > max_sites || budget <= 0 || budget > max_operations
    || fixed < 0
  then None
  else
    let fits = function Some b -> b.operations <= budget | None -> false in
    let rec scan i count width used remaining =
      if i < n then
        match Iarray.get bodies i with
        | Some b when b.operations <= 0 -> None
        | Some b when b.operations <= budget ->
            let width =
              if count = 0 || b.operations = width then b.operations else 0
            in
            let remaining =
              if remaining < 0 then remaining else remaining - b.offer.net
            in
            scan (i + 1) (count + 1) width (used + b.operations) remaining
        | _ -> scan (i + 1) count width used remaining
      else if remaining >= 0 then None
      else if used <= budget then
        let cursor = ref 0 in
        let next _ =
          while not (fits (Iarray.get bodies !cursor)) do
            incr cursor
          done;
          let index = !cursor in
          incr cursor;
          index
        in
        Some (Iarray.init count next)
      else if width > 0 then
        let offers =
          Iarray.map
            (function
              | Some b when b.operations <= budget -> Some b.offer | _ -> None)
            bodies
        in
        select ~limit:(budget / width) ~fixed offers
      else pack ~budget ~fixed ~used bodies
    in
    scan 0 0 0 0 fixed

(* Observe the actual dispatch population with the preceding versions
   already running. Every reached site pays the miss price unless this
   candidate removes its own work. A hit in an enclosing version never
   reaches this counter. *)
module Residual = struct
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
          (estimate ~hits ~misses:(width - hits) ~windows:1 ~saving_per_hit
             ~extra_per_miss ~setup)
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
      estimate ~hits:credited ~misses:(reached - credited) ~windows:1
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

  (** Two probes per pair of blocks. Move the offsets in opposite directions so
      that repeated work at a fixed position is sampled in both lanes. *)
  module Sample = struct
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
        if block land 1 = 0 then t.seed + (5 * i)
        else t.seed + (s lsr 1) - (7 * i)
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

    type advice = Try of offer | Withhold | Undecided

    type report = {
      starts : int;
      reached : int;
      probes : int;
      credited : int;
      low : int;
      high : int;
      advice : advice;
    }

    let summarize p t ~starts ~reached ~left ~right ~last_left ~last_right =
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
          let price credited = forecast p ~starts ~reached ~credited in
          match price low with
          | Some offer -> Try offer
          | None -> if Option.is_none (price high) then Withhold else Undecided
      in
      { starts; reached; probes; credited; low; high; advice }

    let review p (t : t) =
      let starts = if t.reached = 0 then 0 else t.starts in
      summarize p t ~starts ~reached:t.reached ~left:t.left ~right:t.right
        ~last_left:t.last_left ~last_right:t.last_right

    module Shared = struct
      type counter = {
        mutable stops : int;
        mutable phases : int;
        mutable left : int;
        mutable right : int;
        mutable last_left : int;
        mutable last_right : int;
      }

      type clock = t

      type t = {
        clock : clock;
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
        if slots < 1 || slots > max_sites then None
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
                {
                  clock;
                  counters;
                  earliest = slots - 1;
                  widest = -1;
                  claimed = 0;
                }

      (* Two Fenwick trees. A stop at slot j excludes slots j+1 and
         higher. A phase ending at maximum j excludes the same suffix
         from the startup charge. Full traversals update neither tree. *)
      let rec exclude counters phase i =
        if i < Array.length counters then (
          let c = counters.(i) in
          if phase then c.phases <- c.phases + 1 else c.stops <- c.stops + 1;
          exclude counters phase (i + (i land -i)))

      let rec excluded counters phase i acc =
        if i = 0 then acc
        else
          let c = counters.(i) in
          let count = if phase then c.phases else c.stops in
          excluded counters phase (i land (i - 1)) (acc + count)

      let[@inline] reserve t first =
        let previous =
          if first then (
            if t.widest >= 0 && t.clock.reached < limit then
              exclude t.counters true (t.widest + 1);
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
            let n = serial - excluded t.counters false slot 0 in
            if position t.clock ((n - 1) / t.clock.stride) = n then n else 0
        in
        #{ owner = t; serial; slot; previous; common; probe }

      let[@inline] due k = k.#probe <> 0 || k.#common <> 0

      let finish k ~last =
        let t = k.#owner in
        if last < k.#slot || last >= Array.length t.counters then
          invalid_arg "Sample.Shared.finish";
        if
          k.#serial = t.clock.reached
          && k.#serial < limit && t.claimed <> k.#serial
        then (
          t.claimed <- k.#serial;
          if last < Array.length t.counters - 1 then (
            t.widest <- Int.max k.#previous last;
            t.earliest <- Int.min t.earliest last;
            exclude t.counters false (last + 1));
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
        let reached = t.clock.reached - excluded t.counters false slot 0 in
        let starts =
          if reached = 0 then 0
          else
            t.clock.starts
            - excluded t.counters true slot 0
            - Bool.to_int (slot > t.widest)
        in
        summarize policy t.clock ~starts ~reached ~left:c.left ~right:c.right
          ~last_left:c.last_left ~last_right:c.last_right
    end
  end
end
