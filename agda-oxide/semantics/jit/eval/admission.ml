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
