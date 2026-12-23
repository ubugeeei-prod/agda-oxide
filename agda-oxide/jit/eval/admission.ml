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

(* The positions of the items to keep, in order. The caller asks for as many
   as there are, so the search never runs off the end. *)
let positions keep items =
  let cursor = ref 0 in
  fun _ ->
    while not (keep (Iarray.get items !cursor)) do
      incr cursor
    done;
    let position = !cursor in
    incr cursor;
    position

(* Charge gains against the fixed cost still to be covered. It is covered
   once negative, and later gains are not subtracted, since a sum of net
   gains could overflow. *)
let pay remaining net = if remaining < 0 then remaining else remaining - net

(* The [limit] best of [count] offers, in input order, if they cover the
   fixed cost on their own. *)
let best ~limit ~fixed ~count offers =
  let order = Array.init count (positions Option.is_some offers) in
  let net i = (Option.get (Iarray.get offers i)).net in
  Array.sort
    (fun i j ->
      let c = Int.compare (net j) (net i) in
      if c = 0 then Int.compare i j else c)
    order;
  let sites = Array.sub order 0 limit in
  let remaining =
    Array.fold_left (fun remaining i -> pay remaining (net i)) fixed sites
  in
  if remaining >= 0 then None
  else (
    Array.sort Int.compare sites;
    Some (Iarray.of_array sites))

let select ~limit ~fixed offers =
  let n = Iarray.length offers in
  if n = 0 || n > max_sites || limit <= 0 || limit > max_sites || fixed < 0 then
    None
  else
    let count, remaining =
      Iarray.fold_left
        (fun (count, remaining) -> function
          | None -> (count, remaining)
          | Some offer -> (count + 1, pay remaining offer.net))
        (0, fixed) offers
    in
    if remaining >= 0 then None
    else if count <= limit then
      Some (Iarray.init count (positions Option.is_some offers))
    else best ~limit ~fixed ~count offers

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

(* The bodies that fit the budget one by one, taken together. *)
type fitting = {
  count : int;
  used : int;  (** Their operations in total. *)
  width : int option;  (** The operations of each, if all agree. *)
  remaining : int;  (** Fixed cost their gains leave to cover. *)
}

let add_fitting { count; used; width; remaining } body =
  {
    count = count + 1;
    used = used + body.operations;
    width =
      (if count = 0 || width = Some body.operations then Some body.operations
       else None);
    remaining = pay remaining body.offer.net;
  }

let select_bodies ~budget ~fixed bodies =
  let n = Iarray.length bodies in
  let malformed = function Some b -> b.operations <= 0 | None -> false in
  let fits = function Some b -> b.operations <= budget | None -> false in
  if
    n = 0 || n > max_sites || budget <= 0 || budget > max_operations
    || fixed < 0
    || Iarray.exists malformed bodies
  then None
  else
    let { count; used; width; remaining } =
      Iarray.fold_left
        (fun found -> function
          | Some body when body.operations <= budget -> add_fitting found body
          | _ -> found)
        { count = 0; used = 0; width = None; remaining = fixed }
        bodies
    in
    if remaining >= 0 then None
    else if used <= budget then Some (Iarray.init count (positions fits bodies))
    else
      match width with
      | Some width ->
          (* Bodies of one width compete for slots only. *)
          let offers =
            Iarray.map
              (fun body ->
                if fits body then Option.map (fun b -> b.offer) body else None)
              bodies
          in
          select ~limit:(budget / width) ~fixed offers
      | None -> pack ~budget ~fixed ~used bodies
