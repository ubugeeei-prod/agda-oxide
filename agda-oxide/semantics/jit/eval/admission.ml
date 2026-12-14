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

(* A rejected site costs no code slot. Rank positive offers once, then
   keep the caller's site order in the generated table. *)
let select ~limit ~fixed offers =
  let n = Iarray.length offers in
  if n = 0 || n > max_sites || limit <= 0 || limit > max_sites || fixed < 0 then
    None
  else
    let score i =
      match Iarray.get offers i with None -> 0 | Some o -> o.net
    in
    let compare i j =
      let c = Int.compare (score j) (score i) in
      if c = 0 then Int.compare i j else c
    in
    let order = Array.init n Fun.id in
    Array.sort compare order;
    let count = ref 0 and remaining = ref fixed in
    while !count < min n limit && score order.(!count) > 0 do
      if !remaining >= 0 then remaining := !remaining - score order.(!count);
      incr count
    done;
    if !remaining >= 0 then None
    else
      let sites = Array.sub order 0 !count in
      Array.sort Int.compare sites;
      Some (Iarray.of_array sites)
