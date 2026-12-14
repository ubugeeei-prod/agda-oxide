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
