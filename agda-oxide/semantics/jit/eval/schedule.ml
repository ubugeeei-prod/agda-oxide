(* A batch has at most 512 positive machine integers. Keep the carry in
   a second word so even two max_int offers can compete exactly. The low
   word is in base max_int + 1, including for a negative initial charge. *)
let[@inline] add #(a, b) #(c, d) =
  let low = b + d in
  #(a + c + Bool.to_int (low < 0), low land max_int)

let[@inline] charge cost = #((if cost = 0 then 0 else -1), -cost land max_int)
let[@inline] beats #(a, b) #(c, d) = a > c || (a = c && b > d)

type group = { sites : int array; cost : int }

let rank gains i j =
  let c = Int.compare gains.(j) gains.(i) in
  if c = 0 then Int.compare i j else c

(* Put independent sites in one ranked prefix. Only genuinely shared
   charges need a separate decision. Each singleton already paid its fee. *)
let prefixes gains groups =
  let independent, shared = List.partition (fun g -> g.cost = 0) groups in
  let groups =
    match independent with
    | [] -> shared
    | _ ->
        let sites = Array.concat (List.map (fun g -> g.sites) independent) in
        { sites; cost = 0 } :: shared
  in
  List.iter (fun g -> Array.stable_sort (rank gains) g.sites) groups;
  groups

let take selected g n =
  for j = 0 to n - 1 do
    selected.(g.sites.(j)) <- true
  done

(* For k sites from one schedule, its best k offers always win. Compare
   their sum minus one charge against skipping this schedule. Descending
   capacities keep all smaller entries on the previous row. *)
let compete ~limit ~fixed gains groups selected =
  let high = Array.make (limit + 1) 0 and low = Array.make (limit + 1) 0 in
  let score k = #(high.(k), low.(k)) in
  let prefix_high = Array.make (limit + 1) 0
  and prefix_low = Array.make (limit + 1) 0 in
  let seen = ref 0 and rows = ref [] in
  List.iter
    (fun g ->
      (* Compute each prefix once. Skip nonpositive choices and combinations
         asking for more sites than the previous groups contained. *)
      let n = min limit (Array.length g.sites) in
      let rec fill i first sum =
        if i > n then first
        else
          let sum = add sum #(0, gains.(g.sites.(i - 1))) in
          let #(h, l) = sum in
          prefix_high.(i) <- h;
          prefix_low.(i) <- l;
          fill (i + 1) (if beats sum #(0, 0) then first else i + 1) sum
      in
      let first = fill 1 1 (charge g.cost) in
      let previous = !seen in
      seen := min limit (previous + n);
      let choices = Bytes.make (2 * (!seen + 1)) '\000' in
      for slots = !seen downto first do
        let winner = ref 0 in
        for j = max first (slots - previous) to min slots n do
          let next =
            add #(prefix_high.(j), prefix_low.(j)) (score (slots - j))
          in
          if beats next (score slots) then (
            let #(h, l) = next in
            high.(slots) <- h;
            low.(slots) <- l;
            winner := j)
        done;
        Bytes.set_uint16_ne choices (2 * slots) !winner
      done;
      rows := (g, choices) :: !rows)
    groups;
  let best = ref 0 in
  for k = 1 to limit do
    if beats (score k) (score !best) then best := k
  done;
  if not (beats (score !best) #(0, fixed)) then None
  else (
    List.iter
      (fun (g, choices) ->
        if !best < Bytes.length choices / 2 then (
          let n = Bytes.get_uint16_ne choices (2 * !best) in
          take selected g n;
          best := !best - n))
      !rows;
    Some selected)

(* Subtract the largest excluded gain from every offer. If the chosen
   members of each group still cover its charge, they maximize the adjusted
   surplus independently. No other selection can add back more than [limit]
   copies of the cutoff. Otherwise compare group prefixes exactly. *)
let ranked ~limit ~fixed gains groups selected =
  let order = Array.concat (List.map (fun g -> g.sites) groups) in
  Array.stable_sort (rank gains) order;
  for i = 0 to limit - 1 do
    selected.(order.(i)) <- true
  done;
  let cutoff = match groups with [ _ ] -> 0 | _ -> gains.(order.(limit)) in
  let rec check pending total =
    match pending with
    | [] -> if beats total #(0, fixed) then Some selected else None
    | g :: rest ->
        let n = Array.length g.sites in
        let rec inspect j used remaining gain =
          if j = n then
            if not used then check rest total
            else if remaining <= 0 then check rest (add total gain)
            else if cutoff = 0 then None
            else (
              Array.fill selected 0 (Array.length selected) false;
              compete ~limit ~fixed gains (prefixes gains groups) selected)
          else
            let i = g.sites.(j) in
            if not selected.(i) then inspect (j + 1) used remaining gain
            else
              let value = gains.(i) in
              let remaining =
                if remaining <= 0 then 0 else remaining - (value - cutoff)
              in
              inspect (j + 1) true remaining (add gain #(0, value))
        in
        inspect 0 false g.cost (charge g.cost)
  in
  check groups #(0, 0)

let select ~limit ~fixed ~order ~gains ~(same @ local) ~(price @ local) =
  let n = Array.length order in
  let selected = Array.make (Array.length gains) false in
  let rec collect first count groups total =
    if first = n then
      if not (beats total #(0, fixed)) then None
      else if count > limit then
        ranked ~limit ~fixed gains (List.rev groups) selected
      else (
        List.iter (fun g -> take selected g (Array.length g.sites)) groups;
        Some selected)
    else
      let last = ref (first + 1) in
      while !last < n && same order.(first) order.(!last) do
        incr last
      done;
      let cost = price order.(first) in
      if cost < 0 then None
      else
        let rec sum i acc =
          if i = !last then acc
          else sum (i + 1) (add acc #(0, gains.(order.(i))))
        in
        let gain = sum first (charge cost) in
        if not (beats gain #(0, 0)) then collect !last count groups total
        else
          let sites = Array.sub order first (!last - first) in
          let cost =
            if Array.length sites > 1 then cost
            else (
              gains.(sites.(0)) <- gains.(sites.(0)) - cost;
              0)
          in
          collect !last
            (count + Array.length sites)
            ({ sites; cost } :: groups)
            (add total gain)
  in
  collect 0 0 [] #(0, 0) [@nontail]
