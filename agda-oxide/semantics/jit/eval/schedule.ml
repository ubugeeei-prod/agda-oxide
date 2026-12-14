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

(* Under contention, all zero-cost sites and paid singletons form one
   ordinary ranked prefix. Only real sharing needs a separate choice. *)
let combine gains groups =
  let independent = ref [] and shared = ref [] in
  List.iter
    (fun g ->
      if g.cost = 0 || Array.length g.sites = 1 then
        Array.iter
          (fun i ->
            gains.(i) <- gains.(i) - g.cost;
            independent := i :: !independent)
          g.sites
      else shared := g :: !shared)
    groups;
  match !independent with
  | [] -> !shared
  | indices ->
      let sites = Array.of_list indices in
      Array.sort (rank gains) sites;
      { sites; cost = 0 } :: !shared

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
  let seen = ref 0 and rows = ref [] in
  List.iter
    (fun g ->
      let n = Array.length g.sites in
      seen := min limit (!seen + n);
      let choices = Bytes.make (2 * (!seen + 1)) '\000' in
      for slots = !seen downto 1 do
        let rec prefix j sum =
          if j <= n && j <= slots then (
            let sum = add sum #(0, gains.(g.sites.(j - 1))) in
            let next = add sum (score (slots - j)) in
            if beats next (score slots) then (
              let #(h, l) = next in
              high.(slots) <- h;
              low.(slots) <- l;
              Bytes.set_uint16_ne choices (2 * slots) j);
            prefix (j + 1) sum)
        in
        prefix 1 (charge g.cost)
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

let select ~limit ~fixed ~order ~gains ~(same @ local) ~(price @ local) =
  let selected = Array.make (Array.length gains) false in
  let n = Array.length order in
  let groups = ref [] and count = ref 0 and invalid = ref false in
  let rec collect first total =
    if first = n || !invalid then total
    else
      let last = ref (first + 1) in
      while !last < n && same order.(first) order.(!last) do
        incr last
      done;
      let cost = price order.(first) in
      if cost < 0 then (
        invalid := true;
        total)
      else
        let sites = Array.sub order first (!last - first) in
        if n > limit then Array.sort (rank gains) sites;
        let size = min limit (Array.length sites) in
        let rec sum i acc =
          if i = size then acc
          else sum (i + 1) (add acc #(0, gains.(sites.(i))))
        in
        let gain = sum 0 (charge cost) in
        if not (beats gain #(0, 0)) then collect !last total
        else (
          groups := { sites; cost } :: !groups;
          count := !count + size;
          collect !last (add total gain))
  in
  let upper = collect 0 #(0, 0) in
  if !invalid || not (beats upper #(0, fixed)) then None
  else if !count <= limit then (
    List.iter
      (fun g -> take selected g (min limit (Array.length g.sites)))
      !groups;
    Some selected)
  else
    match combine gains !groups with
    | [ g ] ->
        let rec covers i remaining =
          if remaining < 0 then true
          else if i = limit then false
          else covers (i + 1) (remaining - gains.(g.sites.(i)))
        in
        if covers 0 fixed then (
          take selected g limit;
          Some selected)
        else None
    | groups -> compete ~limit ~fixed gains groups selected
