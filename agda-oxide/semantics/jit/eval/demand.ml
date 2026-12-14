type price = { operations : int; saving_per_hit : int; setup : int }
type stage = First of int | Final of int

type t = {
  stage : stage;
  mutable selected : int iarray;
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
type follow_up = { slots : int iarray; tracker : t }

let price ~operations ~saving_per_hit ~setup =
  if
    operations <= 0
    || operations > Admission.max_operations
    || saving_per_hit <= 0 || setup < 0
  then None
  else Some { operations; saving_per_hit; setup }

let make stage ~initial ~limit ~budget ~fixed prices =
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
        stage;
        selected = [::];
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

let create ~initial ~limit ~budget ~fixed prices =
  make (First initial) ~initial ~limit ~budget ~fixed prices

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

(* Only the final batch may use a longer forecast. Cap it before either
   multiplication so the same square bound covers partial windows. *)
let horizon t remaining =
  match t.stage with
  | First _ -> min remaining t.width
  | Final windows ->
      let bound =
        if windows > t.limit / t.width then t.limit else windows * t.width
      in
      min remaining bound

let offer t entries i = function
  | None -> None
  | Some p -> (
      let hits = min t.previous.(i) t.recent.(i) in
      (* Both factors are bounded by the checked maximum window. *)
      let hits = if entries = t.width then hits else hits * entries / t.width in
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
      let offers = Iarray.mapi (offer t (horizon t remaining)) t.prices in
      match Admission.select_bodies ~budget:t.budget ~fixed:t.fixed offers with
      | Some slots ->
          (match t.stage with First _ -> t.selected <- slots | Final _ -> ());
          Compile slots
      | None when t.width <= t.limit / 2 && t.width <= remaining / 2 ->
          advance t
      | None -> Stop)

let follow_up t ~fixed ~windows prices =
  match t.stage with
  | Final _ -> None
  | First _ when Iarray.length t.selected = 0 -> None
  | First initial -> (
      let selected = t.selected in
      t.selected <- [::];
      let n = Iarray.length t.prices in
      if fixed < 0 || windows <= 0 || Iarray.length prices <> n then None
      else
        let paid = Array.make n false in
        let budget = ref t.budget in
        Iarray.iter
          (fun i ->
            paid.(i) <- true;
            let p = Option.get (Iarray.get t.prices i) in
            budget := !budget - p.operations)
          selected;
        (* Keep only candidates with a fresh price for the same body width.
           A single pass preserves the original tie order. *)
        let kept = ref [] in
        for i = n - 1 downto 0 do
          match (Iarray.get t.prices i, Iarray.get prices i) with
          | Some p, Some q
            when (not paid.(i))
                 && p.operations = q.operations
                 && q.operations <= !budget ->
              kept := i :: !kept
          | _ -> ()
        done;
        let slots = Iarray.of_list !kept in
        let charges = Iarray.map (Iarray.get prices) slots in
        match
          make (Final windows) ~initial ~limit:t.limit ~budget:!budget ~fixed
            charges
        with
        | None -> None
        | Some tracker -> Some { slots; tracker })
