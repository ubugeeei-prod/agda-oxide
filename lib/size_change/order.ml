(* An order is an immediate code: 0 is unknown, and otherwise the code is
   [((depth + bias) lsl 1) lor usable], so it fits 16 bits. *)
type t = int

let bias = 16384
let limit = bias - 1
let unknown = 0

let[@zero_alloc] decrease ~usable depth =
  let depth =
    if depth > limit then limit else if depth < -limit then -limit else depth
  in
  ((depth + bias) lsl 1) lor if usable then 1 else 0

let le = decrease ~usable:false 0
let lt = decrease ~usable:true 1
let[@inline] [@zero_alloc] depth_of order = (order lsr 1) - bias
let[@zero_alloc] usable order = order land 1 = 1
let depth order = if order = unknown then None else Some (depth_of order)

let[@zero_alloc] decr ~cutoff ~usable depth =
  if depth < -cutoff then unknown
  else if depth > cutoff then decrease ~usable (cutoff + 1)
  else decrease ~usable depth

let[@zero_alloc] increase amount order =
  if order = unknown then unknown
  else decrease ~usable:(usable order) (depth_of order - amount)

let[@zero_alloc] set_usable flag order =
  if order = unknown then unknown else decrease ~usable:flag (depth_of order)

let[@zero_alloc] compose_order ~cutoff left right =
  if left = unknown || right = unknown then unknown
  else
    decr ~cutoff
      ~usable:(usable left || usable right)
      (depth_of left + depth_of right)

let[@zero_alloc] best left right =
  if left = unknown then right
  else if right = unknown then left
  else
    let k = depth_of left and l = depth_of right in
    match (usable left, usable right) with
    | false, true when l > 0 -> right
    | true, false when k > 0 -> left
    | _ -> if l > k then right else left

let[@zero_alloc] worst left right =
  if left = unknown || right = unknown then unknown
  else
    let k = depth_of left and l = depth_of right in
    match (usable left, usable right) with
    | false, true -> if k <= 0 || k <= l then left else right
    | true, false -> if l <= 0 || l <= k then right else left
    | usable, _ -> decrease ~usable (min k l)

let[@zero_alloc] not_worse left right =
  if right = unknown then true
  else
    let k = depth_of right in
    if left = unknown then k < 0
    else k < 0 || (depth_of left >= k && (usable left || not (usable right)))

let[@zero_alloc] decreasing order =
  order <> unknown && usable order && depth_of order > 0

type comparison = Less | Less_equal | Equal | Greater_equal | Greater | Any

(* Agda's [comparable] on two orders. *)
let compare left right =
  if left = unknown && right = unknown then Equal
  else if left = unknown then Less
  else if right = unknown then Greater
  else
    let flag =
      match (usable left, usable right) with
      | false, true -> Less
      | true, false -> Greater
      | _ -> Equal
    and depth =
      let k = depth_of left and l = depth_of right in
      if k < l then Less else if k > l then Greater else Equal
    in
    (* Agda's [orPO]. *)
    match (flag, depth) with
    | Any, _ -> Any
    | Less, Less -> Less
    | (Less | Less_equal | Equal), (Less | Less_equal | Equal) ->
        if flag = Equal && depth = Equal then Equal else Less_equal
    | (Equal | Greater_equal | Greater), (Equal | Greater_equal | Greater) ->
        if flag = Greater && depth = Greater then Greater else Greater_equal
    | _ -> Any

(* Agda's [seqPO], the monoid that folds the cells of a matrix. *)
let sequence left right =
  match (left, right) with
  | Any, _ | _, Any -> Any
  | Equal, other | other, Equal -> other
  | Less, (Less | Less_equal) | Less_equal, Less -> Less
  | Less_equal, Less_equal -> Less_equal
  | Greater_equal, Greater_equal -> Greater_equal
  | Greater, (Greater | Greater_equal) | Greater_equal, Greater -> Greater
  | _ -> Any
