let max_inputs = 32

let observe env =
  if List.compare_length_with env max_inputs > 0 then [::]
  else
    let hint = function Term.VRigid (k, []) -> k | _ -> -1 in
    Iarray.of_list (List.map hint env)

type t = { hints : int iarray; rows : int array array; mutable next : int }
type maximum = { left : int; right : int; guard : int; first : bool }

let create hints =
  let n = Iarray.length hints in
  if n > max_inputs then { hints = [::]; rows = [||]; next = 0 }
  else { hints; rows = Array.make n [||]; next = 0 }

let select table counts ~left ~right =
  let i = min left right and j = max left right in
  let n = Array.length table.rows in
  if
    i < 0 || j >= n
    || Iarray.get table.hints i < 0
    || Iarray.get table.hints i <> Iarray.get table.hints j
  then None
  else (
    (* Allocate a row only for a pair that the recording predicts. *)
    if Array.length table.rows.(i) = 0 then
      table.rows.(i) <- Array.make (n - i) (-1);
    let row = table.rows.(i) in
    let first = row.(j - i) < 0 in
    if first then (
      row.(j - i) <- table.next;
      table.next <- table.next + 1);
    let guard = row.(j - i) in
    counts.(guard) <- counts.(guard) + 1;
    Some { left; right; guard; first })

type successor = { slot : int; bind : bool }
type operation = Other | Maximum of int * int | Successor of int
type use = Ordinary | Fold of maximum | Shift of successor

(* Zero marks a declined group. Visit every group even after a rejection. *)
let price counts limit (admit @ local) =
  let keep_all = ref true in
  for i = 0 to limit - 1 do
    let uses = counts.(i) in
    if uses <> 0 && not (admit ~uses) then (
      keep_all := false;
      counts.(i) <- 0)
  done;
  !keep_all

(* Count uses before emitting any code. Keep the two namespaces distinct.
   A diagonal maximum needs a boolean, while a successor needs a pair. *)
let plan ~hints ~(admit_maximum @ local) ~(admit_successor @ local) operations =
  let n = Iarray.length operations in
  if n > Admission.max_sites then None
  else
    let table = create hints in
    let width = Array.length table.rows in
    let maxima = Array.make n 0 and shifts = Array.make width 0 in
    let uses =
      Iarray.map
        (function
          | Maximum (left, right) -> (
              match select table maxima ~left ~right with
              | None -> Ordinary
              | Some u -> Fold u)
          | Successor slot
            when slot >= 0 && slot < width && Iarray.get hints slot >= 0 ->
              let bind = shifts.(slot) = 0 in
              shifts.(slot) <- shifts.(slot) + 1;
              Shift { slot; bind }
          | Successor _ | Other -> Ordinary)
        operations
    in
    let keep_maxima = price maxima table.next admit_maximum in
    let keep_shifts = price shifts width admit_successor in
    if keep_maxima && keep_shifts then Some uses
    else
      Some
        (Iarray.map
           (function
             | Fold u when maxima.(u.guard) = 0 -> Ordinary
             | Shift u when shifts.(u.slot) = 0 -> Ordinary
             | site -> site)
           uses)

(* Keep the original representation for callers with only binary sites.
   Converting through [operation] and [use] would copy the whole body twice. *)
let plan_maxima ~hints ~(admit @ local) operations =
  let n = Iarray.length operations in
  if n > Admission.max_sites then None
  else
    let table = create hints and counts = Array.make n 0 in
    let uses =
      Iarray.map
        (function
          | None -> None
          | Some (left, right) -> select table counts ~left ~right)
        operations
    in
    if price counts table.next admit then Some uses
    else
      Some
        (Iarray.map
           (function Some u when counts.(u.guard) = 0 -> None | site -> site)
           uses)

(* Forcing is inert on a bare rigid. Both calls to [same_atom] take
   their physical-identity branch, then [level_make] returns that input.
   Distinct rigid blocks with the same identifier still cost two ticks. *)
let[@zero_alloc] holds left right =
  left == right && match left with Term.VRigid (_, []) -> true | _ -> false

let emit_guard use =
  Printf.sprintf
    "(_a%d == _a%d && match _a%d with Term.VRigid (_,[]) -> true | _ -> false)"
    use.left use.right use.left

(* A shared list would change the [xs == ys] branch and step count in
   [Unify.matching_captures]. Only the immutable element can be shared. *)
let successor_atom = function
  | Term.VRigid (_, []) as input -> This (input, 1)
  | _ -> Null

let emit_binding use =
  if use.bind then
    Printf.sprintf
      "let inc%d = match _a%d with Term.VRigid (_,[]) as x -> This (x,1) | _ \
       -> Null in\n"
      use.slot use.slot
  else ""

(* Keep each fresh list tied to this use even under simplification of
   repeated constructors. [opaque_identity] leaves the pair itself intact. *)
let emit_successor use ~fallback =
  Printf.sprintf
    "(match inc%d with This atom -> Term.VLevel (0,[Sys.opaque_identity atom]) \
     | Null -> (%s))"
    use.slot fallback
