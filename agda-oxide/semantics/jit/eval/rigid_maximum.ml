let max_inputs = 32

let observe env =
  if List.compare_length_with env max_inputs > 0 then [::]
  else
    let hint = function Term.VRigid (k, []) -> k | _ -> -1 in
    Iarray.of_list (List.map hint env)

type t = { hints : int iarray; rows : int array array; mutable next : int }
type use = { left : int; right : int; guard : int; first : bool }

let create hints =
  let n = Iarray.length hints in
  if n > max_inputs then { hints = [::]; rows = [||]; next = 0 }
  else { hints; rows = Array.make n [||]; next = 0 }

let select table ~left ~right =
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
    Some { left; right; guard = row.(j - i); first })

(* Group before emitting any code. A later use can pay for an earlier
   one. Retain neither the recording nor the pricing callback. *)
let plan ~hints ~(admit @ local) operations =
  let n = Iarray.length operations in
  if n > Admission.max_sites then None
  else
    let table = create hints in
    let counts = Array.make n 0 in
    let uses =
      Iarray.map
        (function
          | None -> None
          | Some (left, right) ->
              let site = select table ~left ~right in
              (match site with
              | None -> ()
              | Some u -> counts.(u.guard) <- counts.(u.guard) + 1);
              site)
        operations
    in
    let rejected = ref false in
    for i = 0 to table.next - 1 do
      if not (admit ~uses:counts.(i)) then (
        rejected := true;
        counts.(i) <- 0)
    done;
    if not !rejected then Some uses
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
