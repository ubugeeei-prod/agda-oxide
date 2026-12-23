module Plan = Nat_jit.Plan
module State = Nat_erased_state

let refuse, natural, word, emit = State.(refuse, natural, word, emit)

(* {1 Reading a stride} *)

let changed name =
  name
  ^ " changes a parameter or skips a predecessor in its recursive call, which \
     needs another fold schedule"

(* The argument of a recursive call that moves a parameter by a stride:
   [x + y] or [x ∸ y] with a fixed [y], [y + x] with a fixed [y], [x + n],
   [x ∸ n] or [n + x] with a positive literal, or [suc] applied n times.
   Return the moved local and the stride. *)
let update ~spend name fixed (e : Erase.expr) =
  let mismatch () = refuse (changed name) in
  let literal digits =
    match natural digits with
    | n when n > 0 -> Plan.Literal n
    | _ -> mismatch ()
  in
  let right (op : Erase.primitive) step : State.stride =
    match op with
    | Nat_add -> Increase step
    | Nat_sub -> Decrease step
    | _ -> mismatch ()
  in
  match e with
  | Primitive (((Nat_add | Nat_sub | Nat_mul) as op), [ Local j; Local k ]) -> (
      spend ();
      match fixed k with
      | Some step -> (j, right op step)
      | None -> (
          if op <> Nat_add then mismatch ();
          match fixed j with
          | Some step -> (k, State.Increase step)
          | None -> mismatch ()))
  | Primitive
      (((Nat_add | Nat_sub | Nat_mul) as op), [ Local j; Literal (Natural n) ])
    ->
      spend ();
      (j, right op (literal n))
  | Primitive (op, [ Literal (Natural n); Local j ]) ->
      spend ();
      if op <> Nat_add then mismatch ();
      (j, State.Increase (literal n))
  | _ ->
      let rec count n (e : Erase.expr) =
        match e with
        | Construct (Natural_suc, [ e ]) ->
            spend ();
            count (n + 1) e
        | Local j when n > 0 -> (j, State.Increase (Plan.Literal n))
        | _ -> mismatch ()
      in
      count 0 e

(* How a call with [args] changes each parameter, whose values are
   [arguments]. The parameter at [position] is the one the fold descends. *)
let of_call name ~position ~arguments (args : Erase.expr list) =
  let strides = Array.make (Array.length arguments) State.Unchanged in
  let numbered = List.mapi (fun i arg -> (i, arg)) args in
  (* A stride given by a local is fixed when the call passes that local
     unchanged at another position. The last such position gives its value. *)
  let fixed local =
    let passes (i, (arg : Erase.expr)) =
      match arg with Local l -> l = local && i <> position | _ -> false
    in
    Option.map
      (fun (i, _) -> word arguments.(i))
      (List.find_opt passes (List.rev numbered))
  in
  List.iter
    (fun (i, (arg : Erase.expr)) ->
      match arg with
      | Local _ | Construct (Boolean_constructor _, []) | Literal (Boolean _) ->
          ()
      | _ when i = position -> refuse (changed name)
      | _ -> strides.(i) <- snd (update ~spend:ignore name fixed arg))
    numbered;
  strides

(* {1 Moving a parameter} *)

let distance st product step depth =
  match step with Plan.Literal 1 -> depth | _ -> emit st product step depth

(* Recover a decreasing parameter from its original value. Once
   subtraction reaches zero the terminal value alone loses the distance. *)
let decrease st start step depth =
  emit st Minus start (distance st Capped_product step depth)
