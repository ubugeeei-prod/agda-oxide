(* Whether the code refers to the definition [id]. *)
let rec mentions id (e : Erase.expr) =
  match e with
  | (Call (callee, _) | Constant callee) when callee = id -> true
  | _ -> List.exists (mentions id) (Erase.operands e)

let rec statement_calls id s =
  List.exists (mentions id) (Erase.expressions s)
  || List.exists (statement_calls id) (Erase.continuations s)

let calls_itself (d : Erase.definition) = statement_calls d.id d.body

(* The arguments of every call of [id], in evaluation order. *)
let rec arguments id (e : Erase.expr) =
  let inner = List.concat_map (arguments id) (Erase.operands e) in
  match e with
  | Call (callee, args) when callee = id -> args :: inner
  | _ -> inner

let rec statement_arguments id s =
  List.concat_map (arguments id) (Erase.expressions s)
  @ List.concat_map (statement_arguments id) (Erase.continuations s)

(* The arguments of the first call of [id] before any split. *)
let rec first_arguments id (s : Erase.stmt) =
  match s with
  | Return e -> List.nth_opt (arguments id e) 0
  | Let (_, e, rest) -> (
      match arguments id e with
      | args :: _ -> Some args
      | [] -> first_arguments id rest)
  | Switch _ | Literal_switch _ | Again _ | Unreachable -> None

(* A clause that splits again only on Booleans, as a step must. *)
let rec single (s : Erase.stmt) =
  match s with
  | Return _ -> true
  | Let _ | Switch { kind = Boolean_switch; _ } ->
      List.for_all single (Erase.continuations s)
  | Switch _ | Literal_switch _ | Again _ | Unreachable -> false
