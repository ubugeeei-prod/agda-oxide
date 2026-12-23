module Ir = Erase_ir

type string_fold = {
  head : int option;
  tail : int;
  on_nil : Ir.stmt;
  on_cons : Ir.stmt;
}

(* {1 Uses of a local} *)

let rec mentions_expr index (e : Ir.expr) =
  match e with
  | Ir.Local i -> i = index
  | _ -> List.exists (mentions_expr index) (Ir.operands e)

(* Whether a statement tests [index] itself. *)
let splits_on index (s : Ir.stmt) =
  match s with
  | Ir.Switch { scrutinee; _ } | Ir.Literal_switch { scrutinee; _ } ->
      scrutinee = index
  | _ -> false

let rec mentions index s =
  splits_on index s
  || List.exists (mentions_expr index) (Ir.expressions s)
  || List.exists (mentions index) (Ir.continuations s)

(* The statement mentions [index] only as the first argument of [Again], and
   every [Again] passes it there. *)
let rec tail_only index (s : Ir.stmt) =
  let unmentioned = List.for_all (fun e -> not (mentions_expr index e)) in
  match s with
  | Ir.Again (Ir.Local first :: rest) -> first = index && unmentioned rest
  | Ir.Again _ -> false
  | _ ->
      (not (splits_on index s))
      && unmentioned (Ir.expressions s)
      && List.for_all (tail_only index) (Ir.continuations s)

let rec has_again (s : Ir.stmt) =
  match s with
  | Ir.Again _ -> true
  | _ -> List.exists has_again (Ir.continuations s)

(* {1 Folds over the characters of a string} *)

(* The arms of [nil] and [cons], when they are the only two. *)
let list_arms ~nil ~cons (arms : Ir.arm list) =
  match arms with
  | [ a; b ] when a.tag = nil && b.tag = cons -> Some (a, b)
  | [ b; a ] when a.tag = nil && b.tag = cons -> Some (a, b)
  | _ -> None

let string_fold ~nil ~cons (d : Ir.definition) =
  match (d.parameters, d.body) with
  | ( list :: _,
      Ir.Switch { scrutinee; kind = Ir.Tagged_switch; arms; default = None; _ }
    )
    when scrutinee = list -> (
      match list_arms ~nil ~cons arms with
      | None -> None
      | Some (nil_arm, cons_arm) -> (
          let bound field =
            List.find_map
              (fun (local, name) ->
                if String.equal name field then Some local else None)
              cons_arm.binds
          in
          let binds_list_fields =
            nil_arm.binds = []
            && List.for_all
                 (fun (_, name) ->
                   String.equal name "f0" || String.equal name "f1")
                 cons_arm.binds
          in
          match bound "f1" with
          | Some tail
            when binds_list_fields
                 && (not (has_again nil_arm.body))
                 && tail_only tail cons_arm.body
                 && (not (mentions list nil_arm.body))
                 && not (mentions list cons_arm.body) ->
              Some
                {
                  head = bound "f0";
                  tail;
                  on_nil = nil_arm.body;
                  on_cons = cons_arm.body;
                }
          | _ -> None))
  | _ -> None
