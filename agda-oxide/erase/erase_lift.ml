module Ir = Erase_ir
module Locals = Set.Make (Int)

let rec free (e : Ir.expr) =
  match e with
  | Ir.Local index -> Locals.singleton index
  | Ir.Lambda (bound, body) -> Locals.remove bound (free body)
  | _ ->
      List.fold_left
        (fun found operand -> Locals.union found (free operand))
        Locals.empty (Ir.operands e)

(* The definitions that lambdas became, across the whole program. *)
type lifted = { mutable next : int; mutable reversed : Ir.definition list }

let add lifted ~agda_name ~parameters body =
  let id = lifted.next in
  lifted.next <- id + 1;
  let definition : Ir.definition =
    { id; agda_name; parameters; body = Ir.Return body; loops = false }
  in
  lifted.reversed <- definition :: lifted.reversed;
  id

(* [lambda] turns a parameter and a lifted body into a closure. *)
let rec expr ~lambda (e : Ir.expr) : Ir.expr =
  let lift = expr ~lambda in
  match e with
  | Ir.Local _ | Ir.Erased | Ir.Literal _ | Ir.Constant _ | Ir.Foreign _ -> e
  | Ir.Call (id, args) -> Ir.Call (id, List.map lift args)
  | Ir.Apply (fn, args) -> (
      (* A lambda applied on the spot becomes a direct call. *)
      match (lift fn, List.map lift args) with
      | Ir.Closure (id, captured), first :: rest ->
          let call = Ir.Call (id, captured @ [ first ]) in
          if rest = [] then call else Ir.Apply (call, rest)
      | fn, args -> Ir.Apply (fn, args))
  | Ir.Construct (shape, args) -> Ir.Construct (shape, List.map lift args)
  | Ir.Primitive (op, args) -> Ir.Primitive (op, List.map lift args)
  | Ir.Closure (id, args) -> Ir.Closure (id, List.map lift args)
  | Ir.Field (record, index, name) -> Ir.Field (lift record, index, name)
  | Ir.If (condition, yes, no, written) ->
      Ir.If (lift condition, lift yes, lift no, written)
  | Ir.Lazy_record (names, values) ->
      Ir.Lazy_record (names, Array.map lift values)
  | Ir.Lambda (bound, body) -> lambda bound (lift body)

let rec stmt ~lambda (s : Ir.stmt) : Ir.stmt =
  let lift = expr ~lambda and lift_stmt = stmt ~lambda in
  match s with
  | Ir.Return e -> Ir.Return (lift e)
  | Ir.Let (index, e, rest) -> Ir.Let (index, lift e, lift_stmt rest)
  | Ir.Switch switch ->
      let arm (arm : Ir.arm) = { arm with body = lift_stmt arm.body } in
      Ir.Switch
        {
          switch with
          arms = List.map arm switch.arms;
          default = Option.map lift_stmt switch.default;
        }
  | Ir.Literal_switch switch ->
      let arm (value, body) = (value, lift_stmt body) in
      Ir.Literal_switch
        {
          switch with
          arms = List.map arm switch.arms;
          default = lift_stmt switch.default;
        }
  | Ir.Again args -> Ir.Again (List.map lift args)
  | Ir.Unreachable -> Ir.Unreachable

(* The lambdas of a definition are numbered from its innermost first. *)
let definition lifted (d : Ir.definition) =
  let count = ref 0 in
  let lambda bound body =
    let captured = Locals.elements (Locals.remove bound (free body)) in
    incr count;
    let id =
      add lifted
        ~agda_name:(d.agda_name ^ "-λ" ^ string_of_int !count)
        ~parameters:(captured @ [ bound ]) body
    in
    Ir.Closure (id, List.map (fun index -> Ir.Local index) captured)
  in
  { d with body = stmt ~lambda d.body }

let lift (program : Ir.program) =
  let last =
    List.fold_left
      (fun last (d : Ir.definition) -> max last d.id)
      (-1) program.definitions
  in
  let lifted = { next = last + 1; reversed = [] } in
  let definitions = List.map (definition lifted) program.definitions in
  { program with definitions = definitions @ List.rev lifted.reversed }
