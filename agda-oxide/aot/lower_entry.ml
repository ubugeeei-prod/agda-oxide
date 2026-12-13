type t = { program : Cranelift.t; entry : Cranelift.func }

let create_in program =
  let entry = Cranelift.declare program ~parameters:0 in
  let block, _ = Cranelift.block entry ~parameters:0 in
  ({ program; entry }, block)

let create () = create_in (Cranelift.create ~max_words:8_192 ())

let backend operation native =
  try Ok (operation native.program ~entry:native.entry)
  with Cranelift.Error message -> Error message

let object_code native = backend Cranelift.object_code native
let dump native = backend Cranelift.dump native

module Emit = struct
  type nonrec t = { native : t; mutable block : Cranelift.block }
  type value = Cranelift.value

  let literal state number = Cranelift.iconst state.block number

  let binary state op ~magnitude:_ left right =
    let op =
      match op with
      | Scalar.Plus -> Cranelift.Add
      | Minus -> Cranelift.Sub
      | Times -> Cranelift.Mul
    in
    Cranelift.binary state.block op left right

  let branch state input ~yes ~no =
    let entry = state.native.entry in
    let yes_block, _ = Cranelift.block entry ~parameters:0 in
    let no_block, _ = Cranelift.block entry ~parameters:0 in
    Cranelift.branch state.block input ~yes:yes_block ~no:no_block;
    state.block <- yes_block;
    let yes = yes () in
    let yes_exit = state.block in
    state.block <- no_block;
    let no = no () in
    let no_exit = state.block in
    let join, result = Cranelift.block entry ~parameters:1 in
    Cranelift.jump yes_exit join [| yes |];
    Cranelift.jump no_exit join [| no |];
    state.block <- join;
    result.(0)
end

module Terms = Scalar.Make (Emit)

(* Check the entire reachable first-order program, including both arms of
   each case, before specializing a call. A self edge stays finite in this
   representation. All other references must point to earlier definitions. *)
module Natural = struct
  type expression =
    | Literal of int
    | Variable of int
    | Successor of expression
    | Arithmetic of Scalar.arithmetic * expression * expression
    | Call of target * expression list

  and target = Self | Earlier of tree

  and tree =
    | Return of expression
    | Bind of tree
    | Alias of int * tree
    | Split of int * tree * tree

  let charge remaining n =
    if !remaining < n then raise_notrace (Scalar.Refused Scalar.Resource_limit);
    remaining := !remaining - n

  let admit checked entry =
    let datatype, body = Scalar.natural_body checked entry in
    let layout = Scalar.natural_layout checked datatype in
    let remaining = ref 256 in
    let rec term owner size expr =
      charge remaining 1;
      match expr with
      | Core.Lit (Core.Nat n) when n >= 0 -> Literal n
      | Core.Con id when id = layout.zero -> Literal 0
      | Core.App (Core.Con id, arg) when id = layout.suc ->
          Successor (term owner size arg)
      | Core.Var index when index >= 0 && index < size -> Variable index
      | Core.Def id ->
          Scalar.earlier ~owner id;
          let result, body = Scalar.natural_body checked id in
          if result <> datatype then
            Scalar.unsupported "expected a natural definition";
          term id 0 body
      | Core.App (head, arg) -> application owner size head [ arg ] 1
      | _ -> Scalar.unsupported "unsupported natural expression"
    and application owner size head args arity =
      match head with
      | Core.App (head, arg) when arity < 64 ->
          charge remaining 1;
          application owner size head (arg :: args) (arity + 1)
      | Core.Def id -> (
          if id <> owner then Scalar.earlier ~owner id;
          match (Scalar.definition checked id, args) with
          | (_, Core.Function { builtin = Some _; _ }), [ x; y ] ->
              let op = Scalar.arithmetic checked datatype id in
              Arithmetic (op, term owner size x, term owner size y)
          | _ ->
              let tree = Scalar.natural_function checked ~datatype ~arity id in
              let target =
                if id = owner then Self else Earlier (branch id 0 arity tree)
              in
              Call (target, List.map (term owner size) args))
      | _ ->
          Scalar.unsupported
            "expected a first-order natural call with at most 64 arguments"
    (* Slots count from the oldest binding. Variables count from the newest.
       A successor introduces its predecessor before more arguments arrive. *)
    and branch owner size pending tree =
      charge remaining 1;
      match tree with
      | Core.Body body when pending = 0 -> Return (term owner size body)
      | Core.Bind rest when pending > 0 ->
          Bind (branch owner (size + 1) (pending - 1) rest)
      | Core.Bound (Core.Var i, rest) when i >= 0 && i < size ->
          Alias (i, branch owner (size + 1) pending rest)
      | Core.Split
          {
            slot;
            data;
            branches = [: Some (0, zero); Some (1, suc) :];
            index_refinements = None;
          }
        when data = datatype && slot >= 0 && slot < size ->
          Split
            ( size - 1 - slot,
              branch owner size pending zero,
              branch owner (size + 1) pending suc )
      | _ ->
          Scalar.unsupported
            "expected a saturated natural function with exhaustive constructor \
             splits"
    in
    term entry 0 body

  type value = { operand : Terms.natural_value }
  type frame = { body : tree; parameters : value array; code : Emit.t }

  let decreasing previous next =
    let rec loop i =
      i < Array.length previous
      &&
      let a = previous.(i).operand.#magnitude in
      let b = next.(i).operand.#magnitude in
      b < a || (b = a && loop (i + 1))
    in
    Array.length previous = Array.length next && loop 0

  (* Each direct call has one closed argument tuple. Give it a private function
     with I64 parameters and specialize its case tree to their magnitudes.
     No callee value escapes: the caller sees only a call result. *)
  let lower (code : Emit.t) checked ~entry =
    let expression = admit checked entry in
    let remaining = ref 256 in
    let rec term frame env expr : Terms.natural_value =
      charge remaining 1;
      match expr with
      | Literal n -> Terms.literal frame.code n
      | Variable i -> (List.nth env i).operand
      | Successor arg ->
          let operand = term frame env arg in
          Terms.emit_binary frame.code Scalar.Plus operand
            (Terms.literal frame.code 1)
      | Arithmetic (op, x, y) ->
          charge remaining 1;
          let left = term frame env x in
          let right = term frame env y in
          Terms.emit_binary frame.code op left right
      | Call (target, args) ->
          let arity = List.length args in
          charge remaining (arity - 1);
          let inputs =
            Array.of_list
              (List.map (fun arg -> { operand = term frame env arg }) args)
          in
          let body =
            match target with
            | Earlier body -> body
            | Self ->
                if not (decreasing frame.parameters inputs) then
                  Scalar.unsupported "recursive natural arguments must decrease";
                frame.body
          in
          let program = frame.code.native.program in
          let entry = Cranelift.declare program ~parameters:arity in
          let block, slots = Cranelift.block entry ~parameters:arity in
          let code = { Emit.native = { program; entry }; block } in
          let parameters =
            Array.mapi
              (fun i input ->
                { operand = #{ input.operand with code = slots.(i) } })
              inputs
          in
          let result = branch { body; parameters; code } [] 0 body in
          Cranelift.return block result.#code;
          let operands = Array.map (fun arg -> arg.operand.#code) inputs in
          #{ result with code = Cranelift.call frame.code.block entry operands }
    and branch frame env next tree : Terms.natural_value =
      charge remaining 1;
      match tree with
      | Return body -> term frame env body
      | Bind rest ->
          branch frame (frame.parameters.(next) :: env) (next + 1) rest
      | Alias (i, rest) -> branch frame (List.nth env i :: env) next rest
      | Split (i, zero, suc) ->
          let n = (List.nth env i).operand in
          if n.#magnitude = 0 then branch frame env next zero
          else
            let operand =
              Terms.emit_binary frame.code Scalar.Minus n
                (Terms.literal frame.code 1)
            in
            branch frame ({ operand } :: env) next suc
    in
    (term { body = Return expression; parameters = [||]; code } [] expression)
      .#code
end

let lower_into program kind checked ~entry =
  let native, block = create_in program in
  let state = { Emit.native; block } in
  let emit =
    match kind with
    | Scalar.Bool_result -> Terms.boolean
    | Nat_result -> Natural.lower
  in
  let result = emit state checked ~entry in
  Cranelift.return state.block result;
  native

let lower kind checked ~entry =
  lower_into (Cranelift.create ~max_words:8_192 ()) kind checked ~entry
