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

let call (state : Emit.t) operands emit =
  let program = state.native.program in
  let parameters = Array.length operands in
  let entry = Cranelift.declare program ~parameters in
  let block, slots = Cranelift.block entry ~parameters in
  let code = { Emit.native = { program; entry }; block } in
  let result : Terms.natural_value = emit code slots in
  Cranelift.return block result.#code;
  #{ result with code = Cranelift.call state.block entry operands }

let lower_into program kind checked ~entry =
  let native, block = create_in program in
  let state = { Emit.native; block } in
  let emit =
    match kind with
    | Scalar.Bool_result -> Terms.boolean
    | Nat_result -> Terms.natural_with_calls ~call
  in
  let result = emit state checked ~entry in
  Cranelift.return state.block result;
  native

let lower kind checked ~entry =
  lower_into (Cranelift.create ~max_words:8_192 ()) kind checked ~entry
