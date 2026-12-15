type binary =
  | Add
  | Sub
  | Mul
  | And
  | Or
  | Xor
  | Unsigned_mul_high
  | Unsigned_div
  | Unsigned_rem
  | Natural_div
  | Natural_rem

type comparison = Equal | Not_equal | Signed_less | Unsigned_less

exception Error of string

type t = {
  max_words : int;
  mutable words : int;
  mutable count : int;
  mutable functions : func list;
}

and func = {
  owner : t;
  id : int;
  parameters : int;
  mutable values : int;
  mutable blocks : block list;
  mutable block_count : int;
}

and block = {
  func : func;
  id : int;
  parameters : int array;
  mutable instructions : int list list;
  mutable instruction_count : int;
  mutable terminated : bool;
}

and value = { func : func; id : int }

let fail message = raise (Error message)

let create ?(max_words = 1_000_000) () =
  if max_words < 4 || max_words > 1_000_000 then
    invalid_arg "Cranelift.create: word limit must be between 4 and 1000000";
  { max_words; words = 4; count = 0; functions = [] }

let reserve owner count =
  if count > owner.max_words - owner.words then
    fail "Cranelift command buffer limit exceeded";
  owner.words <- owner.words + count

let declare owner ~parameters =
  if parameters < 0 || parameters > 64 then
    invalid_arg "Cranelift.declare: parameter count must be between 0 and 64";
  if owner.count = 4096 then fail "Cranelift function limit exceeded";
  reserve owner 4;
  let func =
    {
      owner;
      id = owner.count;
      parameters;
      values = 0;
      blocks = [];
      block_count = 0;
    }
  in
  owner.count <- owner.count + 1;
  owner.functions <- func :: owner.functions;
  func

let fresh func =
  let id = func.values in
  func.values <- id + 1;
  id

let block func ~parameters =
  if parameters < 0 || parameters > 65 then
    invalid_arg "Cranelift.block: parameter count must be between 0 and 65";
  if func.block_count = 4096 then fail "Cranelift block limit exceeded";
  reserve func.owner (2 + parameters);
  let parameters = Array.init parameters (fun _ -> fresh func) in
  let block =
    {
      func;
      id = func.block_count;
      parameters;
      instructions = [];
      instruction_count = 0;
      terminated = false;
    }
  in
  func.block_count <- func.block_count + 1;
  func.blocks <- block :: func.blocks;
  (block, Array.map (fun id -> { func; id }) parameters)

let operand block (value : value) =
  if value.func != block.func then
    fail "Cranelift value belongs to another function";
  value.id

let append block words =
  if block.terminated then fail "Cranelift block is already terminated";
  reserve block.func.owner (List.length words);
  block.instructions <- words :: block.instructions;
  block.instruction_count <- block.instruction_count + 1

let result block words =
  let id = block.func.values in
  append block (List.hd words :: id :: List.tl words);
  ignore (fresh block.func);
  { func = block.func; id }

let iconst block number = result block [ 0; number ]

let binary block operation left right =
  let opcode =
    match operation with
    | Add -> 1
    | Sub -> 2
    | Mul -> 3
    | And -> 4
    | Or -> 5
    | Xor -> 6
    | Unsigned_mul_high -> 12
    | Unsigned_div -> 13
    | Unsigned_rem -> 14
    | Natural_div -> 15
    | Natural_rem -> 16
  in
  result block [ opcode; operand block left; operand block right ]

let compare block condition left right =
  let code =
    match condition with
    | Equal -> 0
    | Not_equal -> 1
    | Signed_less -> 2
    | Unsigned_less -> 3
  in
  result block [ 7; code; operand block left; operand block right ]

let select block condition ~yes ~no =
  result block
    [ 19; operand block condition; operand block yes; operand block no ]

(* The arena base must be the entry's second parameter. The bridge checks
   it and masks every offset to the arena (decision 1338). *)
let load block ~arena offset =
  result block [ 17; operand block arena; operand block offset ]

let store block ~arena ~condition offset stored =
  append block
    [
      18;
      operand block arena;
      operand block condition;
      operand block offset;
      operand block stored;
    ]

let call block callee arguments =
  if callee.owner != block.func.owner then
    fail "Cranelift callee belongs to another module";
  if Array.length arguments <> callee.parameters then
    fail "Cranelift call arity mismatch";
  result block
    (8 :: callee.id :: Array.length arguments
    :: Array.to_list (Array.map (operand block) arguments))

let target block destination =
  if block.func != destination.func then
    fail "Cranelift branch belongs to another function"

let jump block destination arguments =
  target block destination;
  if Array.length arguments <> Array.length destination.parameters then
    fail "Cranelift jump arity mismatch";
  append block
    (9 :: destination.id :: Array.length arguments
    :: Array.to_list (Array.map (operand block) arguments));
  block.terminated <- true

let branch block condition ~yes ~no =
  target block yes;
  target block no;
  if Array.length yes.parameters <> 0 || Array.length no.parameters <> 0 then
    fail "Cranelift conditional targets must have no parameters";
  append block [ 10; operand block condition; yes.id; no.id ];
  block.terminated <- true

let return block value =
  append block [ 11; operand block value ];
  block.terminated <- true

external compile : int -> int array -> int * string @@ portable
  = "agx_cranelift_compile"

let commands owner entry ~parameters =
  if entry.owner != owner then fail "Cranelift entry belongs to another module";
  if entry.parameters <> parameters then
    fail
      (match parameters with
      | 0 -> "Cranelift entry must have no parameters"
      | 1 -> "Cranelift unary entry must have one parameter"
      | _ -> "Cranelift arena entry must have two parameters");
  let words = Array.make owner.words 0 in
  let cursor = ref 0 in
  let put word =
    words.(!cursor) <- word;
    incr cursor
  in
  List.iter put [ 1; owner.count; entry.id; owner.words ];
  List.iter
    (fun func ->
      List.iter put [ func.parameters; func.values; func.block_count; 0 ];
      List.iter
        (fun block ->
          if not block.terminated then fail "Cranelift block has no terminator";
          put (Array.length block.parameters);
          put block.instruction_count;
          Array.iter put block.parameters;
          List.iter (List.iter put) (List.rev block.instructions))
        (List.rev func.blocks))
    (List.rev owner.functions);
  assert (!cursor = owner.words);
  words

let invoke mode ~parameters owner entry =
  let status, bytes = compile mode (commands owner entry ~parameters) in
  if status <> 0 then fail bytes;
  bytes

let object_code owner ~entry = invoke 1 ~parameters:0 owner entry
let dump owner ~entry = invoke 2 ~parameters:0 owner entry
let unary_object owner ~entry = invoke 4 ~parameters:1 owner entry
let unary_dump owner ~entry = invoke 5 ~parameters:1 owner entry

(* An arena holds 16 bytes to 1 GiB, a power of two. The mode word carries
   its log2 in bits 8 to 13. *)
let arena_mode mode bytes =
  if bytes < 16 || bytes > 1 lsl 30 || bytes land (bytes - 1) <> 0 then
    invalid_arg "Cranelift arena size must be a power of two from 16 to 2^30";
  let rec log n = if n = 1 then 0 else 1 + log (n lsr 1) in
  mode lor (log bytes lsl 8)

let arena_object owner ~entry ~bytes =
  invoke (arena_mode 4 bytes) ~parameters:2 owner entry

let arena_dump owner ~entry ~bytes =
  invoke (arena_mode 5 bytes) ~parameters:2 owner entry

type unary : value mod contended portable

external materialize : int array -> unary option * string @@ portable
  = "agx_cranelift_unary"

let unary owner ~entry =
  if owner.words > 16_384 then fail "native unary command buffer limit exceeded";
  match materialize (commands owner entry ~parameters:1) with
  | code, "" -> code
  | _, message -> fail message

external invoke_unary : unary -> int -> int @@ portable
  = "agx_cranelift_unary_call"
[@@noalloc]

type arena =
  (char, Bigarray.int8_unsigned_elt, Bigarray.c_layout) Bigarray.Array1.t

external materialize_arena : int array -> int -> int -> unary option * string
  @@ portable = "agx_cranelift_arena_unary"

let arena_unary owner ~entry ~bytes =
  if owner.words > 16_384 then fail "native unary command buffer limit exceeded";
  let mode = arena_mode 3 bytes in
  match materialize_arena (commands owner entry ~parameters:2) mode bytes with
  | code, "" -> code
  | _, message -> fail message

external invoke_arena : unary -> int -> arena -> int @@ portable
  = "agx_cranelift_arena_call"
[@@noalloc]

external code_size : unary -> int @@ portable = "agx_cranelift_unary_size"
[@@noalloc]
