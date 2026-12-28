module Plan = Nat_jit_plan
module Fold = Nat_jit_fold

type front_end = Check.t -> entry:int -> (Plan.t, Scalar.error) result

(* The arena holds 16 bytes to 1 GiB, a power of two, with the scratch word
   at offset 0. Allocation starts at offset 8. *)
let default_arena = 1 lsl 20
let maximum_arena = 1 lsl 30

let valid_arena bytes =
  bytes >= 16 && bytes <= maximum_arena && bytes land (bytes - 1) = 0

let arena_exhausted = Scalar.Limit "natural arena exhausted"
let reentries = Plan.reentries
let exhausted = Scalar.Limit "natural recursion budget exhausted"

(* A Boolean is the word 0 or 1 (decision 1317). The layout check
   refuses Booleans with active constructor rewrites. *)
let is_boolean checked d =
  match Scalar.boolean_layout checked d with
  | _ -> true
  | exception Scalar.Refused _ -> false

type t = { plan : Plan.t; arena : int; specialize : bool }

let[@inline always] operand registers input (operand : Plan.operand) =
  match operand with
  | Input -> input
  | Literal n -> n
  | Register i -> registers.(i)

(* The portable arena. [top] is the next free byte offset, starting after
   the scratch word, and every access masks its offset as in the object ABI. *)
type heap = { mutable top : int; words : int array; mask : int }

exception Memory_exhausted

let heap bytes = { top = 8; words = Array.make (bytes / 8) 0; mask = bytes - 8 }
let no_heap () = { top = 8; words = [||]; mask = 0 }

let rec evaluate registers heap input (body : Plan.block) =
  let get value = operand registers input value in
  for i = 0 to Array.length body.steps - 1 do
    match body.steps.(i) with
    | Allocate { dst; tag; fields } ->
        let words = Array.length fields + 1 in
        let cell = heap.top in
        if cell + (8 * words) > 8 * Array.length heap.words then
          raise_notrace Memory_exhausted;
        heap.words.(cell / 8) <- tag;
        Array.iteri
          (fun j field -> heap.words.((cell / 8) + 1 + j) <- get field)
          fields;
        heap.top <- cell + (8 * words);
        registers.(dst) <- cell
    | Load { dst; cell; index } ->
        registers.(dst) <-
          heap.words.((get cell + (8 * index)) land heap.mask / 8)
    | Repeat { dst; base; args } ->
        let n = Array.length args in
        for j = 0 to n - 1 do
          registers.(base + n + j) <- get args.(j)
        done;
        registers.(dst) <- -1
    | Split { dst; test; zero; successor } ->
        let arm = if get test = 0 then zero else successor in
        registers.(dst) <- evaluate registers heap input arm
    | Binary { dst; op; left; right } ->
        let x = get left and y = get right in
        registers.(dst) <-
          (match op with
          | Bit_and -> x land y
          | Plus -> Term.checked_add x y
          | Minus -> max 0 (x - y)
          | Difference -> x - y
          | Index_sum -> x + y
          (* On the selected path both operands are naturals. The largest
             natural has the successor 2^62, which exceeds every dividend. *)
          | Equal -> if x = y then 1 else 0
          | Less -> if x < y then 1 else 0
          | Quotient -> if y = max_int then 0 else x / (y + 1)
          | Remainder -> if y = max_int then x else x mod (y + 1)
          | Times | Bounded_product | Capped_product ->
              if x <> 0 && y > max_int / x then
                if op = Capped_product then max_int
                else raise (Term.Resource_exhausted Term.Literal)
              else x * y)
  done;
  get body.output

let rec iterate specialize registers heap input (body : Plan.code) base width
    remaining =
  let #(result, remaining) =
    match body with
    (* A single split whose result is returned has no later reader
       of its destination. Dispatch directly to the chosen arm. *)
    | Straight
        {
          steps = [| Split { dst; test; zero; successor } |];
          output = Register i;
        }
      when i = dst ->
        let arm =
          if operand registers input test = 0 then zero else successor
        in
        #(evaluate registers heap input arm, remaining)
    | Straight step -> #(evaluate registers heap input step, remaining)
    | Loop _ -> execute specialize registers heap input remaining body
  in
  if result <> -1 then #(result, remaining)
  else if remaining = 0 then #(-2, 0)
  else (
    (* The short tuples used for folds and accumulators fit a few
       register moves. Current and next state never overlap. *)
    if width <= 4 then
      for i = 0 to width - 1 do
        registers.(base + i) <- registers.(base + width + i)
      done
    else Array.blit registers (base + width) registers base width;
    iterate specialize registers heap input body base width (remaining - 1))

and execute specialize registers heap input fuel (code : Plan.code) =
  match code with
  | Straight body -> #(evaluate registers heap input body, fuel)
  | Loop { setup; base; initial; body; resume } -> (
      let #(result, left) =
        if evaluate registers heap input setup = 0 then #(0, fuel)
        else
          let width = Array.length initial in
          for i = 0 to width - 1 do
            registers.(base + i) <- operand registers input initial.(i)
          done;
          let fuel =
            if specialize then
              Fold.advance registers input ~base ~width ~fuel body
            else fuel
          in
          iterate specialize registers heap input body base width fuel
      in
      match resume with
      | Some (slot, suffix) when result >= 0 ->
          registers.(slot) <- result;
          execute specialize registers heap input left suffix
      | _ -> #(result, left))

(* Each input starts with an empty arena. Exhausting it returns -3. *)
let interpret registers heap { plan; specialize; _ } input =
  heap.top <- 8;
  match execute specialize registers heap input reentries plan.code with
  | #(result, _) -> result
  | exception Memory_exhausted -> -3

type kind = Natural | Boolean

(* Use the checker's reduction for closed type aliases. It leaves opaque
   names abstract and bounds the work before layout checking. *)
let unfold_type_alias checked name =
  match Scalar.definition checked name with
  | _, Term.Function _ -> (
      match Check.Hir.normal_form checked ~steps:1024 (Term.Def name) with
      | Some _ as value -> value
      | None -> raise (Scalar.Refused Scalar.Resource_limit))
  | _ -> None

let unfold_datatype checked name =
  match unfold_type_alias checked name with
  | Some (Term.VDef (datatype, [])) -> datatype
  | _ -> name

let unsupported_entry_type () =
  Scalar.unsupported "expected an explicit Nat → Nat or Nat → Bool entry"

(* A Nat → Bool entry returns the Boolean word, 0 or 1. *)
let unary_kind checked binder domain result =
  if not (Scalar.explicit binder) then unsupported_entry_type ();
  let datatype = unfold_datatype checked domain in
  ignore (Scalar.natural_layout checked datatype);
  let result =
    if result = domain then datatype else unfold_datatype checked result
  in
  if result = datatype then Natural
  else if is_boolean checked result then Boolean
  else unsupported_entry_type ()

let entry_result checked ~entry =
  match Scalar.definition checked entry with
  | Term.Pi (binder, Term.Def domain, Term.Def result), _ ->
      unary_kind checked binder domain result
  | signature, _ -> (
      match Check.Hir.pi_type checked ~steps:1024 signature with
      | Ok (Some (binder, Term.VDef (domain, []), Term.VDef (result, []))) ->
          unary_kind checked binder domain result
      | Ok _ -> unsupported_entry_type ()
      | Error `Exhausted -> raise (Scalar.Refused Scalar.Resource_limit))

let kind checked ~entry =
  try Ok (entry_result checked ~entry) with
  | Scalar.Refused (Scalar.Unsupported reason) ->
      Error (Scalar.Unsupported_entry reason)
  | Scalar.Refused Scalar.Resource_limit -> Error Scalar.visit_limit

let prepare ~(front_end : front_end) ?(native = true) ?(arena = default_arena)
    checked ~entry =
  if not (valid_arena arena) then
    Error (Scalar.Limit "expected a power-of-two arena from 16 bytes to 1 GiB")
  else
    match front_end checked ~entry with
    | Error _ as error -> error
    | Ok plan -> Ok { plan; arena; specialize = native }

let uses_arena ~(front_end : front_end) checked ~entry =
  Result.map (fun (plan : Plan.t) -> plan.heap) (front_end checked ~entry)

let scratch { plan; arena; _ } =
  let registers = Array.make plan.slots 0 in
  let heap = if plan.heap then heap arena else no_heap () in
  #(registers, heap)

let outcome result =
  if result = -2 then Error exhausted
  else if result = -3 then Error arena_exhausted
  else if result < 0 then Error Scalar.out_of_range
  else Ok result

let call program input =
  if input < 0 then
    Error (Scalar.Unsupported_entry "expected a natural argument")
  else
    try
      let #(registers, heap) = scratch program in
      outcome (interpret registers heap program input)
    with Term.Resource_exhausted Term.Literal -> Error Scalar.out_of_range

exception Failed of Scalar.error

(* Keep the input array intact on failure. Portable instructions write
   every register they read on the selected path before returning, so one
   scratch array and one arena suffice for the entire batch. *)
let batch program inputs =
  let count = Array.length inputs in
  if count = 0 || count > 4096 then
    Error (Scalar.Limit "expected 1 to 4096 natural inputs")
  else if Array.exists (fun n -> n < 0) inputs then
    Error (Scalar.Unsupported_entry "expected a natural argument")
  else
    try
      let output = Array.make count 0 in
      let record i result =
        match outcome result with
        | Ok value -> output.(i) <- value
        | Error error -> raise_notrace (Failed error)
      in
      let #(registers, heap) = scratch program in
      (match program.plan.code with
      | Loop _ when program.specialize && count >= 32 ->
          (* One batch has one checked plan and each input starts with
             fresh fuel and arena. Remember only successful positions.
             Collisions change the work, never the selected answer. *)
          let recent = Array.make 128 (-1) in
          for i = 0 to count - 1 do
            let input = inputs.(i) in
            let bucket = input land 127 in
            let prior = recent.(bucket) in
            if prior >= 0 && inputs.(prior) = input then
              output.(i) <- output.(prior)
            else (
              record i (interpret registers heap program input);
              recent.(bucket) <- i)
          done
      | _ ->
          for i = 0 to count - 1 do
            record i (interpret registers heap program inputs.(i))
          done);
      Ok output
    with
    | Failed error -> Error error
    | Term.Resource_exhausted Term.Literal -> Error Scalar.out_of_range

let code_size (_ : t) = 0
