(* An assignment is emitted exactly once per arithmetic or split node.
   Helpers refer to their argument registers, so neither duplication nor
   discarding an argument changes its admission or overflow checks. *)
type operand = Input | Literal of int | Register of int

(* Difference, Index_sum and Bounded_product are internal operations that fit
   on the selected path. Capped_product computes an internal distance
   for repeated natural subtraction, capped at the backend's limit. Source
   arithmetic always uses Minus and Times. Quotient and Remainder divide by
   the successor of their right operand, a natural. *)
type arithmetic =
  | Plus
  | Minus
  | Difference
  | Index_sum
  | Times
  | Bounded_product
  | Capped_product
  | Bit_and
  | Quotient
  | Remainder
  | Equal
  | Less

type instruction =
  | Binary of { dst : int; op : arithmetic; left : operand; right : operand }
  | Repeat of { dst : int; base : int; args : operand array }
  | Split of { dst : int; test : operand; zero : block; successor : block }
  (* A cell in the arena (decision 1338): a header word 2o + 1 for the
     constructor's ordinal o, then one word per field. [dst] receives the
     cell's byte offset. *)
  | Allocate of { dst : int; tag : int; fields : operand array }
  (* Word [index] of a cell, the header at 0 and the fields after it. *)
  | Load of { dst : int; cell : operand; index : int }

and block = { steps : instruction array; output : operand }

type code =
  | Straight of block
  | Loop of {
      setup : block;
      base : int;
      initial : operand array;
      body : code;
      resume : (int * code) option;
    }

(* [heap] is set when the code allocates or loads, so only such a plan
   takes an arena. *)
type plan = { slots : int; code : code; heap : bool }

(* Another front end, such as the erased one of decision 1354, builds the
   same plan, so both are checked against the same evaluator, emitter and
   budgets. *)
module Plan = struct
  type nonrec operand = operand = Input | Literal of int | Register of int

  type nonrec arithmetic = arithmetic =
    | Plus
    | Minus
    | Difference
    | Index_sum
    | Times
    | Bounded_product
    | Capped_product
    | Bit_and
    | Quotient
    | Remainder
    | Equal
    | Less

  type nonrec instruction = instruction =
    | Binary of { dst : int; op : arithmetic; left : operand; right : operand }
    | Repeat of { dst : int; base : int; args : operand array }
    | Split of { dst : int; test : operand; zero : block; successor : block }
    | Allocate of { dst : int; tag : int; fields : operand array }
    | Load of { dst : int; cell : operand; index : int }

  and block = block = { steps : instruction array; output : operand }

  type nonrec code = code =
    | Straight of block
    | Loop of {
        setup : block;
        base : int;
        initial : operand array;
        body : code;
        resume : (int * code) option;
      }

  type t = plan = { slots : int; code : code; heap : bool }
end

type front_end = Check.t -> entry:int -> (Plan.t, Scalar.error) result

(* The arena holds 16 bytes to 1 GiB, a power of two, with the scratch word
   at offset 0. Allocation starts at offset 8. *)
let default_arena = 1 lsl 20
let maximum_arena = 1 lsl 30

let valid_arena bytes =
  bytes >= 16 && bytes <= maximum_arena && bytes land (bytes - 1) = 0

let arena_exhausted = Scalar.Limit "natural arena exhausted"
let reentries = 4096
let exhausted = Scalar.Limit "natural recursion budget exhausted"

(* A Boolean is the word 0 or 1 (decision 1317). The layout check
   refuses Booleans with active constructor rewrites. *)
let is_boolean checked d =
  match Scalar.boolean_layout checked d with
  | _ -> true
  | exception Scalar.Refused _ -> false

type t =
  | Native of Cranelift.unary
  | Native_arena of Cranelift.unary * int
  | Portable of plan * int

let[@inline always] operand registers input = function
  | Input -> input
  | Literal n -> n
  | Register i -> registers.(i)

(* The portable arena. [top] is the next free byte offset, starting after
   the scratch word, and every access masks its offset like native code. *)
type heap = { mutable top : int; words : int array; mask : int }

exception Memory_exhausted

let heap bytes = { top = 8; words = Array.make (bytes / 8) 0; mask = bytes - 8 }
let no_heap () = { top = 8; words = [||]; mask = 0 }

let rec evaluate registers heap input body =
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
          | Plus -> Core.checked_add x y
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
                else raise (Core.Resource_exhausted Core.Literal)
              else x * y)
  done;
  get body.output

let rec iterate registers heap input body base width remaining =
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
    | Loop _ -> execute registers heap input remaining body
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
    iterate registers heap input body base width (remaining - 1))

and execute registers heap input fuel = function
  | Straight body -> #(evaluate registers heap input body, fuel)
  | Loop { setup; base; initial; body; resume } -> (
      let #(result, left) =
        if evaluate registers heap input setup = 0 then #(0, fuel)
        else
          let width = Array.length initial in
          for i = 0 to width - 1 do
            registers.(base + i) <- operand registers input initial.(i)
          done;
          iterate registers heap input body base width fuel
      in
      match resume with
      | Some (slot, suffix) when result >= 0 ->
          registers.(slot) <- result;
          execute registers heap input left suffix
      | _ -> #(result, left))

(* Each input starts with an empty arena. Exhausting it returns -3. *)
let interpret registers heap plan input =
  heap.top <- 8;
  match execute registers heap input reentries plan.code with
  | #(result, _) -> result
  | exception Memory_exhausted -> -3

let emit ~check_input ~arena finish plan =
  let builder = Cranelift.create ~max_words:16_384 () in
  (* Only a plan that allocates or loads takes the arena as its second
     argument, so every other plan emits the same code as before. *)
  let parameters = if plan.heap then 2 else 1 in
  let entry = Cranelift.declare builder ~parameters in
  let block, args = Cranelift.block entry ~parameters in
  (* This value dominates every block and also serves the object input guard. *)
  let limit = Cranelift.iconst block max_int in
  let initial_failure =
    if check_input then
      Cranelift.compare block Cranelift.Unsigned_less limit args.(0)
    else Cranelift.iconst block 0
  in
  let registers = Array.make plan.slots initial_failure in
  (* The next free arena offset, and whether a selected allocation has run
     out of arena. Both flow through every block in order. *)
  let top = ref (Cranelift.iconst block 8) in
  let memory = ref (Cranelift.iconst block 0) in
  let compile ?active block incoming body =
    let literal = Cranelift.iconst block in
    let binary = Cranelift.binary block in
    let compare = Cranelift.compare block in
    let zero = literal 0 and one = literal 1 in

    let get = function
      | Input -> args.(0)
      | Literal 0 -> zero
      | Literal 1 -> one
      | Literal n when n = max_int -> limit
      | Literal n -> literal n
      | Register i -> registers.(i)
    in
    (* Until the first failure source operands are in [0,max_int]. A sum fits
     in I64. For products the high half must also be zero. Every failure
     sticks to the result, including after multiplication by zero. *)
    (* A literal divisor stays a constant, so the bridge can use the
       hardware instruction. A runtime m + 1 is at most 2^62, and on the
       selected path the dividend is a natural, as the estimated
       sequence requires. *)
    let divide exact estimated x operand value =
      match operand with
      | Literal m -> binary exact x (literal (m + 1))
      | _ -> binary estimated x (binary Cranelift.Add value one)
    in
    let failed = ref incoming and next = ref None in
    let guard flag = failed := binary Cranelift.Or !failed flag in
    let bounded n =
      guard (compare Cranelift.Unsigned_less limit n);
      n
    in
    (* Consecutive field splits of a tuple use the same test in this block. *)
    let last_split = ref None in
    let split_condition test =
      match !last_split with
      | Some (previous, is_zero, mask) when previous == test -> (is_zero, mask)
      | _ ->
          let is_zero = compare Cranelift.Equal test zero in
          let mask = binary Cranelift.Sub zero is_zero in
          last_split := Some (test, is_zero, mask);
          (is_zero, mask)
    in
    (* Both arms of a split run branch-free. Only a selected path can
       allocate, and its first failure determines the returned status. *)
    let rec run active body =
      Array.iter (step active) body.steps;
      get body.output
    and step active = function
      | Allocate { dst; tag; fields } ->
          let words = Array.length fields + 1 in
          let cell = !top in
          let after = binary Cranelift.Add cell (literal (8 * words)) in
          let over = compare Cranelift.Unsigned_less (literal arena) after in
          let hit = binary Cranelift.And active over in
          let first_failure =
            binary Cranelift.And hit
              (binary Cranelift.Xor !failed (literal (-1)))
          in
          memory := binary Cranelift.Or !memory first_failure;
          guard hit;
          let condition =
            binary Cranelift.And active (binary Cranelift.Xor over one)
          in
          let put index word =
            Cranelift.store block ~arena:args.(1) ~condition
              (binary Cranelift.Add cell (literal (8 * index)))
              word
          in
          put 0 (literal tag);
          Array.iteri (fun j field -> put (j + 1) (get field)) fields;
          top :=
            binary Cranelift.Add cell
              (binary Cranelift.And
                 (literal (8 * words))
                 (binary Cranelift.Sub zero active));
          registers.(dst) <- cell
      | Load { dst; cell; index } ->
          registers.(dst) <-
            Cranelift.load block ~arena:args.(1)
              (binary Cranelift.Add (get cell) (literal (8 * index)))
      | Repeat { dst; args; _ } ->
          next := Some (Array.map get args);
          registers.(dst) <- literal (-1)
      | Split { dst; test; zero = base; successor } ->
          (* The case tree contains only total arithmetic. Execute
           both arms from the same incoming failure flag. Only the selected
           value and flag can reach the continuation. *)
          let is_zero, mask = split_condition (get test) in
          let select x y =
            (* Identical SSA operands need no choice, including an
               unchanged failure flag on both arms. *)
            if x == y then x
            else if y == zero then binary Cranelift.And mask x
            else
              binary Cranelift.Xor y
                (binary Cranelift.And mask (binary Cranelift.Xor x y))
          in
          let zero_active, successor_active =
            if plan.heap then
              ( binary Cranelift.And active is_zero,
                binary Cranelift.And active (binary Cranelift.Xor is_zero one)
              )
            else (active, active)
          in
          let incoming = !failed in
          let x = run zero_active base in
          let base_failed = !failed in
          let left = !next in
          next := None;
          failed := incoming;
          let y = run successor_active successor in
          (* Only a repeat result can reach the backedge. If one arm
           finishes, its next-state fields are dead. *)
          (match (left, !next) with
          | Some a, Some b -> next := Some (Array.map2 select a b)
          | Some _, None -> next := left
          | None, _ -> ());
          failed := select base_failed !failed;
          registers.(dst) <- select x y
      | Binary { dst; op = Index_sum; left; right = Literal 0 } ->
          (* Erasure uses a sum with zero to copy a loop result field. *)
          registers.(dst) <- get left
      | Binary { dst; op; left; right } ->
          let x = get left and y = get right in
          registers.(dst) <-
            (match op with
            | Bit_and -> binary Cranelift.And x y
            | Index_sum -> binary Cranelift.Add x y
            | Plus -> bounded (binary Cranelift.Add x y)
            | Times ->
                let high = binary Cranelift.Unsigned_mul_high x y in
                guard (compare Cranelift.Not_equal high zero);
                bounded (binary Cranelift.Mul x y)
            | Capped_product ->
                (* Cap at the unsigned word limit. This internal distance
                   feeds only the unsigned comparison and subtraction in
                   Minus. Every valid starting argument is below the cap. *)
                let low = binary Cranelift.Mul x y in
                let high = binary Cranelift.Unsigned_mul_high x y in
                let wide = compare Cranelift.Not_equal high zero in
                binary Cranelift.Or low (binary Cranelift.Sub zero wide)
            | Bounded_product -> binary Cranelift.Mul x y
            (* Naturals are below 2^62, so unsigned order is their order. *)
            | Equal -> compare Cranelift.Equal x y
            | Less -> compare Cranelift.Unsigned_less x y
            | Quotient ->
                divide Cranelift.Unsigned_div Cranelift.Natural_div x right y
            | Remainder ->
                divide Cranelift.Unsigned_rem Cranelift.Natural_rem x right y
            | Difference ->
                (* An untaken successor may wrap. Its split discards the result. *)
                binary Cranelift.Sub x y
            | Minus ->
                let borrow = compare Cranelift.Unsigned_less x y in
                binary Cranelift.And (binary Cranelift.Sub x y)
                  (binary Cranelift.Sub borrow one))
    in
    let active = match active with Some bit -> bit | None -> one in
    let result = run active body in
    (result, !failed, !next, get)
  in
  let ends_in_repeat body =
    let n = Array.length body.steps in
    n > 0
    &&
    match (body.steps.(n - 1), body.output) with
    | Repeat { dst; _ }, Register i -> dst = i
    | _ -> false
  in
  (* A memory failure also sets [failed], so it turns -1 into -3. *)
  let finish_result block result failed =
    let mask =
      Cranelift.binary block Cranelift.Sub (Cranelift.iconst block 0) failed
    in
    let value = Cranelift.binary block Cranelift.Or result mask in
    let value =
      if plan.heap then
        Cranelift.binary block Cranelift.Sub value
          (Cranelift.binary block Cranelift.Add !memory !memory)
      else value
    in
    Cranelift.return block value
  in
  (* Emit the entire prefix up to its final block. When nested, this
     block decides whether to take the enclosing loop's backedge. *)
  let rec emit_code block incoming fuel = function
    | Straight body -> Some (block, incoming, fuel, body)
    | Loop { setup; base; initial; body; resume } -> (
        let active, invalid, _, get = compile block incoming setup in
        let width = Array.length initial in
        (* The arena top is loop state after the fuel. *)
        let extra = if plan.heap then 1 else 0 in
        let header, state =
          Cranelift.block entry ~parameters:(width + 1 + extra)
        in
        let with_fuel fuel args =
          Array.init
            (width + 1 + extra)
            (fun i ->
              if i = 0 then fuel
              else if i <= extra then !top
              else args.(i - 1 - extra))
        in
        let fuel =
          match fuel with
          | None -> Cranelift.iconst block reentries
          | Some remaining -> remaining
        in
        Cranelift.jump block header (with_fuel fuel (Array.map get initial));
        Array.blit state (1 + extra) registers base width;
        if plan.heap then top := state.(1);
        let start = header in
        let header, invalid, left, body =
          match body with
          | Straight step -> (header, invalid, state.(0), step)
          | Loop _ -> (
              match emit_code header invalid (Some state.(0)) body with
              | Some (guard, flag, Some left, step) -> (guard, flag, left, step)
              | _ ->
                  Scalar.unsupported
                    "expected a continuation after a nested loop")
        in
        let again, _ = Cranelift.block entry ~parameters:0 in
        let done_block, _ = Cranelift.block entry ~parameters:0 in
        let zero = Cranelift.iconst header 0 in
        (* Only the selected arm may repeat or report an arithmetic error.
           Prefix errors and invalid object arguments always survive. *)
        let guarded = setup.output <> Literal 1 in
        let value = function
          | Input -> args.(0)
          | Literal n -> Cranelift.iconst header n
          | Register i -> registers.(i)
        in
        let select bit =
          if guarded then Cranelift.binary header Cranelift.And active bit
          else bit
        in
        let result, failed, repeat, next =
          match (body.steps, body.output) with
          | ( [|
                Split { test; zero = { steps = [||]; output }; successor; dst };
              |],
              Register i )
            when i = dst && ends_in_repeat successor ->
              (* A single test decides whether the loop returns its base
               operand or repeats. Keep that bit for the backedge rather
               than rebuilding it from a masked result. The untaken step
               cannot contribute an overflow, but setup failures persist. *)
              (* Only a repeating iteration of a selected loop runs the
                 successor, so only then may it allocate. *)
              let running =
                let repeats =
                  Cranelift.compare header Cranelift.Not_equal (value test) zero
                in
                if guarded then
                  Cranelift.binary header Cranelift.And active repeats
                else repeats
              in
              (* Allocation must see a failure from the loop's setup. *)
              let incoming = if plan.heap then invalid else zero in
              let _, overflow, next, get =
                compile ~active:running header incoming successor
              in
              let repeat =
                select
                  (Cranelift.compare header Cranelift.Not_equal (get test) zero)
              in
              let binary = Cranelift.binary header in
              let failed =
                binary Cranelift.Or invalid
                  (binary Cranelift.And repeat overflow)
              in
              let result =
                binary Cranelift.Or (get output)
                  (binary Cranelift.Sub zero repeat)
              in
              (result, failed, repeat, next)
          | _ ->
              let incoming =
                if guarded && not plan.heap then zero else invalid
              in
              let result, failed, next, _ =
                compile
                  ?active:(if guarded then Some active else None)
                  header incoming body
              in
              let failed =
                if guarded then
                  Cranelift.binary header Cranelift.Or invalid (select failed)
                else failed
              in
              let repeat =
                select
                  (Cranelift.compare header Cranelift.Equal result
                     (Cranelift.iconst header (-1)))
              in
              (result, failed, repeat, next)
        in
        let valid = Cranelift.compare header Cranelift.Equal failed zero in
        let keep = Cranelift.binary header Cranelift.And repeat valid in
        let available =
          Cranelift.compare header Cranelift.Not_equal left zero
        in
        let more = Cranelift.binary header Cranelift.And keep available in
        Cranelift.branch header more ~yes:again ~no:done_block;
        let fuel =
          Cranelift.binary again Cranelift.Sub left (Cranelift.iconst again 1)
        in
        let next =
          match next with
          | Some values -> values
          | None -> Scalar.unsupported "expected a natural tail call"
        in
        Cranelift.jump again start (with_fuel fuel next);
        (* A request for one more step at zero fuel maps -1 to -2.
         Invalid inputs and arithmetic failures always take priority. *)
        let stop block =
          finish_result block
            (Cranelift.binary block Cranelift.Sub result repeat)
            failed
        in
        match resume with
        | None ->
            stop done_block;
            None
        | Some (slot, suffix) ->
            (* The loop can exit on failure, exhaustion or a value. Only a
             value can enter the suffix, even if it ignores its input. *)
            let error, _ = Cranelift.block entry ~parameters:0 in
            let success, _ = Cranelift.block entry ~parameters:0 in
            let abort =
              Cranelift.binary done_block Cranelift.Or failed repeat
            in
            Cranelift.branch done_block abort ~yes:error ~no:success;
            stop error;
            registers.(slot) <-
              (if guarded then
                 Cranelift.binary success Cranelift.And result
                   (Cranelift.binary success Cranelift.Sub zero active)
               else result);
            emit_code success zero (Some left) suffix)
  in
  (match emit_code block initial_failure None plan.code with
  | None -> ()
  | Some (block, incoming, _, body) ->
      let result, failed, _, _ = compile block incoming body in
      finish_result block result failed);
  finish builder ~entry

type kind = Natural | Boolean

(* Use the checker's reduction for closed type aliases. It leaves opaque
   names abstract and bounds the work before layout checking. *)
let unfold_type_alias checked name =
  match Scalar.definition checked name with
  | _, Core.Function _ -> (
      match Check.Hir.normal_form checked ~steps:1024 (Core.Def name) with
      | Some _ as value -> value
      | None -> raise (Scalar.Refused Scalar.Resource_limit))
  | _ -> None

let unfold_datatype checked name =
  match unfold_type_alias checked name with
  | Some (Core.VDef (datatype, [])) -> datatype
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
  | Core.Pi (binder, Core.Def domain, Core.Def result), _ ->
      unary_kind checked binder domain result
  | signature, _ -> (
      match Check.Hir.pi_type checked ~steps:1024 signature with
      | Ok (Some (binder, Core.VDef (domain, []), Core.VDef (result, []))) ->
          unary_kind checked binder domain result
      | Ok _ -> unsupported_entry_type ()
      | Error `Exhausted -> raise (Scalar.Refused Scalar.Resource_limit))

(* The front end reports its own refusals. The emitter can still refuse a
   plan or exhaust a budget. *)
let with_plan ~front_end checked ~entry use =
  match front_end checked ~entry with
  | Error error -> Error error
  | Ok plan -> (
      try use plan with
      | Scalar.Refused (Scalar.Unsupported reason) ->
          Error (Scalar.Unsupported_entry reason)
      | Scalar.Refused Scalar.Resource_limit -> Error Scalar.visit_limit
      | Core.Resource_exhausted Core.Literal -> Error Scalar.out_of_range
      | Cranelift.Error reason -> Error (Scalar.Backend_error reason))

let kind checked ~entry =
  try Ok (entry_result checked ~entry) with
  | Scalar.Refused (Scalar.Unsupported reason) ->
      Error (Scalar.Unsupported_entry reason)
  | Scalar.Refused Scalar.Resource_limit -> Error Scalar.visit_limit

let prepare ~front_end ?(native = true) ?(arena = default_arena) checked ~entry
    =
  if not (valid_arena arena) then
    Error (Scalar.Limit "expected a power-of-two arena from 16 bytes to 1 GiB")
  else
    with_plan ~front_end checked ~entry (fun plan ->
        let map builder ~entry =
          if plan.heap then
            Option.map
              (fun code -> Native_arena (code, arena))
              (Cranelift.arena_unary builder ~entry ~bytes:arena)
          else
            Option.map
              (fun code -> Native code)
              (Cranelift.unary builder ~entry)
        in
        match
          if native then emit ~check_input:false ~arena map plan else None
        with
        | None -> Ok (Portable (plan, arena))
        | Some code -> Ok code)

let artifact plain arena_finish message result ~front_end
    ?(arena = default_arena) ~max_bytes checked ~entry =
  if not (valid_arena arena) then
    Error (Scalar.Limit "expected a power-of-two arena from 16 bytes to 1 GiB")
  else
    with_plan ~front_end checked ~entry (fun plan ->
        let finish builder ~entry =
          if plan.heap then arena_finish builder ~entry ~bytes:arena
          else plain builder ~entry
        in
        let bytes = emit ~check_input:true ~arena finish plan in
        if String.length bytes > max_bytes then Error (Scalar.Limit message)
        else Ok (result ~arena:(if plan.heap then arena else 0) bytes))

type object_file = { bytes : string; arena : int }

let object_artifact result =
  artifact Cranelift.unary_object Cranelift.arena_object
    "native object byte budget exhausted" result

let object_file = object_artifact (fun ~arena bytes -> { bytes; arena })
let bytes_only ~arena:_ bytes = bytes
let object_code = object_artifact bytes_only

let dump =
  artifact Cranelift.unary_dump Cranelift.arena_dump
    "CLIF dump byte budget exhausted" bytes_only

let uses_arena ~front_end checked ~entry =
  with_plan ~front_end checked ~entry (fun plan -> Ok plan.heap)

let arena_buffer bytes =
  Bigarray.Array1.create Bigarray.char Bigarray.c_layout bytes

(* -2 is the step budget, -3 the arena and -4 a refused arena call. *)
let outcome result =
  if result = -2 then Error exhausted
  else if result = -3 then Error arena_exhausted
  else if result = -4 then Error (Scalar.Backend_error "arena call refused")
  else if result < 0 then Error Scalar.out_of_range
  else Ok result

let call program input =
  if input < 0 then
    Error (Scalar.Unsupported_entry "expected a natural argument")
  else
    try
      outcome
        (match program with
        | Portable (plan, bytes) ->
            let heap = if plan.heap then heap bytes else no_heap () in
            interpret (Array.make plan.slots 0) heap plan input
        | Native code -> Cranelift.invoke_unary code input
        | Native_arena (code, bytes) ->
            Cranelift.invoke_arena code input (arena_buffer bytes))
    with Core.Resource_exhausted Core.Literal -> Error Scalar.out_of_range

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
      (match program with
      | Native code ->
          for i = 0 to count - 1 do
            record i (Cranelift.invoke_unary code inputs.(i))
          done
      | Native_arena (code, bytes) ->
          let buffer = arena_buffer bytes in
          for i = 0 to count - 1 do
            record i (Cranelift.invoke_arena code inputs.(i) buffer)
          done
      | Portable (plan, bytes) ->
          let registers = Array.make plan.slots 0 in
          let heap = if plan.heap then heap bytes else no_heap () in
          for i = 0 to count - 1 do
            record i (interpret registers heap plan inputs.(i))
          done);
      Ok output
    with
    | Failed error -> Error error
    | Core.Resource_exhausted Core.Literal -> Error Scalar.out_of_range

let code_size = function
  | Native code | Native_arena (code, _) -> Cranelift.code_size code
  | Portable _ -> 0
