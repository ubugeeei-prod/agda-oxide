module Plan = Nat_jit_plan
module Block = Nat_jit_block

let binary, compare, iconst = Cranelift.(binary, compare, iconst)

(* {1 Results} *)

(* A failure turns the result into -1. A memory failure also sets [failed],
   so it turns -1 into -3. *)
let return_result (func : Block.func) block result failed =
  let mask = binary block Sub (iconst block 0) failed in
  let value = binary block Or result mask in
  let value =
    if func.heap then
      binary block Sub value (binary block Add func.memory func.memory)
    else value
  in
  Cranelift.return block value

(* {1 Loop state}

   The parameters of a loop header: the fuel, the arena top of a plan with a
   heap, then the plan's own state. *)

let own_state (func : Block.func) = if func.heap then 2 else 1

let loop_arguments (func : Block.func) fuel state =
  Array.append (if func.heap then [| fuel; func.top |] else [| fuel |]) state

(* Bind the state to the registers from [base] and return the fuel. *)
let bind_state (func : Block.func) parameters ~base =
  let own = own_state func in
  Array.blit parameters own func.registers base (Array.length parameters - own);
  if func.heap then func.top <- parameters.(1);
  parameters.(0)

(* {1 Iterations} *)

(* The block that ends an iteration, before its backedge. *)
type iteration = {
  header : Cranelift.block;
  setup_failed : Cranelift.value;
  active : Cranelift.value option;
      (** Whether the loop is selected at all, unless it always is. *)
}

(* What an iteration decides. *)
type decision = {
  result : Cranelift.value;
  failed : Cranelift.value;
  repeat : Cranelift.value;
  next : Cranelift.value array option;
}

(* Only the selected arm may repeat or report an arithmetic error. Prefix
   errors and invalid object arguments always survive. *)
let when_active { header; active; _ } bit =
  match active with Some active -> binary header And active bit | None -> bit

let ends_in_repeat (body : Plan.block) =
  let n = Array.length body.steps in
  n > 0
  &&
  match (body.steps.(n - 1), body.output) with
  | Repeat { dst; _ }, Register i -> dst = i
  | _ -> false

(* A single test decides whether the loop returns its base operand or
   repeats. Keep that bit for the backedge rather than rebuilding it from a
   masked result. The untaken step cannot contribute an overflow, but setup
   failures persist. *)
let decide_by_test (func : Block.func) iteration ~zero ~test ~output successor =
  let { header; setup_failed; _ } = iteration in
  let value (operand : Plan.operand) =
    match operand with
    | Input -> func.arguments.(0)
    | Literal n -> iconst header n
    | Register i -> func.registers.(i)
  in
  (* Only a repeating iteration of a selected loop runs the successor, so
     only then may it allocate. *)
  let running =
    when_active iteration (compare header Not_equal (value test) zero)
  in
  (* Allocation must see a failure from the loop's setup. *)
  let failed = if func.heap then setup_failed else zero in
  let _, step = Block.compile func header ~active:running ~failed successor in
  let repeat =
    when_active iteration (compare header Not_equal (Block.get step test) zero)
  in
  let failed =
    binary header Or setup_failed (binary header And repeat step.failed)
  in
  let result =
    binary header Or (Block.get step output) (binary header Sub zero repeat)
  in
  { result; failed; repeat; next = step.next }

(* The body returns -1 to repeat. *)
let decide_by_result (func : Block.func) iteration ~zero body =
  let { header; setup_failed; active } = iteration in
  let guarded = Option.is_some active in
  let failed = if guarded && not func.heap then zero else setup_failed in
  let result, step = Block.compile func header ?active ~failed body in
  let failed =
    if guarded then
      binary header Or setup_failed (when_active iteration step.failed)
    else step.failed
  in
  let repeat =
    when_active iteration (compare header Equal result (iconst header (-1)))
  in
  { result; failed; repeat; next = step.next }

let decide func iteration ~zero (body : Plan.block) =
  match (body.steps, body.output) with
  | ( [| Split { test; zero = { steps = [||]; output }; successor; dst } |],
      Register i )
    when i = dst && ends_in_repeat successor ->
      decide_by_test func iteration ~zero ~test ~output successor
  | _ -> decide_by_result func iteration ~zero body

(* {1 Loops} *)

(* The final block of some code, not yet compiled, and the fuel left. *)
type tail = {
  block : Cranelift.block;
  failed : Cranelift.value;
  fuel : Cranelift.value option;  (** Absent before the first loop. *)
  body : Plan.block;
}

(* Go back to [start] or on to the returned block. *)
let backedge (func : Block.func) ~start ~zero ~fuel header
    { failed; repeat; next; _ } =
  let again, _ = Cranelift.block func.entry ~parameters:0 in
  let finished, _ = Cranelift.block func.entry ~parameters:0 in
  let valid = compare header Equal failed zero in
  let keep = binary header And repeat valid in
  let available = compare header Not_equal fuel zero in
  let more = binary header And keep available in
  Cranelift.branch header more ~yes:again ~no:finished;
  let fuel = binary again Sub fuel (iconst again 1) in
  let next =
    match next with
    | Some values -> values
    | None -> Scalar.unsupported "expected a natural tail call"
  in
  Cranelift.jump again start (loop_arguments func fuel next);
  finished

(* Emit the entire prefix of [code] up to its final block. When nested, this
   block decides whether to take the enclosing loop's backedge. *)
let rec emit_code (func : Block.func) ~failed ~fuel block (code : Plan.code) =
  match code with
  | Straight body -> Some { block; failed; fuel; body }
  | Loop { setup; base; initial; body; resume } -> (
      let active, prefix = Block.compile func block ~failed setup in
      let parameters = own_state func + Array.length initial in
      let start, state = Cranelift.block func.entry ~parameters in
      let fuel =
        match fuel with
        | Some fuel -> fuel
        | None -> iconst block Plan.reentries
      in
      Cranelift.jump block start
        (loop_arguments func fuel (Array.map (Block.get prefix) initial));
      let fuel = bind_state func state ~base in
      let header, setup_failed, fuel, body =
        match body with
        | Straight step -> (start, prefix.failed, fuel, step)
        | Loop _ -> (
            match
              emit_code func start ~failed:prefix.failed ~fuel:(Some fuel) body
            with
            | Some { block; failed; fuel = Some fuel; body } ->
                (block, failed, fuel, body)
            | _ ->
                Scalar.unsupported "expected a continuation after a nested loop"
            )
      in
      let active = if setup.output = Literal 1 then None else Some active in
      let zero = iconst header 0 in
      let decision = decide func { header; setup_failed; active } ~zero body in
      let finished = backedge func ~start ~zero ~fuel header decision in
      let { result; failed; repeat; _ } = decision in
      (* A request for one more step at zero fuel maps -1 to -2. Invalid
         inputs and arithmetic failures always take priority. *)
      let stop block =
        return_result func block (binary block Sub result repeat) failed
      in
      match resume with
      | None ->
          stop finished;
          None
      | Some (slot, suffix) ->
          (* The loop can exit on failure, exhaustion or a value. Only a
             value can enter the suffix, even if it ignores its input. *)
          let error, _ = Cranelift.block func.entry ~parameters:0 in
          let success, _ = Cranelift.block func.entry ~parameters:0 in
          let abort = binary finished Or failed repeat in
          Cranelift.branch finished abort ~yes:error ~no:success;
          stop error;
          func.registers.(slot) <-
            (match active with
            | Some active ->
                binary success And result (binary success Sub zero active)
            | None -> result);
          emit_code func ~failed:zero ~fuel:(Some fuel) success suffix)

let emit ~check_input ~arena finish (plan : Plan.t) =
  let builder = Cranelift.create ~max_words:16_384 () in
  (* Only a plan that allocates or loads takes the arena as its second
     argument, so every other plan emits the same code as before. *)
  let parameters = if plan.heap then 2 else 1 in
  let entry = Cranelift.declare builder ~parameters in
  let block, arguments = Cranelift.block entry ~parameters in
  (* This value dominates every block and also serves the object input guard. *)
  let limit = iconst block max_int in
  let failed =
    if check_input then compare block Unsigned_less limit arguments.(0)
    else iconst block 0
  in
  let top = iconst block 8 in
  let memory = iconst block 0 in
  let func : Block.func =
    {
      entry;
      heap = plan.heap;
      arena;
      arguments;
      limit;
      registers = Array.make plan.slots failed;
      top;
      memory;
    }
  in
  (match emit_code func ~failed ~fuel:None block plan.code with
  | None -> ()
  | Some { block; failed; body; _ } ->
      let result, last = Block.compile func block ~failed body in
      return_result func block result last.failed);
  finish builder ~entry
