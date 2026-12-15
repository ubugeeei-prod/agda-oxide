let emit ~check_input ~arena finish (plan : Nat_jit_plan.t) =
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

    let get (operand : Nat_jit_plan.operand) =
      match operand with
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
    let divide exact estimated x (operand : Nat_jit_plan.operand) value =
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
    let split_test test =
      match !last_split with
      | Some (previous, is_zero) when previous == test -> is_zero
      | _ ->
          let is_zero = compare Cranelift.Equal test zero in
          last_split := Some (test, is_zero);
          is_zero
    in
    (* Both arms of a split run branch-free. Only a selected path can
       allocate, and its first failure determines the returned status. *)
    let rec run active (body : Nat_jit_plan.block) =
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
          let is_zero = split_test (get test) in
          let select x y =
            (* Identical SSA operands need no choice, including an
               unchanged failure flag on both arms. *)
            if x == y then x else Cranelift.select block is_zero ~yes:x ~no:y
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
  let ends_in_repeat (body : Nat_jit_plan.block) =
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
  let rec emit_code block incoming fuel (code : Nat_jit_plan.code) =
    match code with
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
          | None -> Cranelift.iconst block Nat_jit_plan.reentries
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
        let value (operand : Nat_jit_plan.operand) =
          match operand with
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
