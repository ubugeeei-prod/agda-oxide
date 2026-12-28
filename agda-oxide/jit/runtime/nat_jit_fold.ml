(* Summarize the first k reentries of a checked, effect-free loop. Leave
   at least one live iteration for the ordinary evaluator to write every
   temporary, honor the final overflow check and run the actual exit arm.
   A miss leaves the register file and the shared fuel intact. *)
module Plan = Nat_jit_plan

(* A captured operand must be outside both state windows and the step's
   destinations. Negative words are control markers, never naturals. *)
let constant registers input base (operand : Plan.operand) =
  match operand with
  | Input -> input
  | Literal n -> n
  | Register i -> if i >= 0 && i < base then registers.(i) else -1

(* All indices here are bounded by the original 4096 reentries. *)
let triangle k = k * (k + 1) / 2

let residues k divisor_pred =
  if divisor_pred >= k - 1 then triangle (k - 1)
  else
    let d = divisor_pred + 1 in
    (k / d * triangle (d - 1)) + triangle ((k mod d) - 1)

(* A decreasing progression starts at [top - stride].
   Sum from the smallest element to avoid a spurious overflow of k * top.
   Check the lower bound before multiplying the runtime stride. *)
let descending k top stride =
  if top < 0 || stride < 0 || stride > top / k then -1
  else
    let last = top - (k * stride) in
    Term.checked_add (Term.checked_mul k last)
      (Term.checked_mul stride (triangle (k - 1)))

let rec product acc factor delta left =
  if left = 0 then acc
  else product (Term.checked_mul acc factor) (factor + delta) delta (left - 1)

let combine registers input base k acc index op (factor : Plan.operand) =
  match ((op : Plan.arithmetic), factor) with
  | Plus, Register i when i = index -> Term.checked_add acc (triangle k)
  | Plus, Register i when i = base + 1 ->
      Term.checked_add acc (triangle (k - 1))
  | Times, Register i when i = index -> product acc 1 1 k
  | (Plus | Times), _ ->
      let c = constant registers input base factor in
      if c < 0 then -1
      else if op = Plus then Term.checked_add acc (Term.checked_mul c k)
      else product acc c 0 k
  | _ -> -1

(* The lowered fold carries [remaining; index; accumulator]. Check every
   writer, reader and transfer before using an algebraic identity. Fresh
   temporaries follow the current and next state in increasing order. *)
let fold registers input base k (step : Plan.block) =
  let acc = registers.(base + 2) in
  let steps = step.steps in
  let n = Array.length steps in
  if n < 4 || n > 6 || registers.(base + 1) <> 0 || acc < 0 then -1
  else
    match (steps.(0), steps.(1), steps.(n - 2), steps.(n - 1), step.output) with
    | ( Binary
          {
            dst = dec;
            op = Difference;
            left = Register count;
            right = Literal 1;
          },
        Binary
          {
            dst = inc;
            op = Index_sum;
            left = Register index;
            right = Literal 1;
          },
        Binary { dst = sum; op; left; right = Register prev },
        Repeat
          { dst; base = start; args = [| Register d; Register i; Register s |] },
        Register output )
      when base = count
           && index = base + 1
           && prev = base + 2
           && dec >= base + 6
           && dec < inc && inc < sum && sum < dst && start = base && d = dec
           && i = inc && s = sum && dst = output
           && dst < Array.length registers -> (
        match (n, op, left) with
        | 4, _, _ -> combine registers input base k acc inc op left
        | 5, Plus, Register term -> (
            match steps.(2) with
            | Binary { dst; op = Remainder; left = Register j; right }
              when dst = term && inc < dst && dst < sum && j = index ->
                let m = constant registers input base right in
                if m < 0 then -1 else Term.checked_add acc (residues k m)
            | _ -> -1)
        | 6, Plus, Register term -> (
            match (steps.(2), steps.(3)) with
            | ( Binary
                  {
                    dst = distance;
                    op = Bounded_product;
                    left = stride;
                    right = Register j;
                  },
                Binary
                  { dst; op = Difference; left = top; right = Register offset }
              )
              when j = inc && inc < distance && distance = offset
                   && distance < dst && dst = term && dst < sum ->
                let total =
                  descending k
                    (constant registers input base top)
                    (constant registers input base stride)
                in
                if total < 0 then -1 else Term.checked_add acc total
            | _ -> -1)
        | _ -> -1)
    | _ -> -1

let advance registers input ~base ~width ~fuel (body : Plan.code) =
  match body with
  | Straight
      {
        steps = [| Split { dst; test = Register count; successor; _ } |];
        output = Register result;
      }
    when width = 3 && dst = result && count = base && fuel > 0 ->
      let left = registers.(base) in
      if left < 2 then fuel
      else
        let k = min (left - 1) fuel in
        let acc = fold registers input base k successor in
        if acc < 0 then fuel
        else (
          registers.(base) <- left - k;
          registers.(base + 1) <- k;
          registers.(base + 2) <- acc;
          fuel - k)
  | _ -> fuel
