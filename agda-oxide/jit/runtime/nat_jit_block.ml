module Plan = Nat_jit_plan

let binary, compare, iconst = Cranelift.(binary, compare, iconst)

(* A native function under construction. *)
type func = {
  entry : Cranelift.func;
  heap : bool;  (** Whether the plan allocates or loads. *)
  arena : int;  (** Its size in bytes. *)
  arguments : Cranelift.value array;  (** The input, then any arena base. *)
  limit : Cranelift.value;  (** [max_int], defined in the entry block. *)
  registers : Cranelift.value array;
  mutable top : Cranelift.value;  (** The next free arena offset. *)
  mutable memory : Cranelift.value;
      (** Whether running out of arena was the first failure. Like [top], it
          flows through every block in order. *)
}

(* Straight code in one block. *)
type t = {
  func : func;
  block : Cranelift.block;
  zero : Cranelift.value;
  one : Cranelift.value;
  mutable failed : Cranelift.value;  (** Set by the first failure and kept. *)
  mutable next : Cranelift.value array option;  (** The state of a repeat. *)
  mutable last_split : (Cranelift.value * Cranelift.value) option;
      (** The last test and whether it is zero. *)
}

let literal t n = iconst t.block n

let get t (operand : Plan.operand) =
  match operand with
  | Input -> t.func.arguments.(0)
  | Literal 0 -> t.zero
  | Literal 1 -> t.one
  | Literal n when n = max_int -> t.func.limit
  | Literal n -> literal t n
  | Register i -> t.func.registers.(i)

let set t dst value = t.func.registers.(dst) <- value

(* {1 Arithmetic}

   Until the first failure source operands are in [0,max_int]. A sum fits
   in I64. For products the high half must also be zero. Every failure
   sticks to the result, including after multiplication by zero. *)

let guard t flag = t.failed <- binary t.block Or t.failed flag

let bounded t n =
  guard t (compare t.block Unsigned_less t.func.limit n);
  n

(* A literal divisor stays a constant, so the bridge can use the hardware
   instruction. A runtime m + 1 is at most 2^62, and on the selected path
   the dividend is a natural, as the estimated sequence requires. *)
let divide t ~exact ~estimated x (operand : Plan.operand) value =
  match operand with
  | Literal m -> binary t.block exact x (literal t (m + 1))
  | _ -> binary t.block estimated x (binary t.block Add value t.one)

let arithmetic t (op : Plan.arithmetic) left right =
  let b = t.block in
  let x = get t left and y = get t right in
  match op with
  | Bit_and -> binary b And x y
  | Index_sum -> binary b Add x y
  | Plus -> bounded t (binary b Add x y)
  | Times ->
      let high = binary b Unsigned_mul_high x y in
      guard t (compare b Not_equal high t.zero);
      bounded t (binary b Mul x y)
  | Capped_product ->
      (* Cap at the unsigned word limit. This internal distance feeds only
         the unsigned comparison and subtraction in Minus. Every valid
         starting argument is below the cap. *)
      let low = binary b Mul x y in
      let high = binary b Unsigned_mul_high x y in
      let wide = compare b Not_equal high t.zero in
      binary b Or low (binary b Sub t.zero wide)
  | Bounded_product -> binary b Mul x y
  (* Naturals are below 2^62, so unsigned order is their order. *)
  | Equal -> compare b Equal x y
  | Less -> compare b Unsigned_less x y
  | Quotient -> divide t ~exact:Unsigned_div ~estimated:Natural_div x right y
  | Remainder -> divide t ~exact:Unsigned_rem ~estimated:Natural_rem x right y
  | Difference ->
      (* An untaken successor may wrap. Its split discards the result. *)
      binary b Sub x y
  | Minus ->
      let borrow = compare b Unsigned_less x y in
      binary b And (binary b Sub x y) (binary b Sub borrow t.one)

(* {1 Cells} *)

(* Only a selected path can allocate, and its first failure determines the
   returned status. *)
let allocate t ~active ~tag fields =
  let b = t.block and func = t.func in
  let bytes = 8 * (Array.length fields + 1) in
  let cell = func.top in
  let after = binary b Add cell (literal t bytes) in
  let over = compare b Unsigned_less (literal t func.arena) after in
  let hit = binary b And active over in
  let first_failure =
    binary b And hit (binary b Xor t.failed (literal t (-1)))
  in
  func.memory <- binary b Or func.memory first_failure;
  guard t hit;
  let condition = binary b And active (binary b Xor over t.one) in
  let put index word =
    Cranelift.store b ~arena:func.arguments.(1) ~condition
      (binary b Add cell (literal t (8 * index)))
      word
  in
  put 0 (literal t tag);
  Array.iteri (fun i field -> put (i + 1) (get t field)) fields;
  func.top <-
    binary b Add cell
      (binary b And (literal t bytes) (binary b Sub t.zero active));
  cell

let load t cell index =
  Cranelift.load t.block ~arena:t.func.arguments.(1)
    (binary t.block Add (get t cell) (literal t (8 * index)))

(* {1 Blocks}

   Both arms of a split run branch-free. *)

(* Consecutive field splits of a tuple use the same test in this block. *)
let is_zero t test =
  match t.last_split with
  | Some (previous, is_zero) when previous == test -> is_zero
  | _ ->
      let is_zero = compare t.block Equal test t.zero in
      t.last_split <- Some (test, is_zero);
      is_zero

let rec run t ~active (body : Plan.block) =
  Array.iter (step t ~active) body.steps;
  get t body.output

and step t ~active = function
  | Allocate { dst; tag; fields } -> set t dst (allocate t ~active ~tag fields)
  | Load { dst; cell; index } -> set t dst (load t cell index)
  | Repeat { dst; args; _ } ->
      t.next <- Some (Array.map (get t) args);
      set t dst (literal t (-1))
  | Split { dst; test; zero; successor } ->
      set t dst (split t ~active test zero successor)
  | Binary { dst; op = Index_sum; left; right = Literal 0 } ->
      (* Erasure uses a sum with zero to copy a loop result field. *)
      set t dst (get t left)
  | Binary { dst; op; left; right } -> set t dst (arithmetic t op left right)

(* The case tree contains only total arithmetic. Execute both arms from the
   same incoming failure flag. Only the selected value and flag can reach
   the continuation. *)
and split t ~active test zero successor =
  let b = t.block in
  let is_zero = is_zero t (get t test) in
  let select x y =
    (* Identical SSA operands need no choice, including an unchanged
       failure flag on both arms. *)
    if x == y then x else Cranelift.select b is_zero ~yes:x ~no:y
  in
  let zero_active, successor_active =
    if t.func.heap then
      ( binary b And active is_zero,
        binary b And active (binary b Xor is_zero t.one) )
    else (active, active)
  in
  let incoming = t.failed in
  let x = run t ~active:zero_active zero in
  let zero_failed = t.failed and zero_next = t.next in
  t.next <- None;
  t.failed <- incoming;
  let y = run t ~active:successor_active successor in
  (* Only a repeat result can reach the backedge. If one arm finishes, its
     next-state fields are dead. *)
  (match (zero_next, t.next) with
  | Some a, Some b -> t.next <- Some (Array.map2 select a b)
  | Some _, None -> t.next <- zero_next
  | None, _ -> ());
  t.failed <- select zero_failed t.failed;
  select x y

(* The result of [body], and the state it leaves for reading operands, the
   failure flag and the arguments of a repeat. Without [active] the block
   always runs. *)
let compile func block ?active ~failed body =
  let zero = iconst block 0 in
  let one = iconst block 1 in
  let t = { func; block; zero; one; failed; next = None; last_split = None } in
  let active = Option.value active ~default:one in
  let result = run t ~active body in
  (result, t)
