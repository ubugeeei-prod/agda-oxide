(* A lowered value. A record is the tuple of its retained fields. [Any] is
   a word that stands in for a result of every shape: the repeat marker of
   a backedge, or the failure of an unreachable arm. [Absent] is an erased
   value, which must never reach a word position. *)
type value =
  | Word of Nat_jit.Plan.operand
  | Any of Nat_jit.Plan.operand
  | Tuple of value array
  | Absent

exception Refuse of string
exception Visits
exception Loops
exception Bound of string
exception Range

let refuse reason = raise_notrace (Refuse reason)

(* An arm of an enclosing split whose instructions so far are [prefix]. A
   loop call lifts every prefix out through its tests (see [suspend]). *)
type arm = {
  test : Nat_jit.Plan.operand;
  on_zero : bool;
  mutable prefix : Nat_jit.Plan.instruction list;
}

(* A compiled loop waiting for the code that follows it. [copies]
   move the words of a record result into the registers its value names. *)
type call = {
  setup : Nat_jit.Plan.instruction list;
  active : Nat_jit.Plan.operand;
  slot : int;
  base : int;
  initial : Nat_jit.Plan.operand array;
  body : Nat_jit.Plan.code;
  copies : Nat_jit.Plan.instruction array;
  prior : call option;
}

(* How a fold's recursive call changes a parameter: a runtime stride can
   be zero, so an unchanged parameter is distinct from adding a value. *)
type stride =
  | Unchanged
  | Increase of Nat_jit.Plan.operand
  | Decrease of Nat_jit.Plan.operand

(* The step of a fold reads the previous answer wherever the definition
   calls itself with its predecessor and each parameter changed by its
   stride from the value the step's clause sees. *)
type recurrence = {
  fold : int;
  expected : value array;
  strides : stride array;
  answer : value;
  recent : (int * Nat_jit.Plan.operand * Nat_jit.Plan.operand) option;
      (** For two seeds: the split position, and the index and answer one step
          closer than [expected], which a call reaches by passing the first
          predecessor or the successor of the second. *)
}

type state = {
  definitions : (int, Erase.definition) Hashtbl.t;
  mutable recurrence : recurrence option;
  mutable remaining : int;
  mutable count : int;
  mutable instructions : Nat_jit.Plan.instruction list;
  mutable path : arm list;
  mutable pending : call option;
  mutable loops : int;
  mutable divisions : int;
  mutable heap : bool;
  mutable inlining : int list;
}

(* A loop body knows its state registers and the shape of its state. *)
type loop = { base : int; template : value list }

(* Locals, the predecessors bound by successor arms, whose successor is
   the scrutinee itself, and the Boolean words that enclosing Boolean arms
   establish for their scrutinees. *)
type env = {
  locals : (int * value) list;
  successors : (Nat_jit.Plan.operand * Nat_jit.Plan.operand) list;
  known : (Nat_jit.Plan.operand * int) list;
}

let empty_env = { locals = []; successors = []; known = [] }
let max_loops = 8
let max_state = 63

(* One visit per expression and statement other than [Return]. *)
let visit st =
  if st.remaining = 0 then raise_notrace Visits;
  st.remaining <- st.remaining - 1

let fresh st =
  let slot = st.count in
  st.count <- slot + 1;
  slot

let assign st step =
  let dst = fresh st in
  st.instructions <- step dst :: st.instructions;
  Nat_jit.Plan.Register dst

let emit st op left right =
  assign st (fun dst -> Nat_jit.Plan.Binary { dst; op; left; right })

let finish st output =
  { Nat_jit.Plan.steps = Array.of_list (List.rev st.instructions); output }

(* Reaching an absurd arm overflows on the selected path, as in the HIR
   front end. *)
let unreachable st =
  emit st Nat_jit.Plan.Plus (Nat_jit.Plan.Literal max_int)
    (Nat_jit.Plan.Literal 1)

let word = function
  | Word operand | Any operand -> operand
  | Absent -> refuse "an erased value in a word position"
  | Tuple _ -> refuse "a record in a word position"

(* A record travels through loop state as its words, depth first. *)
let rec flatten = function
  | Word operand | Any operand -> [ operand ]
  | Tuple fields -> List.concat_map flatten (Array.to_list fields)
  | Absent -> []

let rec same_shape left right =
  match (left, right) with
  | (Word _ | Any _), (Word _ | Any _) | Absent, Absent -> true
  | Tuple ls, Tuple rs ->
      Array.length ls = Array.length rs && Array.for_all2 same_shape ls rs
  | _ -> false

let rec rebuild template next =
  match template with
  | Word _ | Any _ -> (Word (Nat_jit.Plan.Register next), next + 1)
  | Absent -> (Absent, next)
  | Tuple fields ->
      let next = ref next in
      let rebuilt =
        Array.map
          (fun field ->
            let value, after = rebuild field !next in
            next := after;
            value)
          fields
      in
      (Tuple rebuilt, !next)

(* A record result leaves the body as its first word, which is the repeat
   marker on a backedge. The continuation copies the final words into
   the registers its value names. *)
let loop_result st slot output leaves =
  match output with
  | Tuple _ ->
      let start = st.count in
      let value, next = rebuild output start in
      st.count <- next;
      ( value,
        Array.of_list
          (List.mapi
             (fun i leaf ->
               Nat_jit.Plan.Binary
                 {
                   dst = start + i;
                   op = Index_sum;
                   left = leaf;
                   right = Nat_jit.Plan.Literal 0;
                 })
             leaves) )
  | _ -> (Word (Nat_jit.Plan.Register slot), [||])

(* The record [template] with [first] as its first word and 0 elsewhere. *)
let shaped template first =
  let placed = ref false in
  let rec walk = function
    | Word _ | Any _ ->
        if !placed then Word (Nat_jit.Plan.Literal 0)
        else (
          placed := true;
          Word first)
    | Absent -> Absent
    | Tuple fields -> Tuple (Array.map walk fields)
  in
  walk template

(* Each arm reads the preceding registers and writes its own. *)
let branch st test on_zero build =
  let parent = st.path in
  let arm = { test; on_zero; prefix = st.instructions } in
  st.path <- arm :: parent;
  st.instructions <- [];
  let value = build () in
  let steps = Array.of_list (List.rev st.instructions) in
  st.instructions <- arm.prefix;
  st.path <- parent;
  (steps, value)

let empty = [||]

(* When both arms return records, the first split carries the arms'
   instructions. Each word then selects between registers the chosen arm
   already wrote, with empty arms. *)
let rec merge st test (zero_steps, zero) (successor_steps, successor) =
  let split zero_output successor_output =
    assign st (fun dst ->
        Nat_jit.Plan.Split
          {
            dst;
            test;
            zero = { steps = zero_steps; output = zero_output };
            successor = { steps = successor_steps; output = successor_output };
          })
  in
  let quiet = zero_steps = empty && successor_steps = empty in
  match (zero, successor) with
  | Any first, Tuple _ ->
      merge st test
        (zero_steps, shaped successor first)
        (successor_steps, successor)
  | Tuple _, Any first ->
      merge st test (zero_steps, zero) (successor_steps, shaped zero first)
  | (Word z | Any z), (Word s | Any s) ->
      let both =
        match (zero, successor) with Any _, Any _ -> true | _ -> false
      in
      let operand = if quiet && z = s then z else split z s in
      if both then Any operand else Word operand
  | Tuple zs, Tuple ss when Array.length zs = Array.length ss ->
      if not quiet then
        ignore (split (Nat_jit.Plan.Literal 0) (Nat_jit.Plan.Literal 0));
      Tuple (Array.map2 (fun z s -> merge st test (empty, z) (empty, s)) zs ss)
  | (Absent | Any _), Absent | Absent, Any _ ->
      if not quiet then
        ignore (split (Nat_jit.Plan.Literal 0) (Nat_jit.Plan.Literal 0));
      Absent
  | _ -> refuse "expected the same result shape in both arms"

let under st test on_zero body =
  let skip = { Nat_jit.Plan.steps = empty; output = Nat_jit.Plan.Literal 0 } in
  let zero, successor = if on_zero then (body, skip) else (skip, body) in
  assign st (fun dst -> Nat_jit.Plan.Split { dst; test; zero; successor })

(* Lift pending steps out through the enclosing splits, preserving each
   prefix outside its own test. The selected path returns one. A later
   loop in the same arm must not replay any earlier steps. *)
let suspend st =
  List.fold_left
    (fun active arm ->
      let body = finish st active in
      st.instructions <- arm.prefix;
      arm.prefix <- [];
      under st arm.test arm.on_zero body)
    (Nat_jit.Plan.Literal 1) st.path

(* Compute only where [test] is nonzero, as an inactive call must skip its
   seed. *)
let guarded st test compute =
  match test with
  | Nat_jit.Plan.Literal 1 -> compute ()
  | _ ->
      let steps, output = branch st test false compute in
      under st test false { steps; output }

let rec expression_calls id (e : Erase.expr) =
  match e with
  | Call (callee, args) -> callee = id || List.exists (expression_calls id) args
  | Constant callee -> callee = id
  | Apply (fn, args) ->
      expression_calls id fn || List.exists (expression_calls id) args
  | Closure (_, args) | Construct (_, args) | Primitive (_, args) ->
      List.exists (expression_calls id) args
  | If (c, t, f, _) -> List.exists (expression_calls id) [ c; t; f ]
  | Lambda (_, body) | Field (body, _, _) -> expression_calls id body
  | Lazy_record (_, values) -> Array.exists (expression_calls id) values
  | Local _ | Erased | Literal _ | Foreign _ -> false

and statement_calls id (s : Erase.stmt) =
  match s with
  | Return e -> expression_calls id e
  | Let (_, e, rest) -> expression_calls id e || statement_calls id rest
  | Again args -> List.exists (expression_calls id) args
  | Switch { arms; default; _ } ->
      List.exists (fun (a : Erase.arm) -> statement_calls id a.body) arms
      || Option.fold ~none:false ~some:(statement_calls id) default
  | Literal_switch { arms; default; _ } ->
      List.exists (fun (_, body) -> statement_calls id body) arms
      || statement_calls id default
  | Unreachable -> false

let calls_itself (d : Erase.definition) = statement_calls d.id d.body

let take_calls st =
  let calls = st.pending in
  st.pending <- None;
  calls

let rec before copies = function
  | Nat_jit.Plan.Straight block ->
      Nat_jit.Plan.Straight
        { block with steps = Array.append copies block.steps }
  | Nat_jit.Plan.Loop next ->
      Nat_jit.Plan.Loop
        {
          next with
          setup =
            { next.setup with steps = Array.append copies next.setup.steps };
        }

(* Assemble from the last call backwards. *)
and assemble resume (call : call) =
  let resume =
    match resume with
    | Some (slot, suffix) when call.copies <> empty ->
        Some (slot, before call.copies suffix)
    | Some _ -> resume
    | None when call.copies <> empty ->
        refuse "expected a continuation for a record result"
    | None -> None
  in
  let code =
    Nat_jit.Plan.Loop
      {
        setup =
          { steps = Array.of_list (List.rev call.setup); output = call.active };
        base = call.base;
        initial = call.initial;
        body = call.body;
        resume;
      }
  in
  match call.prior with
  | None -> code
  | Some prior -> assemble (Some (prior.slot, code)) prior

let prepend pending suffix =
  match pending with
  | None -> suffix
  | Some (last : call) -> assemble (Some (last.slot, suffix)) last

let natural digits =
  match int_of_string_opt digits with
  | Some n when n >= 0 && String.for_all (fun c -> c >= '0' && c <= '9') digits
    ->
      n
  | _ -> raise_notrace Range

let primitive_name = function
  | Erase.Nat_add -> "Nat addition"
  | Nat_sub -> "Nat subtraction"
  | Nat_mul -> "Nat multiplication"
  | Nat_equal -> "Nat equality"
  | Nat_less -> "Nat comparison"
  | Nat_div_helper -> "div-helper"
  | Nat_mod_helper -> "mod-helper"
  | Char_to_nat | Nat_to_char | Char_equal | Char_property _ | Char_upper
  | Char_lower | Show_char ->
      "characters"
  | Show_string | Show_nat | Show_int _ | String_to_list _ | String_from_list _
  | String_uncons _ | String_append | String_equal ->
      "strings"
  | Float_equal | Float_less | Float_le | Float_infinite | Float_nan
  | Float_negative_zero | Float_safe_integer | Float_add | Float_sub | Float_mul
  | Float_div | Float_negate | Float_sqrt | Float_from_nat ->
      "floats"
  | Word_to_nat | Word_from_nat -> "machine words"
  | Force -> "primForce applications"

let lookup env local =
  match List.assoc_opt local env.locals with
  | Some value -> value
  | None -> refuse "a local outside its scope"

let bind env local value = { env with locals = (local, value) :: env.locals }

(* The checker verifies the defining equations of both division helpers.
   If n ∸ j = suc r, div-helper k m n j = k + suc (r / (m + 1)) and
   mod-helper k m n j = r mod (m + 1). Otherwise they return k and k + n.
   With j = m the first is k + n / (m + 1). With k = 0 as well, the
   second is n mod (m + 1). This is the HIR front end's lowering. *)
let divide st quotient k m n j =
  let by x =
    match m with
    | Nat_jit.Plan.Literal m when m = max_int ->
        if quotient then Nat_jit.Plan.Literal 0 else x
    | _ ->
        (match m with
        | Nat_jit.Plan.Literal _ -> ()
        | _ ->
            if st.divisions = 8 then
              raise_notrace
                (Bound "expected at most 8 runtime natural divisions");
            st.divisions <- st.divisions + 1);
        emit st (if quotient then Nat_jit.Plan.Quotient else Remainder) x m
  in
  let add k x =
    match k with Nat_jit.Plan.Literal 0 -> x | _ -> emit st Plus k x
  in
  match k with
  | _ when j = m && quotient -> add k (by n)
  | Nat_jit.Plan.Literal 0 when j = m -> by n
  | _ ->
      (* A quotient of r is at most r, so its successor fits. *)
      let t = emit st Minus n j in
      let zero_steps, zero_output =
        branch st t true (fun () -> if quotient then k else add k n)
      in
      let successor_steps, successor_output =
        branch st t false (fun () ->
            let r = emit st Difference t (Nat_jit.Plan.Literal 1) in
            if quotient then
              add k (emit st Index_sum (by r) (Nat_jit.Plan.Literal 1))
            else by r)
      in
      assign st (fun dst ->
          Nat_jit.Plan.Split
            {
              dst;
              test = t;
              zero = { steps = zero_steps; output = zero_output };
              successor = { steps = successor_steps; output = successor_output };
            })

let changed name =
  name
  ^ " changes a parameter or skips a predecessor in its recursive call, which \
     needs another fold schedule"

(* The argument of a recursive call that moves a parameter by a stride:
   [x + y] or [x ∸ y] with a fixed [y], [y + x] with a fixed [y], [x + n],
   [x ∸ n] or [n + x] with a positive literal, or [suc] applied n times.
   Return the moved local and the stride. *)
let update ~spend name fixed (e : Erase.expr) =
  let mismatch () = refuse (changed name) in
  let literal digits =
    match natural digits with
    | n when n > 0 -> Nat_jit.Plan.Literal n
    | _ -> mismatch ()
  in
  let right (op : Erase.primitive) step =
    match op with
    | Nat_add -> Increase step
    | Nat_sub -> Decrease step
    | _ -> mismatch ()
  in
  match e with
  | Primitive (((Nat_add | Nat_sub | Nat_mul) as op), [ Local j; Local k ]) -> (
      spend ();
      match fixed k with
      | Some step -> (j, right op step)
      | None -> (
          if op <> Nat_add then mismatch ();
          match fixed j with
          | Some step -> (k, Increase step)
          | None -> mismatch ()))
  | Primitive
      (((Nat_add | Nat_sub | Nat_mul) as op), [ Local j; Literal (Natural n) ])
    ->
      spend ();
      (j, right op (literal n))
  | Primitive (op, [ Literal (Natural n); Local j ]) ->
      spend ();
      if op <> Nat_add then mismatch ();
      (j, Increase (literal n))
  | _ ->
      let rec count n (e : Erase.expr) =
        match e with
        | Construct (Natural_suc, [ e ]) ->
            spend ();
            count (n + 1) e
        | Local j when n > 0 -> (j, Increase (Nat_jit.Plan.Literal n))
        | _ -> mismatch ()
      in
      count 0 e

(* The first recursive call of a step clause, before any split, fixes each
   parameter's stride, as in the HIR front end's lookahead. *)
let rec first_call id (e : Erase.expr) =
  match e with
  | Call (callee, args) when callee = id -> Some args
  | Call (_, args)
  | Closure (_, args)
  | Construct (_, args)
  | Primitive (_, args) ->
      List.find_map (first_call id) args
  | Apply (fn, args) -> List.find_map (first_call id) (fn :: args)
  | If (c, t, f, _) -> List.find_map (first_call id) [ c; t; f ]
  | Lambda (_, body) | Field (body, _, _) -> first_call id body
  | Lazy_record (_, values) ->
      List.find_map (first_call id) (Array.to_list values)
  | Local _ | Erased | Literal _ | Constant _ | Foreign _ -> None

(* A clause that splits again only on Booleans, as a step must. *)
let rec single (s : Erase.stmt) =
  match s with
  | Return _ -> true
  | Let (_, _, rest) -> single rest
  | Switch { kind = Boolean_switch; arms; default; _ } ->
      List.for_all (fun (a : Erase.arm) -> single a.body) arms
      && Option.fold ~none:true ~some:single default
  | Switch _ | Literal_switch _ | Again _ | Unreachable -> false

(* The arguments of every call of [id], in evaluation order. *)
let rec calls_of id (e : Erase.expr) =
  match e with
  | Call (callee, args) ->
      (if callee = id then [ args ] else [])
      @ List.concat_map (calls_of id) args
  | Closure (_, args) | Construct (_, args) | Primitive (_, args) ->
      List.concat_map (calls_of id) args
  | Apply (fn, args) -> List.concat_map (calls_of id) (fn :: args)
  | If (c, t, f, _) -> List.concat_map (calls_of id) [ c; t; f ]
  | Lambda (_, body) | Field (body, _, _) -> calls_of id body
  | Lazy_record (_, values) ->
      List.concat_map (calls_of id) (Array.to_list values)
  | Local _ | Erased | Literal _ | Constant _ | Foreign _ -> []

let rec statement_calls_of id (s : Erase.stmt) =
  match s with
  | Return e -> calls_of id e
  | Let (_, e, rest) -> calls_of id e @ statement_calls_of id rest
  | Again args -> List.concat_map (calls_of id) args
  | Switch { arms; default; _ } ->
      List.concat_map (fun (a : Erase.arm) -> statement_calls_of id a.body) arms
      @ Option.fold ~none:[] ~some:(statement_calls_of id) default
  | Literal_switch { arms; default; _ } ->
      List.concat_map (fun (_, body) -> statement_calls_of id body) arms
      @ statement_calls_of id default
  | Unreachable -> []

let rec first_step_call id (s : Erase.stmt) =
  match s with
  | Return e -> first_call id e
  | Let (_, e, rest) -> (
      match first_call id e with
      | Some args -> Some args
      | None -> first_step_call id rest)
  | Switch _ | Literal_switch _ | Again _ | Unreachable -> None

(* Evaluate left to right, as the eraser fixes (decision 1338). *)
let rec in_order f = function
  | [] -> []
  | x :: rest ->
      let y = f x in
      y :: in_order f rest
