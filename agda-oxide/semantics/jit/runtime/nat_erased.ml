(* The erased front end of the unary compiler (decision 1354). It reads the
   lifted erased IR of the JavaScript and Wasm backends and builds the
   native plan. Straight code is inlined, a definition whose
   body contains [Again] becomes a tail loop, and a supported structural
   recursion becomes a fold. *)

type front_end = Nat_jit.front_end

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

let rec expression st env (e : Erase.expr) =
  visit st;
  match e with
  | Local local -> lookup env local
  | Erased -> Absent
  | Literal (Natural digits) -> Word (Nat_jit.Plan.Literal (natural digits))
  | Literal (Boolean b) -> Word (Nat_jit.Plan.Literal (if b then 1 else 0))
  | Literal (Text _) -> refuse "strings are not lowered to native code"
  | Literal (Character _) -> refuse "characters are not lowered to native code"
  | Literal (Float _) -> refuse "floats are not lowered to native code"
  | Literal (Word _) -> refuse "machine words are not lowered to native code"
  | Constant id -> call st env id []
  | Call (id, args) -> (
      match st.recurrence with
      | Some r when r.fold = id -> recur st env r id args
      | _ -> call st env id (in_order (expression st env) args))
  | Apply _ ->
      refuse "a call of an unknown function is not lowered to native code"
  | Lambda _ | Closure _ -> refuse "closures are not lowered to native code"
  | Foreign _ -> refuse "foreign code is not lowered to native code"
  | Lazy_record _ -> refuse "lazy records are not lowered to native code"
  | If (condition, if_true, if_false, written) ->
      (* The HIR front end reads a selector such as [if_then_else_] as a
         strict call, so an overflow in the discarded argument still
         rejects the input. Evaluate all three parts in the selector's
         argument order, so the first failure is the same, then select
         each word. *)
      let parts = [| condition; if_true; if_false |] in
      let values = Array.make 3 Absent in
      List.iter
        (fun (_, part) -> values.(part) <- expression st env parts.(part))
        (List.sort compare
           [
             (written.condition, 0); (written.if_true, 1); (written.if_false, 2);
           ]);
      let test = word values.(0) in
      merge st test (empty, values.(2)) (empty, values.(1))
  | Field (record, index, _) -> (
      match expression st env record with
      | Tuple fields when index >= 0 && index < Array.length fields ->
          fields.(index)
      | _ -> refuse "expected a projection of a record value")
  | Construct (shape, args) -> construct st env shape args
  | Primitive (op, args) -> primitive st env op args

and construct st env (shape : Erase.shape) args =
  match (shape, args) with
  | Natural_zero, [] -> Word (Nat_jit.Plan.Literal 0)
  | Natural_suc, [ argument ] -> (
      (* The successor of a predecessor bound by a successor arm is the
         scrutinee itself, which needs no range check. *)
      let pred = word (expression st env argument) in
      match List.assoc_opt pred env.successors with
      | Some succ -> Word succ
      | None -> Word (emit st Plus pred (Nat_jit.Plan.Literal 1)))
  | Boolean_constructor b, [] ->
      Word (Nat_jit.Plan.Literal (if b then 1 else 0))
  (* A constructor without retained fields is the odd word 2·tag + 1. One
     with fields is the even offset of an arena cell with that header. *)
  | Tagged { tag; fields = 0; _ }, [] ->
      Word (Nat_jit.Plan.Literal ((2 * tag) + 1))
  | Tagged { tag; fields; _ }, _ when List.length args = fields ->
      let words =
        Array.of_list (in_order (fun a -> word (expression st env a)) args)
      in
      st.heap <- true;
      Word
        (assign st (fun dst ->
             Nat_jit.Plan.Allocate { dst; tag = (2 * tag) + 1; fields = words }))
  | Record { names; _ }, _ when List.length args = Array.length names ->
      Tuple (Array.of_list (in_order (expression st env) args))
  | _ -> refuse "a constructor applied to an unexpected number of fields"

and primitive st env (op : Erase.primitive) args =
  let words () = in_order (fun a -> word (expression st env a)) args in
  let binary operation =
    match words () with
    | [ left; right ] -> Word (emit st operation left right)
    | _ -> refuse ("a partial application of " ^ primitive_name op)
  in
  match op with
  | Nat_add -> binary Plus
  | Nat_sub -> binary Minus
  | Nat_mul -> binary Times
  | Nat_equal -> binary Equal
  | Nat_less -> binary Less
  | Nat_div_helper | Nat_mod_helper -> (
      match words () with
      | [ k; m; n; j ] -> Word (divide st (op = Nat_div_helper) k m n j)
      | _ -> refuse ("a partial application of " ^ primitive_name op))
  | _ -> refuse (primitive_name op ^ " are not lowered to native code")

(* Inline nonrecursive definitions, charging the body again at each call.
   A definition with [Again] becomes a tail loop. Other recursion needs a
   fold schedule. *)
and call st env id values =
  match Hashtbl.find_opt st.definitions id with
  | None -> refuse ("no erased definition " ^ string_of_int id)
  | Some (d : Erase.definition) ->
      if List.mem id st.inlining then
        refuse
          (d.agda_name
         ^ " recurses other than by a tail call, which needs a fold schedule");
      if List.length d.parameters <> List.length values then
        refuse ("a call of " ^ d.agda_name ^ " with the wrong argument count");
      if d.loops then (
        if calls_itself d then
          refuse (d.agda_name ^ " mixes a tail call with another recursive call");
        tail_loop st d values)
      else if calls_itself d then fold st d values
      else inline st env d values

and inline st env (d : Erase.definition) values =
  let callee =
    {
      locals = List.combine d.parameters values;
      successors = env.successors;
      known = env.known;
    }
  in
  let outer = st.inlining in
  st.inlining <- d.id :: outer;
  let result = statement st None callee d.body in
  st.inlining <- outer;
  result

(* A recursive call inside a fold's step is read without evaluating its
   arguments, as the HIR front end reads it: each must be the value the
   clause sees, changed by the parameter's stride. A Boolean literal may
   stand for a parameter an enclosing Boolean arm fixes to it. *)
and recur st env r id args =
  let name =
    match Hashtbl.find_opt st.definitions id with
    | Some (d : Erase.definition) -> d.agda_name
    | None -> string_of_int id
  in
  let mismatch () = refuse (changed name) in
  if List.length args <> Array.length r.expected then mismatch ();
  let answer = ref r.answer in
  List.iteri
    (fun i (arg : Erase.expr) ->
      visit st;
      let expected = r.expected.(i) in
      match (r.strides.(i), arg, r.recent) with
      | Unchanged, Local local, Some (position, index, recent)
        when i = position && List.assoc_opt local env.locals = Some (Word index)
        ->
          answer := Word recent
      | ( Unchanged,
          Construct (Natural_suc, [ Local local ]),
          Some (position, _, recent) )
        when i = position && List.assoc_opt local env.locals = Some expected ->
          visit st;
          answer := Word recent
      | _ -> (
          match (r.strides.(i), arg) with
          | ((Increase step | Decrease step) as wanted), _ ->
              let fixed local =
                match List.assoc_opt local env.locals with
                | Some (Word operand) when operand = step -> Some step
                | _ -> None
              in
              let local, stride =
                update ~spend:(fun () -> visit st) name fixed arg
              in
              if
                stride <> wanted
                || List.assoc_opt local env.locals <> Some expected
              then mismatch ()
          | ( Unchanged,
              (Construct (Boolean_constructor b, []) | Literal (Boolean b)) )
            -> (
              let word = if b then 1 else 0 in
              match expected with
              | Word (Nat_jit.Plan.Literal w) when w = word -> ()
              | Word operand when List.assoc_opt operand env.known = Some word
                ->
                  ()
              | _ -> mismatch ())
          | Unchanged, Local local ->
              if List.assoc_opt local env.locals <> Some expected then
                mismatch ()
          | Unchanged, _ -> mismatch ()))
    args;
  !answer

(* A primitive recursion on one natural parameter with every other
   parameter fixed or changed by a stride. The seed
   runs once before the loop, under the call's guard. The loop carries the
   remaining depth, the index and the answer f(index), and its step reads
   f(index) wherever the definition calls itself. *)
and fold st (d : Erase.definition) values =
  (* A Boolean split on a parameter the call fixes to a literal selects its
     arm once, so the recursion that passes the same literal sees one
     clause per arm (the HIR front end's settling). *)
  let rec settle (s : Erase.stmt) =
    match s with
    | Switch { scrutinee; kind = Boolean_switch; arms; _ } -> (
        match List.assoc_opt scrutinee (List.combine d.parameters values) with
        | Some (Word (Nat_jit.Plan.Literal word)) when word = 0 || word = 1 -> (
            visit st;
            match List.find_opt (fun (a : Erase.arm) -> a.tag = word) arms with
            | Some arm -> settle arm.body
            | None -> s)
        | _ -> s)
    | _ -> s
  in
  let position, zero, successor, pred =
    match settle d.body with
    | Switch { scrutinee; kind = Natural_switch; arms; default = None; _ } -> (
        let rec find i = function
          | [] ->
              refuse (d.agda_name ^ " splits on a value other than a parameter")
          | p :: _ when p = scrutinee -> i
          | _ :: rest -> find (i + 1) rest
        in
        let position = find 0 d.parameters in
        match
          ( List.find_opt (fun (a : Erase.arm) -> a.tag = 0) arms,
            List.find_opt (fun (a : Erase.arm) -> a.tag = 1) arms )
        with
        | Some zero, Some ({ binds = [ (pred, _) ]; _ } as successor) ->
            (position, zero.body, successor.body, pred)
        | _ -> refuse (d.agda_name ^ " lacks a zero or successor clause"))
    | _ ->
        refuse
          (d.agda_name
         ^ " recurses without a split on a natural parameter, which needs \
            another fold schedule")
  in
  if statement_calls d.id zero then
    refuse (d.agda_name ^ " calls itself in its zero clause");
  match successor with
  | Switch { scrutinee; kind = Natural_switch; arms; default = None; _ }
    when scrutinee = pred ->
      two_seeds st d values position zero pred arms
  | _ -> one_seed st d values position zero successor pred

and one_seed st (d : Erase.definition) values position zero successor pred =
  (* As in the HIR front end, a successor clause that splits again, other
     than on a Boolean, needs another schedule: a second split on the
     predecessor is the two-seed schedule. *)
  if not (single successor) then
    refuse
      (d.agda_name
     ^ " splits again in its successor clause, which needs another fold \
        schedule");
  let arity = List.length values in
  let initial = Array.of_list values in
  let strides =
    let strides = Array.make arity Unchanged in
    (match if arity = 1 then None else first_step_call d.id successor with
    | None -> ()
    | Some args ->
        (* A stride given by a local is fixed when the call passes that
           local unchanged at another position. *)
        let fixed local =
          let rec from i = function
            | [] -> None
            | (Erase.Local l : Erase.expr) :: _ when l = local && i <> position
              ->
                Some (word initial.(i))
            | _ :: rest -> from (i - 1) rest
          in
          from (arity - 1) (List.rev args)
        in
        List.iteri
          (fun i (arg : Erase.expr) ->
            match arg with
            | Local _
            | Construct (Boolean_constructor _, [])
            | Literal (Boolean _) ->
                ()
            | _ when i = position -> refuse (changed d.agda_name)
            | _ ->
                strides.(i) <- snd (update ~spend:ignore d.agda_name fixed arg))
          args);
    strides
  in
  if st.loops = max_loops then raise_notrace Loops;
  st.loops <- st.loops + 1;
  let n = word initial.(position) in
  let formals current values =
    List.mapi
      (fun i parameter ->
        (parameter, if i = position then Word current else values.(i)))
      d.parameters
  in
  let distance product step depth =
    match step with
    | Nat_jit.Plan.Literal 1 -> depth
    | _ -> emit st product step depth
  in
  (* Recover a decreasing parameter from its original value. Once
     subtraction reaches zero the terminal value alone loses the
     distance. *)
  let decrease start step depth =
    emit st Minus start (distance Capped_product step depth)
  in
  let active = suspend st in
  (* The enclosing arms are lifted into [active]. As in the HIR front end,
     which compiles a fold after reading its caller, the seed and the
     terminal values are guarded by [active] alone. *)
  let outer_path = st.path in
  st.path <- [];
  (* Check the total distance before adding it to the parameter. Even a
     discarded seed checks both operations on the active path. *)
  let terminal =
    Array.mapi
      (fun i value ->
        match strides.(i) with
        | Increase step ->
            Word
              (guarded st active (fun () ->
                   emit st Plus (word value) (distance Times step n)))
        | Decrease step -> Word (decrease (word value) step n)
        | Unchanged -> value)
      initial
  in
  let outer_inlining = st.inlining in
  st.inlining <- d.id :: outer_inlining;
  (* The seed's own loops become calls before this one. Its retained
     fields determine the shape of the answer carried by the loop. *)
  let initialize () =
    let seed =
      statement st None
        { empty_env with locals = formals (Nat_jit.Plan.Literal 0) terminal }
        zero
    in
    (* Bound the shape before duplicating or flattening
       shared fields. *)
    let rec check depth words = function
      | Word _ | Any _ ->
          if words = 8 then refuse "expected at most eight fold result words";
          words + 1
      | Tuple fields ->
          if depth = 0 then
            refuse "expected at most eight nested records in a fold result";
          if Array.length fields = 0 then
            refuse "expected a nonempty record in a fold result";
          Array.fold_left (check (depth - 1)) words fields
      | Absent -> refuse "an erased value in a fold result"
    in
    ignore (check 8 0 seed);
    seed
  in
  let seed =
    match active with
    | Nat_jit.Plan.Literal 1 -> initialize ()
    | _ -> (
        let ((steps, output) as selected) = branch st active false initialize in
        match output with
        | Tuple _ ->
            merge st active
              (empty, shaped output (Nat_jit.Plan.Literal 0))
              selected
        | _ -> Word (under st active false { steps; output = word output }))
  in
  let carry rest index = function
    | Tuple _ as value -> Array.of_list (rest :: index :: flatten value)
    | value -> [| rest; index; word value |]
  in
  let state = carry n (Nat_jit.Plan.Literal 0) seed in
  let setup = st.instructions in
  let slot = fresh st in
  let base = st.count in
  st.count <- base + (2 * Array.length state);
  let outer_pending = st.pending in
  st.instructions <- [];
  st.path <-
    (match active with
    | Nat_jit.Plan.Literal 1 -> []
    | _ -> [ { test = active; on_zero = false; prefix = [] } ]);
  st.pending <- None;
  let test = Nat_jit.Plan.Register base
  and index = Nat_jit.Plan.Register (base + 1)
  and first = Nat_jit.Plan.Register (base + 2) in
  let answer = fst (rebuild seed (base + 2)) in
  let successor_steps, repeat =
    branch st test false (fun () ->
        let rest = emit st Difference test (Nat_jit.Plan.Literal 1) in
        let next = emit st Index_sum index (Nat_jit.Plan.Literal 1) in
        (* For an increase, k + 1 <= n bounds the product by the checked
           distance. For a decrease, rest is the depth of the original
           recursive call. *)
        let expected =
          Array.mapi
            (fun i value ->
              match strides.(i) with
              | Unchanged -> value
              | Decrease step -> Word (decrease (word initial.(i)) step rest)
              | Increase step ->
                  Word
                    (emit st Difference (word value)
                       (distance Bounded_product step next)))
            terminal
        in
        let outer_recurrence = st.recurrence in
        st.recurrence <-
          Some
            {
              fold = d.id;
              expected =
                Array.mapi
                  (fun i value -> if i = position then Word index else value)
                  expected;
              strides;
              answer;
              recent = None;
            };
        let value =
          statement st None
            {
              locals = (pred, Word index) :: formals next expected;
              successors = [ (index, next) ];
              known = [];
            }
            successor
        in
        st.recurrence <- outer_recurrence;
        if not (same_shape seed value) then
          refuse "a recursive call changed the shape of its fold result";
        let args = carry rest next value in
        assign st (fun dst -> Nat_jit.Plan.Repeat { dst; base; args }))
  in
  let output =
    assign st (fun dst ->
        Nat_jit.Plan.Split
          {
            dst;
            test;
            zero = { steps = empty; output = first };
            successor = { steps = successor_steps; output = repeat };
          })
  in
  let suffix = Nat_jit.Plan.Straight (finish st output) in
  let body = prepend (take_calls st) suffix in
  st.instructions <- [];
  st.path <- outer_path;
  st.inlining <- outer_inlining;
  let result, copies = loop_result st slot answer (flatten answer) in
  st.pending <-
    Some
      {
        setup;
        active;
        slot;
        base;
        initial = state;
        body;
        copies;
        prior = outer_pending;
      };
  result

(* Compile the loop now, so its result shape is known to the code after
   the call. Its setup is everything before the call, with the enclosing
   arms lifted out by [suspend]; the code after the call becomes its
   continuation in [assemble]. *)
and tail_loop st (d : Erase.definition) values =
  if st.loops = max_loops then raise_notrace Loops;
  st.loops <- st.loops + 1;
  let initial = Array.of_list (List.concat_map flatten values) in
  let width = Array.length initial in
  if width > max_state then refuse "expected at most 63 loop words";
  if width = 0 then refuse "expected a tail loop with state";
  let active = suspend st in
  let setup = st.instructions in
  let slot = fresh st in
  let base = st.count in
  st.count <- base + (2 * width);
  let outer_path = st.path and outer_pending = st.pending in
  let outer_inlining = st.inlining in
  st.instructions <- [];
  (* A suspended iteration keeps the outer registers live. Guard every
     prefix lifted from the body, even inside a skipped outer call. *)
  st.path <-
    (match active with
    | Nat_jit.Plan.Literal 1 -> []
    | _ -> [ { test = active; on_zero = false; prefix = [] } ]);
  st.pending <- None;
  st.inlining <- d.id :: outer_inlining;
  let formals =
    let next = ref base in
    in_order
      (fun value ->
        let formal, after = rebuild value !next in
        next := after;
        formal)
      values
  in
  let output =
    statement st
      (Some { base; template = values })
      { empty_env with locals = List.combine d.parameters formals }
      d.body
  in
  st.inlining <- outer_inlining;
  let leaves = flatten output in
  let first =
    match leaves with
    | first :: _ -> first
    | [] -> refuse "expected a loop result with a word"
  in
  let suffix = Nat_jit.Plan.Straight (finish st first) in
  let body = prepend (take_calls st) suffix in
  st.instructions <- [];
  st.path <- outer_path;
  let result, copies = loop_result st slot output leaves in
  st.pending <-
    Some
      {
        setup;
        active;
        slot;
        base;
        initial;
        body;
        copies;
        prior = outer_pending;
      };
  result

(* A recursion whose successor clause splits its predecessor again, with
   seeds for zero and one and every other parameter unchanged: the HIR
   front end's two-seed schedule. A step that reads only the older answer
   f(k) takes floor(n / 2) steps from the seed its parity selects. One
   that reads only the recent answer f(k + 1) starts from f(1). One that
   reads both carries both and needs both seeds for n ≥ 2. *)
and two_seeds st (d : Erase.definition) values position zero pred arms =
  let at_one, step, second =
    match
      ( List.find_opt (fun (a : Erase.arm) -> a.tag = 0) arms,
        List.find_opt (fun (a : Erase.arm) -> a.tag = 1) arms )
    with
    | Some one, Some ({ binds = [ (second, _) ]; _ } as step) ->
        (one.body, step.body, second)
    | _ -> refuse (d.agda_name ^ " lacks a one or successor clause")
  in
  if statement_calls d.id at_one then
    refuse (d.agda_name ^ " calls itself in its clause for one");
  if not (single at_one && single step) then
    refuse
      (d.agda_name
     ^ " splits again in its successor clause, which needs another fold \
        schedule");
  (* Which answers the step reads decides the schedule, as the HIR front
     end's refinement does. *)
  let older, recent =
    List.fold_left
      (fun (older, recent) (args : Erase.expr list) ->
        match List.nth_opt args position with
        | Some (Local local) when local = second -> (true, recent)
        | Some (Local local) when local = pred -> (older, true)
        | Some (Construct (Natural_suc, [ Local local ])) when local = second ->
            (older, true)
        | _ -> refuse (changed d.agda_name))
      (false, false)
      (statement_calls_of d.id step)
  in
  let history =
    match (older, recent) with
    | true, true -> `Both
    | true, false -> `Older
    | false, true -> `Recent
    | false, false -> refuse (changed d.agda_name)
  in
  if st.loops = max_loops then raise_notrace Loops;
  st.loops <- st.loops + 1;
  let initial = Array.of_list values in
  let n = word initial.(position) in
  let formals current =
    List.mapi
      (fun i parameter ->
        (parameter, if i = position then Word current else initial.(i)))
      d.parameters
  in
  let active = suspend st in
  (* The enclosing arms are lifted into [active]. As in the HIR front end,
     which compiles a fold after reading its caller, the seed and the
     terminal values are guarded by [active] alone. *)
  let outer_path = st.path in
  st.path <- [];
  let outer_inlining = st.inlining in
  st.inlining <- d.id :: outer_inlining;
  let initialize () =
    word
      (statement st None
         { empty_env with locals = formals (Nat_jit.Plan.Literal 0) }
         zero)
  in
  let one () =
    word
      (statement st None
         {
           empty_env with
           locals =
             (pred, Word (Nat_jit.Plan.Literal 0))
             :: formals (Nat_jit.Plan.Literal 1);
           successors = [ (Nat_jit.Plan.Literal 0, Nat_jit.Plan.Literal 1) ];
         }
         at_one)
  in
  let split test (zero_steps, zero_output) (successor_steps, successor_output) =
    assign st (fun dst ->
        Nat_jit.Plan.Split
          {
            dst;
            test;
            zero = { steps = zero_steps; output = zero_output };
            successor = { steps = successor_steps; output = successor_output };
          })
  in
  let state =
    match history with
    | `Both ->
        (* Inputs zero and one evaluate only their own seed. For larger
           inputs compute both seeds in ascending order. *)
        let rest = emit st Minus n (Nat_jit.Plan.Literal 1) in
        let need_zero = split n (empty, Nat_jit.Plan.Literal 1) (empty, rest) in
        let older =
          guarded st active (fun () -> guarded st need_zero initialize)
        in
        let recent =
          guarded st active (fun () ->
              let successor = branch st n false one in
              split n (empty, older) successor)
        in
        [| rest; Nat_jit.Plan.Literal 0; recent; older |]
    | `Recent | `Older ->
        (* A single predecessor reaches only one seed. With stride two,
           start at the low bit and leave an even distance. *)
        let start =
          if history = `Older then emit st Bit_and n (Nat_jit.Plan.Literal 1)
          else n
        in
        let seed =
          guarded st active (fun () ->
              let zero = branch st start true initialize in
              let successor = branch st start false one in
              split start zero successor)
        in
        if history = `Older then [| emit st Difference n start; start; seed |]
        else
          [|
            emit st Minus n (Nat_jit.Plan.Literal 1);
            Nat_jit.Plan.Literal 0;
            seed;
          |]
  in
  let width = Array.length state in
  let setup = st.instructions in
  let slot = fresh st in
  let base = st.count in
  st.count <- base + (2 * width);
  let outer_pending = st.pending in
  st.instructions <- [];
  st.path <-
    (match active with
    | Nat_jit.Plan.Literal 1 -> []
    | _ -> [ { test = active; on_zero = false; prefix = [] } ]);
  st.pending <- None;
  let test = Nat_jit.Plan.Register base
  and index = Nat_jit.Plan.Register (base + 1)
  and answer = Nat_jit.Plan.Register (base + 2) in
  (* The answer holds f(index) for an older-only step and f(index + 1)
     otherwise. Only a rolling step also carries f(index). *)
  let successor =
    branch st test false (fun () ->
        let rest =
          emit st Difference test
            (Nat_jit.Plan.Literal (if history = `Older then 2 else 1))
        in
        let next = emit st Index_sum index (Nat_jit.Plan.Literal 1) in
        let older =
          if history = `Both then Nat_jit.Plan.Register (base + 3) else answer
        in
        let current = emit st Index_sum next (Nat_jit.Plan.Literal 1) in
        let outer_recurrence = st.recurrence in
        st.recurrence <-
          Some
            {
              fold = d.id;
              expected =
                Array.mapi
                  (fun i value -> if i = position then Word index else value)
                  initial;
              strides = Array.make (Array.length initial) Unchanged;
              answer = Word older;
              recent = Some (position, next, answer);
            };
        let value =
          word
            (statement st None
               {
                 locals =
                   (second, Word index) :: (pred, Word next) :: formals current;
                 successors = [ (index, next); (next, current) ];
                 known = [];
               }
               step)
        in
        st.recurrence <- outer_recurrence;
        let args =
          match history with
          | `Both -> [| rest; next; value; answer |]
          | `Recent -> [| rest; next; value |]
          | `Older -> [| rest; current; value |]
        in
        assign st (fun dst -> Nat_jit.Plan.Repeat { dst; base; args }))
  in
  let output = split test (empty, answer) successor in
  let suffix = Nat_jit.Plan.Straight (finish st output) in
  let body = prepend (take_calls st) suffix in
  st.instructions <- [];
  st.path <- outer_path;
  st.inlining <- outer_inlining;
  st.pending <-
    Some
      {
        setup;
        active;
        slot;
        base;
        initial = state;
        body;
        copies = empty;
        prior = outer_pending;
      };
  Word (Nat_jit.Plan.Register slot)

(* A [Return] is charged through its expression, as a HIR body is through
   its term. *)
and statement st loop env (s : Erase.stmt) =
  (match s with Return _ -> () | _ -> visit st);
  match s with
  | Return e -> expression st env e
  | Let (local, e, rest) ->
      let value = expression st env e in
      statement st loop (bind env local value) rest
  | Unreachable -> Any (unreachable st)
  | Again args -> (
      match loop with
      | None -> refuse "a tail call outside its loop"
      | Some { base; template } ->
          let values = in_order (expression st env) args in
          if
            List.length values <> List.length template
            || not (List.for_all2 same_shape values template)
          then refuse "a tail call changed the shape of its loop state";
          let args = Array.of_list (List.concat_map flatten values) in
          Any (assign st (fun dst -> Nat_jit.Plan.Repeat { dst; base; args })))
  | Switch { scrutinee; kind; arms; default; _ } ->
      switch st loop env (lookup env scrutinee) kind arms default
  | Literal_switch { scrutinee; arms; default } ->
      let value = word (lookup env scrutinee) in
      let rec chain = function
        | [] -> statement st loop env default
        | (Erase.Natural digits, body) :: rest ->
            let test =
              emit st Equal value (Nat_jit.Plan.Literal (natural digits))
            in
            let zero = branch st test true (fun () -> chain rest) in
            let successor =
              branch st test false (fun () -> statement st loop env body)
            in
            merge st test zero successor
        | _ -> refuse "a literal split on a value other than a natural"
      in
      chain arms

and switch st loop env scrutinee (kind : Erase.switch_kind) arms default =
  let arm tag = List.find_opt (fun (a : Erase.arm) -> a.tag = tag) arms in
  let fallback () =
    match default with
    | Some s -> statement st loop env s
    | None -> Any (unreachable st)
  in
  let enter env = function
    | Some (a : Erase.arm) -> statement st loop env a.body
    | None -> fallback ()
  in
  match kind with
  | Natural_switch ->
      let test = word scrutinee in
      let zero = branch st test true (fun () -> enter env (arm 0)) in
      let successor =
        branch st test false (fun () ->
            match arm 1 with
            | None -> fallback ()
            | Some a ->
                let pred = emit st Difference test (Nat_jit.Plan.Literal 1) in
                let env =
                  match a.binds with
                  | [ (local, _) ] ->
                      {
                        env with
                        locals = (local, Word pred) :: env.locals;
                        successors = (pred, test) :: env.successors;
                      }
                  | [] -> env
                  | _ -> refuse "a successor arm with several fields"
                in
                statement st loop env a.body)
      in
      merge st test zero successor
  | Boolean_switch ->
      let test = word scrutinee in
      let within word = { env with known = (test, word) :: env.known } in
      let zero = branch st test true (fun () -> enter (within 0) (arm 0)) in
      let successor =
        branch st test false (fun () -> enter (within 1) (arm 1))
      in
      merge st test zero successor
  | Record_split -> (
      match (scrutinee, arms) with
      | Tuple fields, [ (a : Erase.arm) ]
        when List.length a.binds = Array.length fields ->
          let env =
            List.fold_left2
              (fun env (local, _) value -> bind env local value)
              env a.binds (Array.to_list fields)
          in
          statement st loop env a.body
      | _ -> refuse "expected a split of a record value")
  | Tagged_switch ->
      (* The tag is an odd word itself, or the header of a cell. Test each
         present arm's tag in turn. Without another default, the last arm
         takes every remaining tag, since absurd arms never occur. An arm
         with fields loads them from the cell, in order. *)
      let value = word scrutinee in
      let cells = List.exists (fun (a : Erase.arm) -> a.binds <> []) arms in
      let tag =
        if not cells then value
        else (
          st.heap <- true;
          let odd = emit st Bit_and value (Nat_jit.Plan.Literal 1) in
          let header_steps, header =
            branch st odd true (fun () ->
                assign st (fun dst ->
                    Nat_jit.Plan.Load { dst; cell = value; index = 0 }))
          in
          let word_steps, word = branch st odd false (fun () -> value) in
          assign st (fun dst ->
              Nat_jit.Plan.Split
                {
                  dst;
                  test = odd;
                  zero = { steps = header_steps; output = header };
                  successor = { steps = word_steps; output = word };
                }))
      in
      let open_default =
        match default with None | Some Unreachable -> false | Some _ -> true
      in
      let fields (a : Erase.arm) () =
        let env, _ =
          List.fold_left
            (fun (env, index) (local, _) ->
              let field =
                assign st (fun dst ->
                    Nat_jit.Plan.Load { dst; cell = value; index })
              in
              (bind env local (Word field), index + 1))
            (env, 1) a.binds
        in
        statement st loop env a.body
      in
      let rec chain = function
        | [] -> fallback ()
        | [ a ] when not open_default -> fields a ()
        | (a : Erase.arm) :: rest ->
            let test =
              emit st Equal tag (Nat_jit.Plan.Literal ((2 * a.tag) + 1))
            in
            let zero = branch st test true (fun () -> chain rest) in
            let successor = branch st test false (fields a) in
            merge st test zero successor
      in
      chain arms

let entry_name checked ~entry =
  let full = Check.Hir.global_name checked entry in
  match String.rindex_opt full '.' with
  | Some at when at > 0 && at + 1 < String.length full ->
      ( String.sub full 0 at,
        String.sub full (at + 1) (String.length full - at - 1) )
  | _ -> refuse "expected a top-level entry"

let plan checked ~entry =
  let module_name, root = entry_name checked ~entry in
  let program =
    match Erase.lower ~roots:[ root ] checked ~module_name with
    | Ok program -> Erase.lift program
    | Error message -> refuse ("the eraser refused the entry: " ^ message)
  in
  let definitions = Hashtbl.create 16 in
  List.iter
    (fun (d : Erase.definition) -> Hashtbl.replace definitions d.id d)
    (Erase.definitions program);
  let st =
    {
      definitions;
      remaining = 256;
      count = 0;
      instructions = [];
      path = [];
      pending = None;
      recurrence = None;
      loops = 0;
      divisions = 0;
      heap = false;
      inlining = [];
    }
  in
  let output =
    match call st empty_env entry [ Word Nat_jit.Plan.Input ] with
    | Word output | Any output -> output
    | Tuple _ | Absent -> refuse "expected a natural or Boolean result"
  in
  let code =
    match take_calls st with
    | None -> Nat_jit.Plan.Straight (finish st output)
    | Some (last : call) ->
        let resume =
          if st.instructions = [] && output = Nat_jit.Plan.Register last.slot
          then None
          else Some (last.slot, Nat_jit.Plan.Straight (finish st output))
        in
        assemble resume last
  in
  { Nat_jit.Plan.slots = st.count; code; heap = st.heap }

let lower checked ~entry =
  match Nat_jit.kind checked ~entry with
  | Error error -> Error error
  | Ok _ -> (
      match plan checked ~entry with
      | plan -> Ok plan
      | exception Refuse reason -> Error (Scalar.Unsupported_entry reason)
      | exception Visits -> Error Scalar.visit_limit
      | exception Loops ->
          Error (Scalar.Limit "expected at most 8 recursive helper calls")
      | exception Bound reason -> Error (Scalar.Limit reason)
      | exception Range -> Error Scalar.out_of_range)

let front_end : front_end = lower
