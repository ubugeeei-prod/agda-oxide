(* The erased front end of the unary compiler (decision 1354). It reads the
   lifted erased IR of the JavaScript and Wasm backends and builds the
   native plan. Straight code is inlined, a definition whose
   body contains [Again] becomes a tail loop, and a supported structural
   recursion becomes a fold. *)

module NatJit = Nat_jit
module Plan = NatJit.Plan
module Loop = Nat_erased_loop
module State = Nat_erased_state
module Calls = Nat_erased_calls
module Strides = Nat_erased_strides

type front_end = NatJit.front_end

let refuse, visit, assign, emit, finish, unreachable =
  State.(refuse, visit, assign, emit, finish, unreachable)

let word, flatten, same_shape, branch, split, merge, empty =
  State.(word, flatten, same_shape, branch, split, merge, empty)

let take_calls, assemble = State.(take_calls, assemble)
let calls_itself = Calls.calls_itself

let natural, primitive_name, lookup, bind, divide =
  State.(natural, primitive_name, lookup, bind, divide)

let in_order, empty_env = State.(in_order, empty_env)
let changed, update = Strides.(changed, update)
let find_arm arms tag = List.find_opt (fun (a : Erase.arm) -> a.tag = tag) arms

(* The tag of a constructor is an odd word itself, or the header of a cell
   when some constructor has fields. *)
let constructor_tag (st : State.state) value arms =
  if List.for_all (fun (a : Erase.arm) -> a.binds = []) arms then value
  else (
    st.heap <- true;
    let odd = emit st Bit_and value (Plan.Literal 1) in
    let header =
      branch st odd true (fun () ->
          assign st (fun dst -> Plan.Load { dst; cell = value; index = 0 }))
    in
    let word = branch st odd false (fun () -> value) in
    split st odd header word)

let rec expression (st : State.state) (env : State.env) (e : Erase.expr) :
    State.value =
  visit st;
  match e with
  | Local local -> lookup env local
  | Erased -> State.Absent
  | Literal (Natural digits) -> State.Word (Plan.Literal (natural digits))
  | Literal (Boolean b) -> State.Word (Plan.Literal (if b then 1 else 0))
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
      let values = Array.make 3 State.Absent in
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
      | State.Tuple fields when index >= 0 && index < Array.length fields ->
          fields.(index)
      | _ -> refuse "expected a projection of a record value")
  | Construct (shape, args) -> construct st env shape args
  | Primitive (op, args) -> primitive st env op args

and construct st env (shape : Erase.shape) args =
  match (shape, args) with
  | Natural_zero, [] -> State.Word (Plan.Literal 0)
  | Natural_suc, [ argument ] -> (
      (* The successor of a predecessor bound by a successor arm is the
         scrutinee itself, which needs no range check. *)
      let pred = word (expression st env argument) in
      match List.assoc_opt pred env.successors with
      | Some succ -> State.Word succ
      | None -> State.Word (emit st Plus pred (Plan.Literal 1)))
  | Boolean_constructor b, [] -> State.Word (Plan.Literal (if b then 1 else 0))
  (* A constructor without retained fields is the odd word 2·tag + 1. One
     with fields is the even offset of an arena cell with that header. *)
  | Tagged { tag; fields = 0; _ }, [] ->
      State.Word (Plan.Literal ((2 * tag) + 1))
  | Tagged { tag; fields; _ }, _ when List.length args = fields ->
      let words =
        Array.of_list (in_order (fun a -> word (expression st env a)) args)
      in
      st.heap <- true;
      State.Word
        (assign st (fun dst ->
             Plan.Allocate { dst; tag = (2 * tag) + 1; fields = words }))
  | Record { names; _ }, _ when List.length args = Array.length names ->
      State.Tuple (Array.of_list (in_order (expression st env) args))
  | _ -> refuse "a constructor applied to an unexpected number of fields"

and primitive st env (op : Erase.primitive) args =
  let words () = in_order (fun a -> word (expression st env a)) args in
  let binary operation =
    match words () with
    | [ left; right ] -> State.Word (emit st operation left right)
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
      | [ k; m; n; j ] ->
          State.Word (divide st ~quotient:(op = Nat_div_helper) k m n j)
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
        Loop.tail_loop ~statement st d values)
      else if calls_itself d then Loop.fold ~statement st d values
      else inline st env d values

and inline st env (d : Erase.definition) values =
  let callee : State.env =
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
and recur st env (r : State.recurrence) id args =
  let name =
    match Hashtbl.find_opt st.definitions id with
    | Some (d : Erase.definition) -> d.agda_name
    | None -> string_of_int id
  in
  let mismatch () = refuse (changed name) in
  if List.length args <> Array.length r.expected then mismatch ();
  let holds local value = List.assoc_opt local env.State.locals = Some value in
  let unchanged expected (arg : Erase.expr) =
    match (arg, expected) with
    | ( (Construct (Boolean_constructor b, []) | Literal (Boolean b)),
        State.Word w ) ->
        let bit = Bool.to_int b in
        w = Plan.Literal bit || List.assoc_opt w env.known = Some bit
    | Local local, _ -> holds local expected
    | _ -> false
  in
  let moved wanted step expected arg =
    let fixed local =
      if holds local (State.Word step) then Some step else None
    in
    let local, stride = update ~spend:(fun () -> visit st) name fixed arg in
    stride = wanted && holds local expected
  in
  let answer = ref r.answer in
  List.iteri
    (fun i (arg : Erase.expr) ->
      visit st;
      let expected = r.expected.(i) in
      match (r.strides.(i), arg, r.recent) with
      | State.Unchanged, Local local, Some (position, index, recent)
        when i = position && holds local (State.Word index) ->
          answer := State.Word recent
      | ( State.Unchanged,
          Construct (Natural_suc, [ Local local ]),
          Some (position, _, recent) )
        when i = position && holds local expected ->
          visit st;
          answer := State.Word recent
      | State.Unchanged, _, _ ->
          if not (unchanged expected arg) then mismatch ()
      | ((State.Increase step | State.Decrease step) as wanted), _, _ ->
          if not (moved wanted step expected arg) then mismatch ())
    args;
  !answer

(* A [Return] is charged through its expression, as a HIR body is through
   its term. *)
and statement st loop env (s : Erase.stmt) =
  (match s with Return _ -> () | _ -> visit st);
  match s with
  | Return e -> expression st env e
  | Let (local, e, rest) ->
      let value = expression st env e in
      statement st loop (bind env local value) rest
  | Unreachable -> State.Any (unreachable st)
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
          State.Any (assign st (fun dst -> Plan.Repeat { dst; base; args })))
  | Switch { scrutinee; kind; arms; default; _ } ->
      switch st loop env (lookup env scrutinee) kind arms default
  | Literal_switch { scrutinee; arms; default } ->
      literal_switch st loop env (word (lookup env scrutinee)) arms default

and literal_switch st loop env value arms default =
  match arms with
  | [] -> statement st loop env default
  | (Erase.Natural digits, body) :: rest ->
      let test = emit st Equal value (Plan.Literal (natural digits)) in
      let zero =
        branch st test true (fun () ->
            literal_switch st loop env value rest default)
      in
      let successor =
        branch st test false (fun () -> statement st loop env body)
      in
      merge st test zero successor
  | _ -> refuse "a literal split on a value other than a natural"

and switch st loop env scrutinee (kind : Erase.switch_kind) arms default =
  let fallback () =
    match default with
    | Some s -> statement st loop env s
    | None -> State.Any (unreachable st)
  in
  match kind with
  | Natural_switch -> natural_switch st loop env (word scrutinee) arms ~fallback
  | Boolean_switch -> boolean_switch st loop env (word scrutinee) arms ~fallback
  | Record_split -> record_split st loop env scrutinee arms
  | Tagged_switch ->
      tagged_switch st loop env (word scrutinee) arms ~fallback
        ~exhaustive:
          (match default with
          | None | Some Unreachable -> true
          | Some _ -> false)

and natural_switch st loop env test arms ~fallback =
  let zero =
    branch st test true (fun () ->
        match find_arm arms 0 with
        | Some arm -> statement st loop env arm.body
        | None -> fallback ())
  in
  let successor =
    branch st test false (fun () ->
        match find_arm arms 1 with
        | Some arm -> successor_arm st loop env test arm
        | None -> fallback ())
  in
  merge st test zero successor

(* The arm for the successor [test] of the predecessor it may bind. *)
and successor_arm st loop env test (arm : Erase.arm) =
  let pred = emit st Difference test (Plan.Literal 1) in
  let env : State.env =
    match arm.binds with
    | [ (local, _) ] ->
        let env = bind env local (State.Word pred) in
        { env with successors = (pred, test) :: env.successors }
    | [] -> env
    | _ -> refuse "a successor arm with several fields"
  in
  statement st loop env arm.body

and boolean_switch st loop env test arms ~fallback =
  let enter tag () =
    match find_arm arms tag with
    | Some arm ->
        let known = (test, tag) :: env.State.known in
        statement st loop { env with known } arm.body
    | None -> fallback ()
  in
  let zero = branch st test true (enter 0) in
  let successor = branch st test false (enter 1) in
  merge st test zero successor

and record_split st loop env record arms =
  match (record, arms) with
  | State.Tuple fields, [ (arm : Erase.arm) ]
    when List.length arm.binds = Array.length fields ->
      let env =
        List.fold_left2
          (fun env (local, _) value -> bind env local value)
          env arm.binds (Array.to_list fields)
      in
      statement st loop env arm.body
  | _ -> refuse "expected a split of a record value"

(* Test each present arm's tag in turn. When the arms are exhaustive, the
   last takes every remaining tag, since absurd arms never occur. An arm with
   fields loads them from the cell, in order. *)
and tagged_switch st loop env value arms ~fallback ~exhaustive =
  let tag = constructor_tag st value arms in
  let enter (a : Erase.arm) () =
    let env, _ =
      List.fold_left
        (fun (env, index) (local, _) ->
          let field =
            assign st (fun dst -> Plan.Load { dst; cell = value; index })
          in
          (bind env local (State.Word field), index + 1))
        (env, 1) a.binds
    in
    statement st loop env a.body
  in
  let rec chain = function
    | [] -> fallback ()
    | [ arm ] when exhaustive -> enter arm ()
    | (arm : Erase.arm) :: rest ->
        let test = emit st Equal tag (Plan.Literal ((2 * arm.tag) + 1)) in
        let zero = branch st test true (fun () -> chain rest) in
        let successor = branch st test false (enter arm) in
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
  let st : State.state =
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
    match call st empty_env entry [ State.Word Plan.Input ] with
    | State.Word output | State.Any output -> output
    | State.Tuple _ | State.Absent ->
        refuse "expected a natural or Boolean result"
  in
  let code =
    match take_calls st with
    | None -> Plan.Straight (finish st output)
    | Some (last : State.call) ->
        let resume =
          if st.instructions = [] && output = Plan.Register last.slot then None
          else Some (last.slot, Plan.Straight (finish st output))
        in
        assemble resume last
  in
  { Plan.slots = st.count; code; heap = st.heap }

let lower checked ~entry =
  match NatJit.kind checked ~entry with
  | Error error -> Error error
  | Ok _ -> (
      match plan checked ~entry with
      | plan -> Ok plan
      | exception State.Refuse reason -> Error (Scalar.Unsupported_entry reason)
      | exception State.Visits -> Error Scalar.visit_limit
      | exception State.Loops ->
          Error (Scalar.Limit "expected at most 8 recursive helper calls")
      | exception State.Bound reason -> Error (Scalar.Limit reason)
      | exception State.Range -> Error Scalar.out_of_range)

let front_end : front_end = lower
