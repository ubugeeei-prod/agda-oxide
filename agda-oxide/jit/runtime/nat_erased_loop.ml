module Plan = Nat_jit.Plan
module State = Nat_erased_state

type lower_statement =
  State.state -> State.loop option -> State.env -> Erase.stmt -> State.value

let refuse, visit, fresh, assign, emit, finish =
  State.(refuse, visit, fresh, assign, emit, finish)

let word, flatten, same_shape, rebuild, loop_result, shaped =
  State.(word, flatten, same_shape, rebuild, loop_result, shaped)

let branch, split, merge, under, suspend, guarded, empty =
  State.(branch, split, merge, under, suspend, guarded, empty)

let take_calls, prepend = State.(take_calls, prepend)

let ( changed,
      update,
      single,
      statement_calls,
      statement_calls_of,
      first_step_call,
      in_order ) =
  State.
    ( changed,
      update,
      single,
      statement_calls,
      statement_calls_of,
      first_step_call,
      in_order )

let empty_env, max_loops, max_state = State.(empty_env, max_loops, max_state)

(* {1 Loop bodies}

   A loop is compiled at its call, so its result shape is known to the code
   after the call. Its setup is everything before the call, with the
   enclosing arms lifted out by [suspend]. The code after the call becomes
   its continuation in [State.assemble]. *)

let reserve_loop (st : State.state) =
  if st.loops = max_loops then raise_notrace State.Loops;
  st.loops <- st.loops + 1

type caller = {
  active : Plan.operand;  (** One on the selected path to the call. *)
  path : State.arm list;
  inlining : int list;
}

(* The enclosing arms are lifted into [active]. As in the HIR front end,
   which compiles a fold after reading its caller, everything up to the loop
   body is guarded by [active] alone. *)
let enter (st : State.state) (d : Erase.definition) =
  let active = suspend st in
  let caller = { active; path = st.path; inlining = st.inlining } in
  st.path <- [];
  st.inlining <- d.id :: caller.inlining;
  caller

type body = {
  caller : caller;
  setup : Plan.instruction list;
  initial : Plan.operand array;
  slot : int;
  base : int;
  prior : State.call option;
}

(* Reserve registers for the loop's state and for the next one. *)
let open_body (st : State.state) caller initial =
  let setup = st.instructions in
  let slot = fresh st in
  let base = st.count in
  st.count <- base + (2 * Array.length initial);
  let prior = st.pending in
  st.instructions <- [];
  (* A suspended iteration keeps the outer registers live. Guard every
     prefix lifted from the body, even inside a skipped outer call. *)
  st.path <-
    (match caller.active with
    | Plan.Literal 1 -> []
    | active -> [ { test = active; on_zero = false; prefix = [] } ]);
  st.pending <- None;
  { caller; setup; initial; slot; base; prior }

(* The body ends in the word [first]. [answer] is the shape of the result
   and the registers that hold it when the loop is done. *)
let close_body (st : State.state) { caller; setup; initial; slot; base; prior }
    ~first ~answer =
  let suffix = Plan.Straight (finish st first) in
  let body = prepend (take_calls st) suffix in
  st.instructions <- [];
  st.path <- caller.path;
  st.inlining <- caller.inlining;
  let result, copies = loop_result st slot answer (flatten answer) in
  st.pending <-
    Some
      {
        setup;
        active = caller.active;
        slot;
        base;
        initial;
        body;
        copies;
        prior;
      };
  result

let tail_loop ~(statement : lower_statement) (st : State.state)
    (d : Erase.definition) (values : State.value list) =
  reserve_loop st;
  let initial = Array.of_list (List.concat_map flatten values) in
  let width = Array.length initial in
  if width > max_state then refuse "expected at most 63 loop words";
  if width = 0 then refuse "expected a tail loop with state";
  let caller = enter st d in
  let body = open_body st caller initial in
  let formals =
    let next = ref body.base in
    in_order
      (fun value ->
        let formal, after = rebuild value !next in
        next := after;
        formal)
      values
  in
  let answer =
    statement st
      (Some { base = body.base; template = values })
      { empty_env with locals = List.combine d.parameters formals }
      d.body
  in
  match flatten answer with
  | first :: _ -> close_body st body ~first ~answer
  | [] -> refuse "expected a loop result with a word"

(* {1 Folds} *)

(* A primitive recursion on the natural parameter at [position]. *)
type fold = {
  statement : lower_statement;
  definition : Erase.definition;
  position : int;
  arguments : State.value array;  (** Of the call being compiled. *)
}

let refuse_fold fold reason = refuse (fold.definition.agda_name ^ reason)

let needs_schedule fold =
  refuse_fold fold
    " splits again in its successor clause, which needs another fold schedule"

let depth fold = word fold.arguments.(fold.position)

(* [values] with the descending parameter at [current]. *)
let at fold current values =
  Array.mapi
    (fun i value -> if i = fold.position then State.Word current else value)
    values

let locals fold current values =
  List.combine fold.definition.parameters
    (Array.to_list (at fold current values))

let with_recurrence (st : State.state) recurrence compute =
  let outer = st.recurrence in
  st.recurrence <- Some recurrence;
  let value = compute () in
  st.recurrence <- outer;
  value

(* The clauses for zero and for the successor of a bound predecessor. *)
let natural_arms arms =
  match
    ( List.find_opt (fun (a : Erase.arm) -> a.tag = 0) arms,
      List.find_opt (fun (a : Erase.arm) -> a.tag = 1) arms )
  with
  | Some zero, Some ({ binds = [ (pred, _) ]; _ } as successor) ->
      Some (zero.body, pred, successor.body)
  | _ -> None

(* {2 One seed}

   Every parameter but the descending one is fixed or changed by a stride.
   The seed runs once before the loop, under the call's guard. The loop
   carries the remaining depth, the index and the answer f(index), and its
   step reads f(index) wherever the definition calls itself. *)

(* How the step changes each parameter, read off its first call. *)
let strides fold successor =
  let name = fold.definition.agda_name and arguments = fold.arguments in
  let arity = Array.length arguments in
  let strides = Array.make arity State.Unchanged in
  (match
     if arity = 1 then None else first_step_call fold.definition.id successor
   with
  | None -> ()
  | Some args ->
      (* A stride given by a local is fixed when the call passes that
         local unchanged at another position. *)
      let fixed local =
        let rec from i = function
          | [] -> None
          | (Erase.Local l : Erase.expr) :: _
            when l = local && i <> fold.position ->
              Some (word arguments.(i))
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
          | _ when i = fold.position -> refuse (changed name)
          | _ -> strides.(i) <- snd (update ~spend:ignore name fixed arg))
        args);
  strides

let distance st product step depth =
  match step with Plan.Literal 1 -> depth | _ -> emit st product step depth

(* Recover a decreasing parameter from its original value. Once
   subtraction reaches zero the terminal value alone loses the distance. *)
let decrease st start step depth =
  emit st Minus start (distance st Capped_product step depth)

(* The parameters in the zero clause. Check the total distance before adding
   it to the parameter. Even a discarded seed checks both operations on the
   active path. *)
let terminal_values st caller fold strides =
  let n = depth fold in
  Array.mapi
    (fun i value ->
      match strides.(i) with
      | State.Increase step ->
          State.Word
            (guarded st caller.active (fun () ->
                 emit st Plus (word value) (distance st Times step n)))
      | State.Decrease step -> State.Word (decrease st (word value) step n)
      | State.Unchanged -> value)
    fold.arguments

(* The parameters in the step with [rest] iterations to go. For an increase,
   [next] <= n bounds the product by the checked distance. For a decrease,
   [rest] is the depth of the original recursive call. *)
let step_values st fold strides terminal ~rest ~next =
  Array.mapi
    (fun i value ->
      match strides.(i) with
      | State.Unchanged -> value
      | State.Decrease step ->
          State.Word (decrease st (word fold.arguments.(i)) step rest)
      | State.Increase step ->
          State.Word
            (emit st Difference (word value)
               (distance st Bounded_product step next)))
    terminal

(* Bound the shape of an answer before duplicating or flattening shared
   fields. *)
let check_answer answer =
  let rec check depth words = function
    | State.Word _ | State.Any _ ->
        if words = 8 then refuse "expected at most eight fold result words";
        words + 1
    | State.Tuple fields ->
        if depth = 0 then
          refuse "expected at most eight nested records in a fold result";
        if Array.length fields = 0 then
          refuse "expected a nonempty record in a fold result";
        Array.fold_left (check (depth - 1)) words fields
    | State.Absent -> refuse "an erased value in a fold result"
  in
  ignore (check 8 0 answer)

(* The seed's own loops become calls before this one. Its retained fields
   determine the shape of the answer carried by the loop. *)
let one_seed_answer st caller fold zero terminal =
  let compute () =
    let seed =
      fold.statement st None
        { empty_env with locals = locals fold (Plan.Literal 0) terminal }
        zero
    in
    check_answer seed;
    seed
  in
  match caller.active with
  | Plan.Literal 1 -> compute ()
  | active -> (
      let ((steps, seed) as selected) = branch st active false compute in
      match seed with
      | State.Tuple _ ->
          merge st active (empty, shaped seed (Plan.Literal 0)) selected
      | _ -> State.Word (under st active false { steps; output = word seed }))

let one_seed st fold ~zero ~pred ~successor =
  (* As in the HIR front end, a successor clause that splits again, other
     than on a Boolean, needs another schedule: a second split on the
     predecessor is the two-seed schedule. *)
  if not (single successor) then needs_schedule fold;
  let strides = strides fold successor in
  reserve_loop st;
  let caller = enter st fold.definition in
  let terminal = terminal_values st caller fold strides in
  let seed = one_seed_answer st caller fold zero terminal in
  let carry rest index = function
    | State.Tuple _ as value -> Array.of_list (rest :: index :: flatten value)
    | value -> [| rest; index; word value |]
  in
  let body = open_body st caller (carry (depth fold) (Plan.Literal 0) seed) in
  let base = body.base in
  let test = Plan.Register base and index = Plan.Register (base + 1) in
  let answer = fst (rebuild seed (base + 2)) in
  let step () =
    let rest = emit st Difference test (Plan.Literal 1) in
    let next = emit st Index_sum index (Plan.Literal 1) in
    let values = step_values st fold strides terminal ~rest ~next in
    let value =
      with_recurrence st
        {
          fold = fold.definition.id;
          expected = at fold index values;
          strides;
          answer;
          recent = None;
        }
        (fun () ->
          fold.statement st None
            {
              locals = (pred, State.Word index) :: locals fold next values;
              successors = [ (index, next) ];
              known = [];
            }
            successor)
    in
    if not (same_shape seed value) then
      refuse "a recursive call changed the shape of its fold result";
    let args = carry rest next value in
    assign st (fun dst -> Plan.Repeat { dst; base; args })
  in
  let repeat = branch st test false step in
  let first = split st test (empty, Plan.Register (base + 2)) repeat in
  close_body st body ~first ~answer

(* {2 Two seeds}

   A successor clause that splits its predecessor again, with seeds for zero
   and one and every other parameter unchanged: the HIR front end's two-seed
   schedule. *)

(* The answers the step reads. *)
type history =
  | Older
      (** Only f(k), in floor(n / 2) steps from the seed its parity selects. *)
  | Recent  (** Only f(k + 1), starting from f(1). *)
  | Both  (** The loop carries both and needs both seeds for n >= 2. *)

let history fold ~pred ~second step =
  let mismatch () = refuse (changed fold.definition.agda_name) in
  let older, recent =
    List.fold_left
      (fun (older, recent) (args : Erase.expr list) ->
        match List.nth_opt args fold.position with
        | Some (Local local) when local = second -> (true, recent)
        | Some (Local local) when local = pred -> (older, true)
        | Some (Construct (Natural_suc, [ Local local ])) when local = second ->
            (older, true)
        | _ -> mismatch ())
      (false, false)
      (statement_calls_of fold.definition.id step)
  in
  match (older, recent) with
  | true, true -> Both
  | true, false -> Older
  | false, true -> Recent
  | false, false -> mismatch ()

(* The initial state: the remaining depth, the index, the newest answer and,
   when the step reads both, the older one. *)
let two_seed_state st caller fold history ~at_zero ~at_one =
  let n = depth fold and guarded = guarded st caller.active in
  match history with
  | Both ->
      (* Inputs zero and one evaluate only their own seed. For larger
         inputs compute both seeds in ascending order. *)
      let rest = emit st Minus n (Plan.Literal 1) in
      let need_zero = split st n (empty, Plan.Literal 1) (empty, rest) in
      let older = guarded (fun () -> State.guarded st need_zero at_zero) in
      let recent =
        guarded (fun () ->
            let successor = branch st n false at_one in
            split st n (empty, older) successor)
      in
      [| rest; Plan.Literal 0; recent; older |]
  | Recent | Older ->
      (* A single predecessor reaches only one seed. With stride two,
         start at the low bit and leave an even distance. *)
      let start =
        if history = Older then emit st Bit_and n (Plan.Literal 1) else n
      in
      let seed =
        guarded (fun () ->
            let zero = branch st start true at_zero in
            let successor = branch st start false at_one in
            split st start zero successor)
      in
      if history = Older then [| emit st Difference n start; start; seed |]
      else [| emit st Minus n (Plan.Literal 1); Plan.Literal 0; seed |]

let two_seeds st fold ~zero ~pred ~one ~second ~step =
  let d = fold.definition in
  if statement_calls d.id one then
    refuse_fold fold " calls itself in its clause for one";
  if not (single one && single step) then needs_schedule fold;
  let history = history fold ~pred ~second step in
  reserve_loop st;
  let caller = enter st d in
  let locals current = locals fold current fold.arguments in
  let at_zero () =
    word
      (fold.statement st None
         { empty_env with locals = locals (Plan.Literal 0) }
         zero)
  in
  let at_one () =
    word
      (fold.statement st None
         {
           empty_env with
           locals =
             (pred, State.Word (Plan.Literal 0)) :: locals (Plan.Literal 1);
           successors = [ (Plan.Literal 0, Plan.Literal 1) ];
         }
         one)
  in
  let state = two_seed_state st caller fold history ~at_zero ~at_one in
  let body = open_body st caller state in
  let base = body.base in
  (* The answer holds f(index) for an older-only step and f(index + 1)
     otherwise. Only a step that reads both also carries f(index). *)
  let test = Plan.Register base
  and index = Plan.Register (base + 1)
  and answer = Plan.Register (base + 2) in
  let older = if history = Both then Plan.Register (base + 3) else answer in
  let step () =
    let rest =
      emit st Difference test (Plan.Literal (if history = Older then 2 else 1))
    in
    let next = emit st Index_sum index (Plan.Literal 1) in
    let current = emit st Index_sum next (Plan.Literal 1) in
    let value =
      with_recurrence st
        {
          fold = d.id;
          expected = at fold index fold.arguments;
          strides = Array.map (fun _ -> State.Unchanged) fold.arguments;
          answer = State.Word older;
          recent = Some (fold.position, next, answer);
        }
        (fun () ->
          word
            (fold.statement st None
               {
                 locals =
                   (second, State.Word index) :: (pred, State.Word next)
                   :: locals current;
                 successors = [ (index, next); (next, current) ];
                 known = [];
               }
               step))
    in
    let args =
      match history with
      | Both -> [| rest; next; value; answer |]
      | Recent -> [| rest; next; value |]
      | Older -> [| rest; current; value |]
    in
    assign st (fun dst -> Plan.Repeat { dst; base; args })
  in
  let repeat = branch st test false step in
  let first = split st test (empty, answer) repeat in
  close_body st body ~first ~answer:(State.Word answer)

(* {2 Choosing the schedule} *)

(* A Boolean split on a parameter the call fixes to a literal selects its
   arm once, so the recursion that passes the same literal sees one clause
   per arm (the HIR front end's settling). *)
let rec settle st parameters (s : Erase.stmt) =
  match s with
  | Switch { scrutinee; kind = Boolean_switch; arms; _ } -> (
      match List.assoc_opt scrutinee parameters with
      | Some (State.Word (Plan.Literal word)) when word = 0 || word = 1 -> (
          visit st;
          match List.find_opt (fun (a : Erase.arm) -> a.tag = word) arms with
          | Some arm -> settle st parameters arm.body
          | None -> s)
      | _ -> s)
  | _ -> s

let fold ~statement st (d : Erase.definition) (values : State.value list) =
  let refuse reason = refuse (d.agda_name ^ reason) in
  match settle st (List.combine d.parameters values) d.body with
  | Switch { scrutinee; kind = Natural_switch; arms; default = None; _ } -> (
      let position =
        match List.find_index (Int.equal scrutinee) d.parameters with
        | Some position -> position
        | None -> refuse " splits on a value other than a parameter"
      in
      let fold =
        {
          statement;
          definition = d;
          position;
          arguments = Array.of_list values;
        }
      in
      let zero, pred, successor =
        match natural_arms arms with
        | Some clauses -> clauses
        | None -> refuse " lacks a zero or successor clause"
      in
      if statement_calls d.id zero then
        refuse " calls itself in its zero clause";
      match successor with
      | Switch { scrutinee; kind = Natural_switch; arms; default = None; _ }
        when scrutinee = pred -> (
          match natural_arms arms with
          | Some (one, second, step) ->
              two_seeds st fold ~zero ~pred ~one ~second ~step
          | None -> refuse " lacks a one or successor clause")
      | _ -> one_seed st fold ~zero ~pred ~successor)
  | _ ->
      refuse
        " recurses without a split on a natural parameter, which needs another \
         fold schedule"
