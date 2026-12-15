module State = Nat_erased_state

type lower_statement =
  State.state -> State.loop option -> State.env -> Erase.stmt -> State.value

let refuse, visit, fresh, assign, emit, finish =
  State.(refuse, visit, fresh, assign, emit, finish)

let word, flatten, same_shape, rebuild, loop_result, shaped =
  State.(word, flatten, same_shape, rebuild, loop_result, shaped)

let branch, merge, under, suspend, guarded, empty =
  State.(branch, merge, under, suspend, guarded, empty)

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

(* A primitive recursion on one natural parameter with every other
   parameter fixed or changed by a stride. The seed
   runs once before the loop, under the call's guard. The loop carries the
   remaining depth, the index and the answer f(index), and its step reads
   f(index) wherever the definition calls itself. *)
let rec fold ~(statement : lower_statement) (st : State.state)
    (d : Erase.definition) (values : State.value list) =
  (* A Boolean split on a parameter the call fixes to a literal selects its
     arm once, so the recursion that passes the same literal sees one
     clause per arm (the HIR front end's settling). *)
  let rec settle (s : Erase.stmt) =
    match s with
    | Switch { scrutinee; kind = Boolean_switch; arms; _ } -> (
        match List.assoc_opt scrutinee (List.combine d.parameters values) with
        | Some (State.Word (Nat_jit.Plan.Literal word))
          when word = 0 || word = 1 -> (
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
      two_seeds ~statement st d values position zero pred arms
  | _ -> one_seed ~statement st d values position zero successor pred

and one_seed ~statement st (d : Erase.definition) values position zero successor
    pred =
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
    let strides = Array.make arity State.Unchanged in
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
  if st.loops = max_loops then raise_notrace State.Loops;
  st.loops <- st.loops + 1;
  let n = word initial.(position) in
  let formals current values =
    List.mapi
      (fun i parameter ->
        (parameter, if i = position then State.Word current else values.(i)))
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
        | State.Increase step ->
            State.Word
              (guarded st active (fun () ->
                   emit st Plus (word value) (distance Times step n)))
        | State.Decrease step -> State.Word (decrease (word value) step n)
        | State.Unchanged -> value)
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
    (* State.Bound the shape before duplicating or flattening
       shared fields. *)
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
    ignore (check 8 0 seed);
    seed
  in
  let seed =
    match active with
    | Nat_jit.Plan.Literal 1 -> initialize ()
    | _ -> (
        let ((steps, output) as selected) = branch st active false initialize in
        match output with
        | State.Tuple _ ->
            merge st active
              (empty, shaped output (Nat_jit.Plan.Literal 0))
              selected
        | _ ->
            State.Word (under st active false { steps; output = word output }))
  in
  let carry rest index = function
    | State.Tuple _ as value -> Array.of_list (rest :: index :: flatten value)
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
              | State.Unchanged -> value
              | State.Decrease step ->
                  State.Word (decrease (word initial.(i)) step rest)
              | State.Increase step ->
                  State.Word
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
                  (fun i value ->
                    if i = position then State.Word index else value)
                  expected;
              strides;
              answer;
              recent = None;
            };
        let value =
          statement st None
            {
              locals = (pred, State.Word index) :: formals next expected;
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

and two_seeds ~statement st (d : Erase.definition) values position zero pred
    arms =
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
  if st.loops = max_loops then raise_notrace State.Loops;
  st.loops <- st.loops + 1;
  let initial = Array.of_list values in
  let n = word initial.(position) in
  let formals current =
    List.mapi
      (fun i parameter ->
        (parameter, if i = position then State.Word current else initial.(i)))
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
             (pred, State.Word (Nat_jit.Plan.Literal 0))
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
                  (fun i value ->
                    if i = position then State.Word index else value)
                  initial;
              strides = Array.make (Array.length initial) State.Unchanged;
              answer = State.Word older;
              recent = Some (position, next, answer);
            };
        let value =
          word
            (statement st None
               {
                 locals =
                   (second, State.Word index) :: (pred, State.Word next)
                   :: formals current;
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
  State.Word (Nat_jit.Plan.Register slot)

(* Compile the loop now, so its result shape is known to the code after
   the call. Its setup is everything before the call, with the enclosing
   arms lifted out by [suspend]; the code after the call becomes its
   continuation in [assemble]. *)
let tail_loop ~(statement : lower_statement) (st : State.state)
    (d : Erase.definition) (values : State.value list) =
  if st.loops = max_loops then raise_notrace State.Loops;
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
