(* The erased front end of the unary compiler (decision 1354). It reads the
   lifted erased IR of the JavaScript and Wasm backends and builds the
   native plan. Straight code is inlined, a definition whose
   body contains [Again] becomes a tail loop, and a supported structural
   recursion becomes a fold. *)

type front_end = Nat_jit.front_end

module State = Nat_erased_state

let refuse, visit, assign, emit, finish, unreachable =
  State.(refuse, visit, assign, emit, finish, unreachable)

let word, flatten, same_shape, branch, merge, empty =
  State.(word, flatten, same_shape, branch, merge, empty)

let take_calls, assemble, calls_itself =
  State.(take_calls, assemble, calls_itself)

let natural, primitive_name, lookup, bind, divide =
  State.(natural, primitive_name, lookup, bind, divide)

let changed, update, in_order, empty_env =
  State.(changed, update, in_order, empty_env)

let rec expression (st : State.state) (env : State.env) (e : Erase.expr) :
    State.value =
  visit st;
  match e with
  | Local local -> lookup env local
  | Erased -> State.Absent
  | Literal (Natural digits) ->
      State.Word (Nat_jit.Plan.Literal (natural digits))
  | Literal (Boolean b) ->
      State.Word (Nat_jit.Plan.Literal (if b then 1 else 0))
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
  | Natural_zero, [] -> State.Word (Nat_jit.Plan.Literal 0)
  | Natural_suc, [ argument ] -> (
      (* The successor of a predecessor bound by a successor arm is the
         scrutinee itself, which needs no range check. *)
      let pred = word (expression st env argument) in
      match List.assoc_opt pred env.successors with
      | Some succ -> State.Word succ
      | None -> State.Word (emit st Plus pred (Nat_jit.Plan.Literal 1)))
  | Boolean_constructor b, [] ->
      State.Word (Nat_jit.Plan.Literal (if b then 1 else 0))
  (* A constructor without retained fields is the odd word 2·tag + 1. One
     with fields is the even offset of an arena cell with that header. *)
  | Tagged { tag; fields = 0; _ }, [] ->
      State.Word (Nat_jit.Plan.Literal ((2 * tag) + 1))
  | Tagged { tag; fields; _ }, _ when List.length args = fields ->
      let words =
        Array.of_list (in_order (fun a -> word (expression st env a)) args)
      in
      st.heap <- true;
      State.Word
        (assign st (fun dst ->
             Nat_jit.Plan.Allocate { dst; tag = (2 * tag) + 1; fields = words }))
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
      | [ k; m; n; j ] -> State.Word (divide st (op = Nat_div_helper) k m n j)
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
        Nat_erased_loop.tail_loop ~statement st d values)
      else if calls_itself d then Nat_erased_loop.fold ~statement st d values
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
  let answer = ref r.answer in
  List.iteri
    (fun i (arg : Erase.expr) ->
      visit st;
      let expected = r.expected.(i) in
      match (r.strides.(i), arg, r.recent) with
      | State.Unchanged, Local local, Some (position, index, recent)
        when i = position
             && List.assoc_opt local env.locals = Some (State.Word index) ->
          answer := State.Word recent
      | ( State.Unchanged,
          Construct (Natural_suc, [ Local local ]),
          Some (position, _, recent) )
        when i = position && List.assoc_opt local env.locals = Some expected ->
          visit st;
          answer := State.Word recent
      | _ -> (
          match (r.strides.(i), arg) with
          | ((State.Increase step | State.Decrease step) as wanted), _ ->
              let fixed local =
                match List.assoc_opt local env.locals with
                | Some (State.Word operand) when operand = step -> Some step
                | _ -> None
              in
              let local, stride =
                update ~spend:(fun () -> visit st) name fixed arg
              in
              if
                stride <> wanted
                || List.assoc_opt local env.locals <> Some expected
              then mismatch ()
          | ( State.Unchanged,
              (Construct (Boolean_constructor b, []) | Literal (Boolean b)) )
            -> (
              let word = if b then 1 else 0 in
              match expected with
              | State.Word (Nat_jit.Plan.Literal w) when w = word -> ()
              | State.Word operand
                when List.assoc_opt operand env.known = Some word ->
                  ()
              | _ -> mismatch ())
          | State.Unchanged, Local local ->
              if List.assoc_opt local env.locals <> Some expected then
                mismatch ()
          | State.Unchanged, _ -> mismatch ()))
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
          State.Any
            (assign st (fun dst -> Nat_jit.Plan.Repeat { dst; base; args })))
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
    | None -> State.Any (unreachable st)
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
                        locals = (local, State.Word pred) :: env.locals;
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
      | State.Tuple fields, [ (a : Erase.arm) ]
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
              (bind env local (State.Word field), index + 1))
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
    match call st empty_env entry [ State.Word Nat_jit.Plan.Input ] with
    | State.Word output | State.Any output -> output
    | State.Tuple _ | State.Absent ->
        refuse "expected a natural or Boolean result"
  in
  let code =
    match take_calls st with
    | None -> Nat_jit.Plan.Straight (finish st output)
    | Some (last : State.call) ->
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
      | exception State.Refuse reason -> Error (Scalar.Unsupported_entry reason)
      | exception State.Visits -> Error Scalar.visit_limit
      | exception State.Loops ->
          Error (Scalar.Limit "expected at most 8 recursive helper calls")
      | exception State.Bound reason -> Error (Scalar.Limit reason)
      | exception State.Range -> Error Scalar.out_of_range)

let front_end : front_end = lower
