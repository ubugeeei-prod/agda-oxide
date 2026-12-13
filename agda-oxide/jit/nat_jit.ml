(* A straight-line assignment is emitted exactly once per arithmetic node.
   Helpers refer to their argument registers, so neither duplication nor
   discarding an argument changes its admission or overflow checks. *)
type operand = Input | Literal of int | Register of int
type instruction = { op : Scalar.arithmetic; left : operand; right : operand }
type plan = { steps : instruction array; output : operand }
type t = Native of Cranelift.unary | Portable of plan

let lower checked entry =
  let layout =
    match Scalar.definition checked entry with
    | Core.Pi (binder, Core.Def domain, Core.Def result), _
      when domain = result && Scalar.explicit binder ->
        Scalar.natural_layout checked domain
    | _ -> Scalar.unsupported "expected an explicit Nat → Nat entry"
  in
  let datatype = layout.datatype in
  let remaining = ref 256 and instructions = ref [] and count = ref 0 in
  let visit () =
    if !remaining = 0 then raise_notrace (Scalar.Refused Scalar.Resource_limit);
    decr remaining
  in
  let emit op left right =
    let result = Register !count in
    incr count;
    instructions := { op; left; right } :: !instructions;
    result
  in
  let rec invoke id arguments =
    let arity = List.length arguments in
    let rec bind n tree =
      visit ();
      match tree with
      | Core.Bind body when n > 0 -> bind (n - 1) body
      | Core.Body body when n = 0 -> read id arguments body
      | _ -> Scalar.unsupported "expected a straight-line natural function"
    in
    bind arity (Scalar.natural_function checked ~datatype ~arity id)
  and read owner env term =
    visit ();
    match term with
    | Core.Var i when i >= 0 && i < List.length env -> List.nth env i
    | Core.Lit (Core.Nat n) when n >= 0 -> Literal n
    | Core.Lit (Core.Wide_nat _) -> raise (Core.Resource_exhausted Core.Literal)
    | Core.Con id when id = layout.zero -> Literal 0
    | Core.App (Core.Con id, arg) when id = layout.suc ->
        emit Scalar.Plus (read owner env arg) (Literal 1)
    | Core.Def id ->
        Scalar.earlier ~owner id;
        let d, body = Scalar.natural_body checked id in
        if d <> datatype then
          Scalar.unsupported "expected a closed natural definition";
        read id [] body
    | Core.App (Core.Def id, argument) ->
        Scalar.earlier ~owner id;
        let arg = read owner env argument in
        invoke id [ arg ]
    | Core.App (Core.App (Core.Def id, x), y) -> (
        Scalar.earlier ~owner id;
        visit ();
        let left = read owner env x in
        let right = read owner env y in
        match Scalar.definition checked id with
        | _, Core.Function { builtin = Some _; _ } ->
            emit (Scalar.arithmetic checked datatype id) left right
        | _ -> invoke id [ right; left ])
    | Core.App (head, last) ->
        (* The unary and binary cases avoid building an argument spine.
           For longer calls, evaluate from the first argument to the last
           and bind the last parameter at de Bruijn index zero. *)
        let rec collect head args arity =
          match head with
          | Core.App (fn, arg) when arity < 64 ->
              visit ();
              collect fn (arg :: args) (arity + 1)
          | Core.Def id ->
              Scalar.earlier ~owner id;
              invoke id (List.rev_map (read owner env) args)
          | _ ->
              Scalar.unsupported
                "expected a first-order natural call with at most 64 arguments"
        in
        collect head [ last ] 1
    | _ -> Scalar.unsupported "unsupported runtime natural expression"
  in
  let output = invoke entry [ Input ] in
  { steps = Array.of_list (List.rev !instructions); output }

let interpret plan input =
  let registers = Array.make (Array.length plan.steps) 0 in
  let get = function
    | Input -> input
    | Literal n -> n
    | Register i -> registers.(i)
  in
  Array.iteri
    (fun i { op; left; right } ->
      let x = get left and y = get right in
      registers.(i) <-
        (match op with
        | Scalar.Plus -> Core.checked_add x y
        | Scalar.Minus -> max 0 (x - y)
        | Scalar.Times -> Core.checked_mul x y))
    plan.steps;
  get plan.output

let compile plan =
  let builder = Cranelift.create ~max_words:16_384 () in
  let entry = Cranelift.declare builder ~parameters:1 in
  let block, args = Cranelift.block entry ~parameters:1 in
  let literal = Cranelift.iconst block in
  let binary = Cranelift.binary block in
  let compare = Cranelift.compare block in
  let zero = literal 0 and one = literal 1 and limit = literal max_int in
  let registers = Array.make (Array.length plan.steps) zero in
  let get = function
    | Input -> args.(0)
    | Literal n -> literal n
    | Register i -> registers.(i)
  in
  (* Until the first failure both operands are in [0,max_int]. A sum fits
     in I64. For products the high half must also be zero. Every failure
     sticks to the result, including after multiplication by zero. *)
  let failed = ref zero in
  let guard flag = failed := binary Cranelift.Or !failed flag in
  let bounded n =
    guard (compare Cranelift.Unsigned_less limit n);
    n
  in
  Array.iteri
    (fun i { op; left; right } ->
      let x = get left and y = get right in
      registers.(i) <-
        (match op with
        | Scalar.Plus -> bounded (binary Cranelift.Add x y)
        | Scalar.Times ->
            let high = binary Cranelift.Unsigned_mul_high x y in
            guard (compare Cranelift.Not_equal high zero);
            bounded (binary Cranelift.Mul x y)
        | Scalar.Minus ->
            let borrow = compare Cranelift.Unsigned_less x y in
            binary Cranelift.And (binary Cranelift.Sub x y)
              (binary Cranelift.Sub borrow one)))
    plan.steps;
  Cranelift.return block
    (binary Cranelift.Or (get plan.output) (binary Cranelift.Sub zero !failed));
  Cranelift.unary builder ~entry

let prepare ?(native = true) checked ~entry =
  try
    let plan = lower checked entry in
    match if native then compile plan else None with
    | None -> Ok (Portable plan)
    | Some code -> Ok (Native code)
  with
  | Scalar.Refused (Scalar.Unsupported reason) ->
      Error (Scalar.Unsupported_entry reason)
  | Scalar.Refused Scalar.Resource_limit -> Error Scalar.visit_limit
  | Core.Resource_exhausted Core.Literal -> Error Scalar.out_of_range
  | Cranelift.Error reason -> Error (Scalar.Backend_error reason)

let call program input =
  if input < 0 then
    Error (Scalar.Unsupported_entry "expected a natural argument")
  else
    try
      let result =
        match program with
        | Portable plan -> interpret plan input
        | Native code -> Cranelift.invoke_unary code input
      in
      if result < 0 then Error Scalar.out_of_range else Ok result
    with Core.Resource_exhausted Core.Literal -> Error Scalar.out_of_range

let code_size = function
  | Native code -> Cranelift.code_size code
  | Portable _ -> 0
