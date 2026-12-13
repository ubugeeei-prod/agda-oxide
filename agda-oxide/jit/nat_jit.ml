(* An assignment is emitted exactly once per arithmetic or split node.
   Helpers refer to their argument registers, so neither duplication nor
   discarding an argument changes its admission or overflow checks. *)
type operand = Input | Literal of int | Register of int

type instruction =
  | Binary of {
      dst : int;
      op : Scalar.arithmetic;
      left : operand;
      right : operand;
    }
  | Split of { dst : int; test : operand; zero : block; successor : block }

and block = { steps : instruction array; output : operand }

type plan = { slots : int; body : block }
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
  let assign step =
    let dst = !count in
    incr count;
    instructions := step dst :: !instructions;
    Register dst
  in
  let emit op left right =
    assign (fun dst -> Binary { dst; op; left; right })
  in
  (* Each branch reads the preceding registers and writes its own slots.
     Both share the admission budget, even if the test is a literal. *)
  let block build =
    let previous = !instructions in
    instructions := [];
    let output = build () in
    let steps = Array.of_list (List.rev !instructions) in
    instructions := previous;
    { steps; output }
  in
  let rec invoke id arguments =
    let arity = List.length arguments in
    let rec bind env size pending tree =
      visit ();
      match (tree, pending) with
      | Core.Bind body, arg :: rest -> bind (arg :: env) (size + 1) rest body
      | Core.Body body, [] -> read id env body
      | Core.Bound (Core.Var i, body), _ when i >= 0 && i < size ->
          bind (List.nth env i :: env) (size + 1) pending body
      | ( Core.Split
            {
              slot;
              data;
              branches = [: Some (0, z); Some (1, s) :];
              index_refinements = None;
            },
          _ )
        when data = datatype && slot >= 0 && slot < size ->
          (* Case slots count from the oldest binding. The predecessor
             goes above all current bindings, before any later parameters. *)
          let test = List.nth env (size - slot - 1) in
          let zero = block (fun () -> bind env size pending z) in
          let successor =
            block (fun () ->
                let pred = emit Scalar.Minus test (Literal 1) in
                bind (pred :: env) (size + 1) pending s)
          in
          assign (fun dst -> Split { dst; test; zero; successor })
      | _ -> Scalar.unsupported "expected an exhaustive natural function"
    in
    bind [] 0 arguments (Scalar.natural_function checked ~datatype ~arity id)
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
        | _ -> invoke id [ left; right ])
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
              invoke id (List.map (read owner env) args)
          | _ ->
              Scalar.unsupported
                "expected a first-order natural call with at most 64 arguments"
        in
        collect head [ last ] 1
    | _ -> Scalar.unsupported "unsupported runtime natural expression"
  in
  let body = block (fun () -> invoke entry [ Input ]) in
  { slots = !count; body }

let rec evaluate registers input body =
  let get = function
    | Input -> input
    | Literal n -> n
    | Register i -> registers.(i)
  in
  for i = 0 to Array.length body.steps - 1 do
    match body.steps.(i) with
    | Split { dst; test; zero; successor } ->
        let arm = if get test = 0 then zero else successor in
        registers.(dst) <- evaluate registers input arm
    | Binary { dst; op; left; right } ->
        let x = get left and y = get right in
        registers.(dst) <-
          (match op with
          | Scalar.Plus -> Core.checked_add x y
          | Scalar.Minus -> max 0 (x - y)
          | Scalar.Times -> Core.checked_mul x y)
  done;
  get body.output

let interpret plan input = evaluate (Array.make plan.slots 0) input plan.body

let emit ~check_input finish plan =
  let builder = Cranelift.create ~max_words:16_384 () in
  let entry = Cranelift.declare builder ~parameters:1 in
  let block, args = Cranelift.block entry ~parameters:1 in
  let literal = Cranelift.iconst block in
  let binary = Cranelift.binary block in
  let compare = Cranelift.compare block in
  let zero = literal 0 and one = literal 1 and limit = literal max_int in
  let registers = Array.make plan.slots zero in
  let get = function
    | Input -> args.(0)
    | Literal n -> literal n
    | Register i -> registers.(i)
  in
  (* Until the first failure both operands are in [0,max_int]. A sum fits
     in I64. For products the high half must also be zero. Every failure
     sticks to the result, including after multiplication by zero. *)
  (* C callers supply an arbitrary I64. A signed OCaml natural has
     already passed the corresponding range check in [call]. *)
  let failed =
    ref
      (if check_input then compare Cranelift.Unsigned_less limit args.(0)
       else zero)
  in
  let guard flag = failed := binary Cranelift.Or !failed flag in
  let bounded n =
    guard (compare Cranelift.Unsigned_less limit n);
    n
  in
  let rec run body =
    Array.iter step body.steps;
    get body.output
  and step = function
    | Split { dst; test; zero = base; successor } ->
        (* The single-block bridge admits only total arithmetic. Execute
           both arms from the same incoming failure flag. Only the selected
           value and flag can reach the continuation. *)
        let is_zero = compare Cranelift.Equal (get test) zero in
        let mask = binary Cranelift.Sub zero is_zero in
        let select x y =
          binary Cranelift.Xor y
            (binary Cranelift.And mask (binary Cranelift.Xor x y))
        in
        let incoming = !failed in
        let x = run base in
        let base_failed = !failed in
        failed := incoming;
        let y = run successor in
        failed := select base_failed !failed;
        registers.(dst) <- select x y
    | Binary { dst; op; left; right } ->
        let x = get left and y = get right in
        registers.(dst) <-
          (match op with
          | Scalar.Plus -> bounded (binary Cranelift.Add x y)
          | Scalar.Times ->
              let high = binary Cranelift.Unsigned_mul_high x y in
              guard (compare Cranelift.Not_equal high zero);
              bounded (binary Cranelift.Mul x y)
          | Scalar.Minus ->
              let borrow = compare Cranelift.Unsigned_less x y in
              binary Cranelift.And (binary Cranelift.Sub x y)
                (binary Cranelift.Sub borrow one))
  in
  let result = run plan.body in
  Cranelift.return block
    (binary Cranelift.Or result (binary Cranelift.Sub zero !failed));
  finish builder ~entry

let with_plan checked ~entry use =
  try use (lower checked entry) with
  | Scalar.Refused (Scalar.Unsupported reason) ->
      Error (Scalar.Unsupported_entry reason)
  | Scalar.Refused Scalar.Resource_limit -> Error Scalar.visit_limit
  | Core.Resource_exhausted Core.Literal -> Error Scalar.out_of_range
  | Cranelift.Error reason -> Error (Scalar.Backend_error reason)

let prepare ?(native = true) checked ~entry =
  with_plan checked ~entry (fun plan ->
      match
        if native then emit ~check_input:false Cranelift.unary plan else None
      with
      | None -> Ok (Portable plan)
      | Some code -> Ok (Native code))

let artifact finish message ~max_bytes checked ~entry =
  with_plan checked ~entry (fun plan ->
      let bytes = emit ~check_input:true finish plan in
      if String.length bytes > max_bytes then Error (Scalar.Limit message)
      else Ok bytes)

let object_code =
  artifact Cranelift.unary_object "native object byte budget exhausted"

let dump = artifact Cranelift.unary_dump "CLIF dump byte budget exhausted"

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

(* Keep the input array intact on failure. Portable instructions write
   every register they read on the selected path before returning, so one
   scratch array suffices for the entire batch. *)
let batch program inputs =
  let count = Array.length inputs in
  if count = 0 || count > 4096 then
    Error (Scalar.Limit "expected 1 to 4096 natural inputs")
  else if Array.exists (fun n -> n < 0) inputs then
    Error (Scalar.Unsupported_entry "expected a natural argument")
  else
    try
      let output =
        match program with
        | Native code ->
            Array.map
              (fun n ->
                let result = Cranelift.invoke_unary code n in
                if result < 0 then
                  raise_notrace (Core.Resource_exhausted Core.Literal);
                result)
              inputs
        | Portable plan ->
            let registers = Array.make plan.slots 0 in
            Array.map (fun n -> evaluate registers n plan.body) inputs
      in
      Ok output
    with Core.Resource_exhausted Core.Literal -> Error Scalar.out_of_range

let code_size = function
  | Native code -> Cranelift.code_size code
  | Portable _ -> 0
