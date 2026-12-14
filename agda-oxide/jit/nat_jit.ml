(* An assignment is emitted exactly once per arithmetic or split node.
   Helpers refer to their argument registers, so neither duplication nor
   discarding an argument changes its admission or overflow checks. *)
type operand = Input | Literal of int | Register of int

(* Difference, Index_sum and Bounded_product are internal operations that fit
   on the selected path. Capped_product computes an internal distance
   for repeated natural subtraction, capped at the backend's limit. Source
   arithmetic always uses Minus and Times. Quotient and Remainder divide by
   the successor of their right operand, a natural. *)
type arithmetic =
  | Plus
  | Minus
  | Difference
  | Index_sum
  | Times
  | Bounded_product
  | Capped_product
  | Bit_and
  | Quotient
  | Remainder
  | Equal
  | Less

type instruction =
  | Binary of { dst : int; op : arithmetic; left : operand; right : operand }
  | Repeat of { dst : int; base : int; args : operand array }
  | Split of { dst : int; test : operand; zero : block; successor : block }
  (* A cell in the arena (decision 1338): a header word 2o + 1 for the
     constructor's ordinal o, then one word per field. [dst] receives the
     cell's byte offset. *)
  | Allocate of { dst : int; tag : int; fields : operand array }
  (* Word [index] of a cell, the header at 0 and the fields after it. *)
  | Load of { dst : int; cell : operand; index : int }

and block = { steps : instruction array; output : operand }

type code =
  | Straight of block
  | Loop of {
      setup : block;
      base : int;
      initial : operand array;
      body : code;
      resume : (int * code) option;
    }

(* [heap] is set when the code allocates or loads, so only such a plan
   takes an arena. *)
type plan = { slots : int; code : code; heap : bool }

(* Another front end, such as the erased one of decision 1354, builds the
   same plan, so both are checked against the same evaluator, emitter and
   budgets. *)
module Plan = struct
  type nonrec operand = operand = Input | Literal of int | Register of int

  type nonrec arithmetic = arithmetic =
    | Plus
    | Minus
    | Difference
    | Index_sum
    | Times
    | Bounded_product
    | Capped_product
    | Bit_and
    | Quotient
    | Remainder
    | Equal
    | Less

  type nonrec instruction = instruction =
    | Binary of { dst : int; op : arithmetic; left : operand; right : operand }
    | Repeat of { dst : int; base : int; args : operand array }
    | Split of { dst : int; test : operand; zero : block; successor : block }
    | Allocate of { dst : int; tag : int; fields : operand array }
    | Load of { dst : int; cell : operand; index : int }

  and block = block = { steps : instruction array; output : operand }

  type nonrec code = code =
    | Straight of block
    | Loop of {
        setup : block;
        base : int;
        initial : operand array;
        body : code;
        resume : (int * code) option;
      }

  type t = plan = { slots : int; code : code; heap : bool }
end

type front_end = Check.t -> entry:int -> (Plan.t, Scalar.error) result

(* The arena holds 16 bytes to 1 GiB, a power of two, with the scratch word
   at offset 0. Allocation starts at offset 8. *)
let default_arena = 1 lsl 20
let maximum_arena = 1 lsl 30

let valid_arena bytes =
  bytes >= 16 && bytes <= maximum_arena && bytes land (bytes - 1) = 0

let arena_exhausted = Scalar.Limit "natural arena exhausted"

(* Match the unary Cranelift reader. Each stage shares the input's fuel. *)
let max_loops = 8

exception Too_many_loops
exception Too_many of string

let reentries = 4096
let exhausted = Scalar.Limit "natural recursion budget exhausted"

(* An arm can suspend at a recursive call. Its prefix runs once,
   before the first suspension, even if the arm itself is not selected. *)
type arm = { test : operand; on_zero : bool; mutable prefix : instruction list }

type suspension = {
  fn : int;
  args : operand array;
  slot : int;
  (* The result slot, or the tuple of registers reserved for a record. *)
  result : operand;
  setup : instruction list;
  active : operand;
  prior : suspension option;
}

(* A two-seed step can read f(k), f(k+1) or both. Evaluating an
   unused answer could reject an otherwise successful input. *)
type history = Both | Recent | Older

exception Single_answer of int * history

type pair = {
  position : int;
  recent_index : operand;
  recent_answer : operand;
  mutable uses_older : bool;
  mutable uses_recent : bool;
}

type refinement = Plain | One | Two of operand

(* The split position always descends. Every other parameter has a
   loop-invariant stride. A runtime stride can be zero, so keep an explicit
   distinction between adding a value and passing an argument unchanged. *)
type stride = Unchanged | Increase of operand | Decrease of operand
type progression = Fixed | Changing of stride array | Paired of pair

let stride progression i =
  match progression with
  | Changing steps -> steps.(i)
  | Fixed | Paired _ -> Unchanged

exception Recursive of int

(* Only a saturated call at the root of a clause can replace the state.
   Keep the nonrecursive path free of argument-spine allocation. *)
let tail_arguments id term =
  let rec collect term args n =
    match term with
    | Core.App (fn, arg) when n < 64 -> collect fn (arg :: args) (n + 1)
    | Core.Def fn when fn = id && n > 0 -> Some args
    | _ -> None
  in
  collect term [] 0

(* A top-level unary body is closed before its first binder. Applying
   that body to slot zero cannot capture an outer variable. Use the same
   tree on the discovery pass and when reconstructing a loop call. *)
(* A Boolean is the word 0 or 1 (decision 1317). The layout check
   refuses Booleans with active constructor rewrites. *)
let is_boolean checked d =
  match Scalar.boolean_layout checked d with
  | _ -> true
  | exception Scalar.Refused _ -> false

let rec spine args = function
  | Core.App (f, a) -> spine (a :: args) f
  | Core.Def d -> Some (d, args)
  | _ -> None

(* A datatype without indices, other than the naturals, Booleans and
   records, is a word (decision 1338). Its constructor o without fields is
   the odd word 2o + 1. A constructor with fields is the even offset of an
   arena cell whose header is 2o + 1. *)
let is_enumeration checked ~datatype d =
  d <> datatype
  && (not (is_boolean checked d))
  &&
  match Scalar.definition checked d with
  | _, Core.Datatype info -> (not info.record) && info.indices = 0
  | _ -> false

(* A data type is such a datatype applied to all its parameters. *)
let data_type checked ~datatype term =
  match spine [] term with
  | Some (d, args) -> (
      is_enumeration checked ~datatype d
      &&
      match Scalar.definition checked d with
      | _, Core.Datatype info -> info.parameters = List.length args
      | _ -> false)
  | None -> false

let enumeration_word ordinal = (2 * ordinal) + 1

(* Field types of a record are open over its parameters. Evaluate one
   under the parameter values of a closed type spine, reducing an applied
   lambda such as [B fst] for [B = λ _ → Nat]. A field variable has no
   value, so a type that depends on an earlier field does not evaluate. *)
type type_value =
  | Type_term of Core.term
  | Type_function of
      (unit -> Core.term option) * (type_value option -> type_value option)

let rec closed depth = function
  | Core.Var i -> i < depth
  | Core.App (f, a) -> closed depth f && closed depth a
  | Core.Lam (_, body) -> closed (depth + 1) body
  | Core.Pi (_, a, b) -> closed depth a && closed (depth + 1) b
  | Core.Proj (r, _, _) -> closed depth r
  | Core.Def _ | Core.Con _ | Core.Meta _ | Core.Sort _ | Core.Lit _ -> true

(* A type definition without a split, such as [A × B = Σ A (λ _ → B)],
   unfolds to its body. The fuel bounds the unfolding. *)
let rec evaluate checked fuel env term =
  if fuel = 0 then None
  else
    let evaluate = evaluate checked (fuel - 1) in
    match term with
    | Core.Var i -> Option.join (List.nth_opt env i)
    | Core.Lam (binder, body) ->
        (* A non-dependent function reifies to a lambda over its closed
           result, as [λ _ → Nat] after substituting [B]. *)
        let reify () =
          if closed 0 term then Some term
          else
            match evaluate (None :: env) body with
            | Some (Type_term t) when closed 0 t -> Some (Core.Lam (binder, t))
            | _ -> None
        in
        Some (Type_function (reify, fun arg -> evaluate (arg :: env) body))
    | Core.App (f, a) -> (
        match evaluate env f with
        | Some (Type_function (_, apply)) -> apply (evaluate env a)
        | Some (Type_term head) ->
            let argument =
              match evaluate env a with
              | Some (Type_term t) -> Some t
              | Some (Type_function (reify, _)) -> reify ()
              | None -> None
            in
            Option.map (fun t -> Type_term (Core.App (head, t))) argument
        | None -> None)
    | Core.Def d -> (
        match Scalar.definition checked d with
        | _, Core.Function { tree = Some tree; builtin = None; _ } ->
            let rec lambda env = function
              | Core.Bind rest ->
                  Some
                    (Type_function
                       ((fun () -> None), fun arg -> lambda (arg :: env) rest))
              | Core.Body body -> evaluate env body
              | _ -> None
            in
            lambda [] tree
        | _ -> Some (Type_term term))
    | Core.Meta _ | Core.Sort _ -> Some (Type_term term)
    | _ -> None

(* A record with one constructor and no indices. Return its field count. *)
let record_layout checked d =
  match Scalar.definition checked d with
  | _, Core.Datatype info when info.record && info.indices = 0 -> (
      match info.constructors with
      | [| only |] -> (
          match Scalar.definition checked only with
          | _, Core.Constructor constructor -> Some (only, constructor.fields)
          | _ -> None)
      | _ -> None)
  | _ -> None

(* A small record type (decisions 1322 and 1331) is a closed application of
   such a record to all its parameters. Each field is relevant and has a
   natural, Boolean or small record type once the parameters are
   substituted. It has at most eight words after flattening and eight
   levels of nesting. Return its word count and closed field types. *)
let record_type checked ~datatype term =
  let scalar = function
    | Core.Def d when d = datatype || is_boolean checked d -> true
    | term -> data_type checked ~datatype term
  in
  let rec words depth term =
    if depth = 0 then None
    else
      let term =
        match evaluate checked 64 [] term with
        | Some (Type_term t) -> t
        | _ -> term
      in
      match spine [] term with
      | None -> None
      | Some (d, args) -> (
          match (record_layout checked d, Scalar.definition checked d) with
          | Some (only, _), (_, Core.Datatype info)
            when info.parameters = List.length args -> (
              match Scalar.definition checked only with
              | signature, Core.Constructor _ ->
                  let rec parameters env args = function
                    | Core.Pi (_, _, rest) when args <> [] ->
                        let value = evaluate checked 64 [] (List.hd args) in
                        if Option.is_none value then None
                        else parameters (value :: env) (List.tl args) rest
                    | rest when args = [] -> fields env 0 [] rest
                    | _ -> None
                  and fields env total types = function
                    | Core.Pi (binder, domain, rest) when Scalar.explicit binder
                      -> (
                        match evaluate checked 64 env domain with
                        | Some (Type_term field) -> (
                            let width =
                              if scalar field then Some 1
                              else Option.map fst (words (depth - 1) field)
                            in
                            match width with
                            | Some width when total + width <= 8 ->
                                fields (None :: env) (total + width)
                                  (field :: types) rest
                            | _ -> None)
                        | _ -> None)
                    | Core.Def _ | Core.App _ -> Some (total, List.rev types)
                    | _ -> None
                  in
                  parameters [] args signature
              | _ -> None)
          | _ -> None)
  in
  if scalar term then None else words 8 term

(* An unparameterized small record, by its type id. Return its field
   count. *)
let small_record checked ~datatype d =
  match record_type checked ~datatype (Core.Def d) with
  | Some (_, types) -> Some (List.length types)
  | None -> None

(* A helper may take explicit natural or Boolean arguments and irrelevant
   arguments of any type, such as [.{{_ : NonZero d}}], and return a natural
   or a Boolean. Return the irrelevant positions and whether the signature
   leaves the all-natural shape. An irrelevant argument cannot affect the
   result, so the caller passes a placeholder instead of reading it. *)
let shape ?(records = false) ?(record_results = records) checked ~datatype
    ~arity id =
  match Scalar.definition checked id with
  | signature, Core.Function { tree = Some _; constant = None; builtin = None }
    ->
      let scalar = function
        | Core.Def d when d = datatype || is_boolean checked d -> true
        | term -> data_type checked ~datatype term
      in
      let record allowed term =
        allowed && record_type checked ~datatype term <> None
      in
      let word term = scalar term || record records term in
      let rec scan i positions extended = function
        | Core.Pi (binder, domain, rest)
          when i < arity && Scalar.explicit binder && word domain ->
            scan (i + 1) positions
              (extended || domain <> Core.Def datatype)
              rest
        | Core.Pi (binder, _, rest) when i < arity && binder.Core.irrelevant ->
            scan (i + 1) (i :: positions) true rest
        | result
          when i = arity && (scalar result || record record_results result) ->
            Some (positions, extended || result <> Core.Def datatype)
        | _ -> None
      in
      scan 0 [] false signature
  | _ -> None

let irrelevant checked ~datatype ~arity id =
  match shape ~records:true checked ~datatype ~arity id with
  | Some (positions, _) -> positions
  | None -> []

(* Inlined helpers may take and return records. Loops may take them
   (decision 1324) but not yet return them. *)
let natural_tree ?(records = false) ?(record_results = records) checked
    ~datatype ~arity id =
  match
    match shape ~records ~record_results checked ~datatype ~arity id with
    | None | Some (_, false) ->
        Scalar.natural_function checked ~datatype ~arity id
    | Some (_, true) -> (
        if Check.Hir.rewrites checked id then
          Scalar.unsupported "natural definition has active rewrite rules";
        match Scalar.definition checked id with
        | _, Core.Function { tree = Some tree; _ } -> tree
        | _ -> Scalar.unsupported "expected a natural function")
  with
  | Core.Body (Core.Lam (binder, body)) when arity = 1 && Scalar.explicit binder
    ->
      Core.Bind (Core.Body body)
  | Core.Body ((Core.Con _ | Core.Def _ | Core.App _) as head) when arity = 1 ->
      Core.Bind (Core.Body (Core.App (head, Core.Var 0)))
  | tree -> tree

type t =
  | Native of Cranelift.unary
  | Native_arena of Cranelift.unary * int
  | Portable of plan * int

let build checked entry targets histories =
  let layout =
    match Scalar.definition checked entry with
    | Core.Pi (binder, Core.Def domain, Core.Def result), _
      when Scalar.explicit binder
           && (domain = result || is_boolean checked result) ->
        Scalar.natural_layout checked domain
    | _ ->
        Scalar.unsupported "expected an explicit Nat → Nat or Nat → Bool entry"
  in
  let datatype = layout.datatype in
  let remaining = ref 256 and instructions = ref [] and count = ref 0 in
  let uses_heap = ref false in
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
  let unreachable () = emit Plus (Literal max_int) (Literal 1) in
  (* Charge a visit for an irrelevant argument and pass a placeholder,
     as the callee never reads it. *)
  let erased id arity = irrelevant checked ~datatype ~arity id in
  let placeholder () =
    visit ();
    Literal 0
  in
  (* Each branch reads the preceding registers and writes its own slots.
     Both share the admission budget, even if the test is a literal. *)
  let pending = ref None in
  let take_calls () =
    let calls = !pending in
    pending := None;
    calls
  in
  let path = ref [] in
  let finish output =
    { steps = Array.of_list (List.rev !instructions); output }
  in
  let branch test on_zero build =
    let parent = !path in
    let arm = { test; on_zero; prefix = !instructions } in
    path := arm :: parent;
    instructions := [];
    let body = finish (build ()) in
    instructions := arm.prefix;
    path := parent;
    body
  in
  let under test on_zero body =
    let skip = { steps = [||]; output = Literal 0 } in
    let zero, successor = if on_zero then (body, skip) else (skip, body) in
    assign (fun dst -> Split { dst; test; zero; successor })
  in
  (* Lift pending steps out through the enclosing splits, preserving each
     prefix outside its own test. The selected path returns one. A later
     suspension in the same arm must not replay any earlier steps. *)
  let suspend () =
    List.fold_left
      (fun active arm ->
        let body = finish active in
        instructions := arm.prefix;
        arm.prefix <- [];
        under arm.test arm.on_zero body)
      (Literal 1) !path
  in
  let earlier ~owner id =
    if id = owner && not (List.mem id targets) then raise_notrace (Recursive id);
    Scalar.earlier ~owner id
  in
  let mismatch () =
    Scalar.unsupported
      "expected consistent parameter updates and a checked predecessor"
  in
  (* A binary update spends two applications and two operands, as in
     [read]. Only addition permits a step on the left. *)
  let adjustment owner spend op =
    spend ();
    spend ();
    spend ();
    spend ();
    Scalar.earlier ~owner op;
    Scalar.arithmetic checked datatype op
  in
  let literal_step = function
    | Core.Nat n when n > 0 -> Literal n
    | Core.Wide_nat _ -> raise (Core.Resource_exhausted Core.Literal)
    | _ -> mismatch ()
  in
  let right op step =
    match op with
    | Scalar.Plus -> Increase step
    | Scalar.Minus -> Decrease step
    | Scalar.Times -> mismatch ()
  in
  let update owner spend fixed = function
    | Core.App (Core.App (Core.Def op, Core.Var j), Core.Var k)
      when j >= 0 && k >= 0 -> (
        let op = adjustment owner spend op in
        match fixed k with
        | Some step -> #(j, right op step)
        | None ->
            if op <> Scalar.Plus then mismatch ();
            let step =
              match fixed j with Some step -> step | None -> mismatch ()
            in
            #(k, Increase step))
    | Core.App (Core.App (Core.Def op, Core.Var j), Core.Lit literal)
      when j >= 0 ->
        let op = adjustment owner spend op in
        #(j, right op (literal_step literal))
    | Core.App (Core.App (Core.Def op, Core.Lit literal), Core.Var j)
      when j >= 0 ->
        if adjustment owner spend op <> Scalar.Plus then mismatch ();
        #(j, Increase (literal_step literal))
    | term ->
        let rec count n = function
          | Core.App (Core.Con c, term) when c = layout.suc ->
              spend ();
              count (n + 1) term
          | term ->
              let j =
                match term with
                | Core.Var j when j >= 0 && n > 0 -> j
                | _ -> mismatch ()
              in
              spend ();
              #(j, Increase (Literal n))
        in
        count 0 term
  in
  (* Only the successor clause can use a previous answer. Recheck each
     argument against the same progression, including repeated uses of a
     recursive result. Operand identity also permits aliases from [Bound]. *)
  let previous = ref None in
  (* Within an arm of a Boolean split on an operand, that operand equals
     the arm's constructor. A recursive call may pass the constructor
     for an unchanged parameter. *)
  let known = ref [] in
  let boolean_word c =
    match Scalar.definition checked c with
    | _, Core.Constructor info when is_boolean checked info.datatype ->
        let bool = Scalar.boolean_layout checked info.datatype in
        Some (if c = bool.true_ then 1 else 0)
    | _ -> None
  in
  let recurrence id env terms =
    match !previous with
    | Some (fn, expected, answer, progression) when id = fn ->
        let skipped = erased id (Array.length expected) in
        let rec check i result = function
          | [] when i = Array.length expected -> result
          | _ when i >= Array.length expected -> mismatch ()
          | _ :: rest when List.mem i skipped ->
              visit ();
              check (i + 1) result rest
          | term :: rest when stride progression i <> Unchanged ->
              let wanted = stride progression i in
              let fixed j =
                match (wanted, List.nth_opt env j) with
                | (Increase step | Decrease step), Some arg when arg = step ->
                    Some step
                | _ -> None
              in
              let #(j, step) = update id visit fixed term in
              if step <> wanted || List.nth_opt env j <> Some expected.(i) then
                mismatch ();
              check (i + 1) result rest
          | Core.Con c :: rest
            when Option.is_some (boolean_word c)
                 && (List.assoc_opt expected.(i) !known = boolean_word c
                    || Option.map (fun w -> Literal w) (boolean_word c)
                       = Some expected.(i)) ->
              visit ();
              check (i + 1) result rest
          | Core.Var j :: rest when j >= 0 -> (
              visit ();
              match List.nth_opt env j with
              | Some arg when arg = expected.(i) ->
                  (match progression with
                  | Paired p when i = p.position -> p.uses_older <- true
                  | _ -> ());
                  check (i + 1) result rest
              | Some arg -> (
                  match progression with
                  | Paired p when i = p.position && arg = p.recent_index ->
                      p.uses_recent <- true;
                      check (i + 1) p.recent_answer rest
                  | _ -> mismatch ())
              | None -> mismatch ())
          | Core.App (Core.Con c, Core.Var j) :: rest
            when c = layout.suc && j >= 0 -> (
              visit ();
              visit ();
              if List.nth_opt env j <> Some expected.(i) then mismatch ();
              match progression with
              | Paired p when i = p.position ->
                  p.uses_recent <- true;
                  check (i + 1) p.recent_answer rest
              | _ -> mismatch ())
          | _ -> mismatch ()
        in
        check 0 answer terms
    | _ ->
        if not (List.mem id targets) then raise_notrace (Recursive id);
        Scalar.unsupported "expected recursion in the successor clause"
  in
  (* The checker verifies the defining equations of both division helpers.
     If n ∸ j = suc r, div-helper k m n j = k + suc (r / (m + 1)) and
     mod-helper k m n j = r mod (m + 1). Otherwise they return k and k + n.
     With j = m the first is k + n / (m + 1). With k = 0 as well, the
     second is n mod (m + 1). *)
  let division id =
    let rec naturals arity = function
      | Core.Pi (binder, Core.Def domain, rest)
        when arity > 0 && domain = datatype && Scalar.explicit binder ->
          naturals (arity - 1) rest
      | Core.Def result -> arity = 0 && result = datatype
      | _ -> false
    in
    match Scalar.definition checked id with
    | ( signature,
        Core.Function
          {
            builtin = Some ((Core.Nat_div_helper | Core.Nat_mod_helper) as op);
            _;
          } )
      when naturals 4 signature ->
        if Check.Hir.rewrites checked id then
          Scalar.unsupported "natural division has active rewrite rules";
        Some (op = Core.Nat_div_helper)
    | _ -> None
  in
  (* Each division by a runtime value emits a long native sequence. *)
  let runtime_divisions = ref 0 in
  let divide quotient = function
    | [ k; m; n; j ] -> (
        visit ();
        (* Every natural is below 2^62, the divisor for the largest m. *)
        let by x =
          match m with
          | Literal m when m = max_int -> if quotient then Literal 0 else x
          | _ ->
              (match m with
              | Literal _ -> ()
              | _ ->
                  if !runtime_divisions = 8 then
                    raise_notrace
                      (Too_many "expected at most 8 runtime natural divisions");
                  incr runtime_divisions);
              emit (if quotient then Quotient else Remainder) x m
        in
        let add k x = match k with Literal 0 -> x | _ -> emit Plus k x in
        match k with
        | _ when j = m && quotient -> add k (by n)
        | Literal 0 when j = m -> by n
        | _ ->
            (* A quotient of r is at most r, so its successor fits. *)
            let t = emit Minus n j in
            let zero =
              branch t true (fun () -> if quotient then k else add k n)
            in
            let successor =
              branch t false (fun () ->
                  let r = emit Difference t (Literal 1) in
                  if quotient then add k (emit Index_sum (by r) (Literal 1))
                  else by r)
            in
            assign (fun dst -> Split { dst; test = t; zero; successor }))
    | _ -> Scalar.unsupported "expected a saturated natural division"
  in
  (* A successor split binds k with suc k equal to its scrutinee. A live
     loop step binds its index with a successor below the input. Reading
     suc k then reuses that operand, which needs no range check. *)
  let successors = ref [] in
  let exact pred succ = successors := (pred, succ) :: !successors in
  (* A record value is a tuple of operands. Its handle reserves a register
     slot that no instruction reads, so the tuple can be found again. *)
  let records = Hashtbl.create 8 in
  let handle fields =
    let slot = !count in
    incr count;
    Hashtbl.replace records slot fields;
    Register slot
  in
  let fields_of = function
    | Register slot -> Hashtbl.find_opt records slot
    | _ -> None
  in
  (* A record travels through loop state as its words, depth first. *)
  let rec flatten operand =
    match fields_of operand with
    | Some fields -> List.concat_map flatten (Array.to_list fields)
    | None -> [ operand ]
  in
  let rec rebuild template next =
    match fields_of template with
    | Some fields ->
        let next = ref next in
        let rebuilt =
          Array.map
            (fun field ->
              let operand, after = rebuild field !next in
              next := after;
              operand)
            fields
        in
        (handle rebuilt, !next)
    | None -> (Register next, next + 1)
  in
  (* A record value exists only where its type was admitted, so a
     constructor or a split needs just the layout. *)
  let data_constructor c =
    match Scalar.definition checked c with
    | _, Core.Constructor info
      when info.fields > 0 && is_enumeration checked ~datatype info.datatype ->
        Some info.fields
    | _ -> None
  in
  let record_constructor c =
    match Scalar.definition checked c with
    | _, Core.Constructor info -> (
        match record_layout checked info.datatype with
        | Some (only, fields) when only = c -> Some fields
        | _ -> None)
    | _ -> None
  in
  (* A repeating arm of a loop body yields the repeat marker. Opposite a
     record, it stands for the first word, and the other words are 0. *)
  let repeats = Hashtbl.create 4 in
  let is_repeat = function
    | Register slot -> Hashtbl.mem repeats slot
    | _ -> false
  in
  let rec shaped template first =
    match fields_of template with
    | Some fields ->
        let first = ref first in
        handle
          (Array.map
             (fun field ->
               let word = shaped field !first in
               first := None;
               word)
             fields)
    | None -> Option.value first ~default:(Literal 0)
  in
  (* When both arms return records, the first split carries the arms'
     instructions. Each word then selects between registers the chosen
     arm already wrote, with empty arms. *)
  let rec merge test zero successor =
    match (fields_of zero.output, fields_of successor.output) with
    | Some _, None when is_repeat successor.output ->
        merge test zero
          { successor with output = shaped zero.output (Some successor.output) }
    | None, Some _ when is_repeat zero.output ->
        merge test
          { zero with output = shaped successor.output (Some zero.output) }
          successor
    | None, None
      when zero.steps = [||] && successor.steps = [||]
           && zero.output = successor.output ->
        zero.output
    | None, None -> assign (fun dst -> Split { dst; test; zero; successor })
    | Some zs, Some ss when Array.length zs = Array.length ss ->
        let word output = { steps = [||]; output } in
        ignore
          (assign (fun dst ->
               Split
                 {
                   dst;
                   test;
                   zero = { zero with output = Literal 0 };
                   successor = { successor with output = Literal 0 };
                 }));
        handle (Array.map2 (fun z s -> merge test (word z) (word s)) zs ss)
    | _ -> Scalar.unsupported "expected record results in both arms"
  in
  (* Reserve one register per word of a record result. *)
  let rec fresh ty =
    match record_type checked ~datatype ty with
    | Some (_, types) ->
        handle
          (Array.of_list
             (List.map
                (fun field ->
                  if record_type checked ~datatype field <> None then
                    fresh field
                  else
                    let slot = !count in
                    incr count;
                    Register slot)
                types))
    | None -> Scalar.unsupported "expected a small record type"
  in
  let record_result id =
    let rec last = function
      | Core.Pi (_, _, rest) -> last rest
      | result when record_type checked ~datatype result <> None -> Some result
      | _ -> None
    in
    match Scalar.definition checked id with signature, _ -> last signature
  in
  (* A function whose body projects its last argument, as the checker
     generates for each record field. *)
  let projection id arity =
    match Scalar.definition checked id with
    | _, Core.Function { tree = Some tree; builtin = None; _ } ->
        let rec skip n = function
          | Core.Bind rest when n > 0 -> skip (n - 1) rest
          | Core.Body (Core.Proj (Core.Var 0, index, _)) when n = 0 ->
              Some index
          | _ -> None
        in
        skip arity tree
    | _ -> None
  in
  let calls = ref 0 in
  let rec call id args =
    if not (List.mem id targets) then invoke id args
    else (
      if !calls = max_loops then raise_notrace Too_many_loops;
      incr calls;
      let active = suspend () in
      let slot = !count in
      incr count;
      let result =
        match record_result id with
        | Some record -> fresh record
        | None -> Register slot
      in
      pending :=
        Some
          {
            fn = id;
            args = Array.of_list args;
            slot;
            result;
            setup = !instructions;
            active;
            prior = !pending;
          };
      instructions := [];
      result)
  and invoke ?loop id arguments =
    let arity = List.length arguments in
    let rec bind env size pending tree =
      visit ();
      match (tree, pending) with
      | Core.Bind body, arg :: rest -> bind (arg :: env) (size + 1) rest body
      | Core.Body body, [] -> (
          match loop with
          | None -> read id env body
          | Some (base, parents, decreasing) -> (
              match tail_arguments id body with
              | None -> read id env body
              | Some terms ->
                  if List.length terms <> arity then
                    Scalar.unsupported "recursive natural call changed arity";
                  (* The loop state omits irrelevant positions. *)
                  let skipped = erased id arity in
                  let args =
                    Array.of_list
                      (List.concat
                         (List.mapi
                            (fun i term ->
                              if List.mem i skipped then (
                                ignore (placeholder ());
                                [])
                              else flatten (argument id env term))
                            terms))
                  in
                  if Array.length args <> Array.length decreasing then
                    Scalar.unsupported "recursive record argument changed shape";
                  (* A single formal must descend on every backedge. Only
                     predecessor bindings from successor splits count. *)
                  let rec smaller i x =
                    match List.assoc_opt x !parents with
                    | None -> false
                    | Some parent ->
                        parent = Register (base + i) || smaller i parent
                  in
                  Array.iteri
                    (fun i x ->
                      if not (smaller i x) then decreasing.(i) <- false)
                    args;
                  if not (Array.exists Fun.id decreasing) then
                    Scalar.unsupported "expected a decreasing natural tail call";
                  let marker = assign (fun dst -> Repeat { dst; base; args }) in
                  (match marker with
                  | Register slot -> Hashtbl.replace repeats slot ()
                  | _ -> ());
                  marker))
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
          let zero = branch test true (fun () -> bind env size pending z) in
          let successor =
            branch test false (fun () ->
                let pred = emit Difference test (Literal 1) in
                exact pred test;
                (match loop with
                | Some (_, parents, _) -> parents := (pred, test) :: !parents
                | None -> ());
                bind (pred :: env) (size + 1) pending s)
          in
          merge test zero successor
      | ( Core.Split
            {
              slot;
              data;
              branches = [: Some (0, f); Some (0, t) :];
              index_refinements;
            },
          _ )
        when data <> datatype && is_boolean checked data && slot >= 0
             && slot < size
             &&
             match index_refinements with
             | None -> true
             | Some forced -> Iarray.for_all (fun shapes -> shapes = []) forced
        ->
          (* Neither Boolean constructor has a field. False is the word 0. *)
          let test = List.nth env (size - slot - 1) in
          let zero = branch test true (fun () -> bind env size pending f) in
          let successor =
            branch test false (fun () -> bind env size pending t)
          in
          merge test zero successor
      | ( Core.Split
            {
              slot;
              data;
              branches = [: Some (fields, body) :];
              index_refinements;
            },
          _ )
        when data <> datatype && slot >= 0 && slot < size
             && Option.map snd (record_layout checked data) = Some fields
             &&
             match index_refinements with
             | None -> true
             | Some forced -> Iarray.for_all (fun shapes -> shapes = []) forced
        -> (
          (* Bind the fields in order, as a successor binds its predecessor. *)
          match fields_of (List.nth env (size - slot - 1)) with
          | Some values when Array.length values = fields ->
              let env = Array.fold_left (fun env v -> v :: env) env values in
              bind env (size + fields) pending body
          | _ -> Scalar.unsupported "expected a record value")
      | Core.Split { slot; data; branches; index_refinements }, _
        when is_enumeration checked ~datatype data
             && slot >= 0 && slot < size
             && Iarray.exists Option.is_some branches
             &&
             match index_refinements with
             | None -> true
             | Some forced -> Iarray.for_all (fun shapes -> shapes = []) forced
        ->
          (* The tag is an odd word itself, or the header of a cell. Test
             each present arm's tag in turn. The last present arm takes
             every remaining tag, since absurd arms never occur. An arm
             with fields loads them from the cell, in order. *)
          let scrutinee = List.nth env (size - slot - 1) in
          let arms =
            List.filter_map Fun.id
              (List.mapi
                 (fun ordinal arm ->
                   Option.map
                     (fun (fields, tree) -> (ordinal, fields, tree))
                     arm)
                 (Iarray.to_list branches))
          in
          let cells = List.exists (fun (_, fields, _) -> fields > 0) arms in
          let tag =
            if not cells then scrutinee
            else (
              uses_heap := true;
              let odd = emit Bit_and scrutinee (Literal 1) in
              let header =
                branch odd true (fun () ->
                    assign (fun dst ->
                        Load { dst; cell = scrutinee; index = 0 }))
              in
              let word = branch odd false (fun () -> scrutinee) in
              assign (fun dst ->
                  Split { dst; test = odd; zero = header; successor = word }))
          in
          let enter fields tree () =
            let values =
              List.init fields (fun i ->
                  assign (fun dst ->
                      Load { dst; cell = scrutinee; index = i + 1 }))
            in
            (* A field is smaller than its cell for a tail call. *)
            (match loop with
            | Some (_, parents, _) ->
                List.iter
                  (fun v -> parents := (v, scrutinee) :: !parents)
                  values
            | None -> ());
            let env = List.fold_left (fun env v -> v :: env) env values in
            bind env (size + fields) pending tree
          in
          let rec chain = function
            | [] -> unreachable ()
            | [ (_, fields, tree) ] -> enter fields tree ()
            | (ordinal, fields, tree) :: rest ->
                let test =
                  emit Equal tag (Literal (enumeration_word ordinal))
                in
                let zero = branch test true (fun () -> chain rest) in
                let successor = branch test false (enter fields tree) in
                merge test zero successor
          in
          chain arms
      (* A tree without a clause for any constructor, such as an absurd
         irrelevant instance, cannot return. Reaching it on the selected
         path reports an out-of-range result rather than a value. *)
      | Core.Unreachable, _ -> unreachable ()
      | Core.Split { branches; _ }, _
        when not (Iarray.exists Option.is_some branches) ->
          unreachable ()
      | _ -> Scalar.unsupported "expected an exhaustive natural function"
    in
    bind [] 0 arguments (natural_tree ~records:true checked ~datatype ~arity id)
  and argument owner env term =
    visit ();
    read owner env term
  and read owner env term =
    visit ();
    match term with
    | Core.Var i when i >= 0 && i < List.length env -> List.nth env i
    | Core.Lit (Core.Nat n) when n >= 0 -> Literal n
    | Core.Lit (Core.Wide_nat _) -> raise (Core.Resource_exhausted Core.Literal)
    | Core.Con id when id = layout.zero -> Literal 0
    | Core.Con id -> (
        match Scalar.definition checked id with
        | _, Core.Constructor info when is_boolean checked info.datatype ->
            let bool = Scalar.boolean_layout checked info.datatype in
            Literal (if id = bool.true_ then 1 else 0)
        | _, Core.Constructor info
          when info.fields = 0 && is_enumeration checked ~datatype info.datatype
          ->
            if Check.Hir.rewrites checked id then
              Scalar.unsupported "constructor has active rewrite rules";
            Literal (enumeration_word info.ordinal)
        | _ when record_constructor id = Some 0 -> handle [||]
        | _ -> Scalar.unsupported "unsupported runtime constructor")
    | Core.Proj (record, index, _) -> (
        match fields_of (read owner env record) with
        | Some fields when index >= 0 && index < Array.length fields ->
            fields.(index)
        | _ -> Scalar.unsupported "expected a projection of a record value")
    | Core.App (Core.Con id, arg) when id = layout.suc -> (
        let pred = read owner env arg in
        match List.assoc_opt pred !successors with
        | Some succ -> succ
        | None -> emit Plus pred (Literal 1))
    | Core.Def id ->
        earlier ~owner id;
        let d, body = Scalar.natural_body checked id in
        if
          d <> datatype
          && (not (is_boolean checked d))
          && (not (is_enumeration checked ~datatype d))
          && small_record checked ~datatype d = None
        then Scalar.unsupported "expected a closed natural definition";
        read id [] body
    | Core.App (Core.Def id, arg) when id = owner -> recurrence id env [ arg ]
    | Core.App (Core.Def id, argument) ->
        earlier ~owner id;
        let arg =
          if erased id 1 = [] then read owner env argument else placeholder ()
        in
        call id [ arg ]
    | Core.App (Core.App (Core.Def id, x), y) when id = owner ->
        visit ();
        recurrence id env [ x; y ]
    | Core.App (Core.App (Core.Def id, x), y) -> (
        earlier ~owner id;
        visit ();
        let skipped = erased id 2 in
        let get i term =
          if List.mem i skipped then placeholder () else read owner env term
        in
        let left = get 0 x in
        let right = get 1 y in
        match Scalar.definition checked id with
        | ( Core.Pi (a, Core.Def p, Core.Pi (b, Core.Def q, Core.Def r)),
            Core.Function
              { builtin = Some ((Core.Nat_equal | Core.Nat_less) as test); _ } )
          when p = datatype && q = datatype && Scalar.explicit a
               && Scalar.explicit b && is_boolean checked r ->
            if Check.Hir.rewrites checked id then
              Scalar.unsupported "natural comparison has active rewrite rules";
            emit (if test = Core.Nat_equal then Equal else Less) left right
        | _, Core.Function { builtin = Some _; _ } ->
            let op =
              match Scalar.arithmetic checked datatype id with
              | Scalar.Plus -> Plus
              | Scalar.Minus -> Minus
              | Scalar.Times -> Times
            in
            emit op left right
        | _ -> call id [ left; right ])
    | Core.App (head, last) ->
        (* The unary and binary cases avoid building an argument spine.
           For longer calls, evaluate from the first argument to the last
           and bind the last parameter at de Bruijn index zero. *)
        let rec collect head args arity =
          match head with
          | Core.App (fn, arg) when arity < 64 ->
              visit ();
              collect fn (arg :: args) (arity + 1)
          | Core.Def id when id = owner -> recurrence id env args
          | Core.Def id when Option.is_some (projection id arity) -> (
              (* A projection function of a parameterized record takes the
                 parameters first. Only the record argument is read. *)
              earlier ~owner id;
              if Check.Hir.rewrites checked id then
                Scalar.unsupported "projection has active rewrite rules";
              let index = Option.get (projection id arity) in
              List.iter (fun _ -> visit ()) args;
              match fields_of (read owner env (List.nth args (arity - 1))) with
              | Some fields when index >= 0 && index < Array.length fields ->
                  fields.(index)
              | _ ->
                  Scalar.unsupported "expected a projection of a record value")
          | Core.Def id -> (
              earlier ~owner id;
              let erased =
                irrelevant checked ~datatype ~arity:(List.length args) id
              in
              let args =
                List.mapi
                  (fun i arg ->
                    if List.mem i erased then (
                      visit ();
                      Literal 0)
                    else read owner env arg)
                  args
              in
              match division id with
              | Some quotient -> divide quotient args
              | None -> call id args)
          | Core.Con c when record_constructor c = Some (List.length args) ->
              handle (Array.of_list (List.map (read owner env) args))
          | Core.Con c when data_constructor c = Some (List.length args) -> (
              if Check.Hir.rewrites checked c then
                Scalar.unsupported "constructor has active rewrite rules";
              let fields = Array.of_list (List.map (read owner env) args) in
              if Array.exists (fun f -> fields_of f <> None) fields then
                Scalar.unsupported "expected word fields in a data constructor";
              match Scalar.definition checked c with
              | _, Core.Constructor info ->
                  uses_heap := true;
                  assign (fun dst ->
                      Allocate
                        { dst; tag = enumeration_word info.ordinal; fields })
              | _ -> Scalar.unsupported "expected a data constructor")
          | _ ->
              Scalar.unsupported
                "expected a first-order natural call with at most 64 arguments"
        in
        collect head [ last ] 1
    | _ -> Scalar.unsupported "unsupported runtime natural expression"
  in
  (* Match a single split, preserving the existing tail-call lowering
     for direct calls. Skip aliases and trailing parameters in this bounded lookahead.
     The actual traversal checks and charges every alias in both clauses. *)
  let rec non_tail depth id = function
    | (Core.Bind body | Core.Bound (_, body)) when depth > 0 ->
        non_tail (depth - 1) id body
    | Core.Body term -> tail_arguments id term = None
    | Core.Split { data; branches = [: Some (0, f); Some (0, t) :]; _ }
      when data <> datatype && is_boolean checked data ->
        non_tail depth id f && non_tail depth id t
    | _ -> false
  in
  (* The first split binds its predecessor at slot [bound]. Only a
     second split on that precise binder can build a rolling pair. *)
  let rec second depth id bound = function
    | (Core.Bind body | Core.Bound (_, body)) when depth > 0 ->
        second (depth - 1) id bound body
    | Core.Split
        {
          slot;
          data;
          branches = [: Some (0, z); Some (1, s) :];
          index_refinements = None;
        }
      when slot = bound && data = datatype ->
        non_tail depth id z && non_tail depth id s
    | _ -> false
  in
  let rec split id arity bound = function
    | Core.Bind tree when bound < arity -> split id arity (bound + 1) tree
    | Core.Split
        {
          slot;
          data;
          branches = [: Some (0, z); Some (1, s) :];
          index_refinements = None;
        }
      when slot >= 0 && slot < bound && data = datatype ->
        if non_tail !remaining id s then Some (bound, slot, z, s, false)
        else if non_tail !remaining id z && second !remaining id bound s then
          Some (bound, slot, z, s, true)
        else None
    | _ -> None
  in
  (* Determine the terminal parameters before compiling the seed. Only
     inspect the first self application. This lookahead is independently
     bounded by the remaining visit budget. The ordinary reader still
     charges every application and verifies each binder at every call. *)
  let progression id initial slot tree =
    let arity = Array.length initial in
    let skipped = erased id arity in
    if arity = 1 then Fixed
    else
      let budget = ref !remaining in
      let spend () =
        if !budget = 0 then raise_notrace (Scalar.Refused Scalar.Resource_limit);
        decr budget
      in
      (* Inspect the arguments only after identifying the head. An
         enclosing addition or another helper may have its own literals. *)
      (* A fixed parameter must also occur as a bare variable at its
         own position in this saturated call. Look only at its argument
         spine (at most 63 entries). The recurrence reader verifies that
         position and the moving binder using distinct restored registers,
         even when the caller supplied the same operand for both. *)
      let rec fixed root i j =
        match root with
        | Core.App (_, Core.Var k) when i <> slot && k = j -> Some initial.(i)
        | Core.App (fn, _) -> fixed fn (i - 1) j
        | _ -> None
      in
      let rec arguments root i steps = function
        | Core.App (fn, arg) when i >= 0 ->
            let steps =
              match arg with
              | Core.Var _ -> steps
              | _ when List.mem i skipped -> steps
              (* The recurrence checker compares a Boolean literal with
                 the parameter it leaves unchanged. *)
              | Core.Con c when Option.is_some (boolean_word c) -> steps
              | _ when i = slot -> mismatch ()
              | _ ->
                  let #(_, step) =
                    update id spend (fixed root (arity - 1)) arg
                  in
                  let steps =
                    if Array.length steps = 0 then Array.make arity Unchanged
                    else steps
                  in
                  steps.(i) <- step;
                  steps
            in
            arguments root (i - 1) steps fn
        | _ -> if Array.length steps = 0 then Fixed else Changing steps
      in
      let rec find root i = function
        | Core.Def fn when fn = id && i = -1 ->
            Some (arguments root (arity - 1) [||] root)
        | Core.App (fn, arg) -> (
            spend ();
            match find root (i - 1) fn with
            | None -> find arg (arity - 1) arg
            | found -> found)
        | _ -> None
      in
      let rec scan = function
        | Core.Bind body | Core.Bound (_, body) ->
            spend ();
            scan body
        | Core.Body term ->
            Option.value ~default:Fixed (find term (arity - 1) term)
        | _ -> Fixed
      in
      scan tree
  in
  let clause id initial bound slot current predecessor refinement tree =
    let formal i = if i = slot then current else initial.(i) in
    let rec prefix i env =
      if i = bound then env else prefix (i + 1) (formal i :: env)
    in
    let env = prefix 0 [] in
    let env =
      match predecessor with
      | None -> env
      | Some k ->
          exact k current;
          k :: env
    in
    let rec bind env i refinement tree =
      visit ();
      match tree with
      | Core.Bind body when i < Array.length initial ->
          bind (formal i :: env) (i + 1) refinement body
      | Core.Bound (Core.Var j, body) when j >= 0 && j < List.length env ->
          bind (List.nth env j :: env) i refinement body
      | Core.Split
          {
            slot;
            data;
            branches = [: Some (0, z); Some (1, s) :];
            index_refinements = None;
          }
        when slot = bound && data = datatype -> (
          match refinement with
          | One -> bind env i Plain z
          | Two older ->
              Option.iter (exact older) predecessor;
              bind (older :: env) i Plain s
          | Plain -> Scalar.unsupported "unexpected nested split")
      | Core.Split
          {
            slot;
            data;
            branches = [: Some (0, f); Some (0, t) :];
            index_refinements;
          }
        when data <> datatype && is_boolean checked data && refinement = Plain
             && slot >= 0
             && slot < List.length env
             &&
             match index_refinements with
             | None -> true
             | Some forced -> Iarray.for_all (fun shapes -> shapes = []) forced
        ->
          (* A Boolean split in a recursion clause selects its arm like an
             inlined helper. Both arms see the same recursive answer. *)
          let test = List.nth env (List.length env - slot - 1) in
          let arm word body () =
            let saved = !known in
            known := (test, word) :: saved;
            let result = bind env i refinement body in
            known := saved;
            result
          in
          let zero = branch test true (arm 0 f) in
          let successor = branch test false (arm 1 t) in
          merge test zero successor
      | Core.Body term when i = Array.length initial && refinement = Plain ->
          read id env term
      | _ -> Scalar.unsupported "expected a natural recursion clause"
    in
    bind env bound refinement tree
  in
  let rec loop active resume initial compile =
    let base = !count in
    let setup = finish active in
    instructions := [];
    (* Reserve disjoint current and next state. *)
    count := base + (2 * Array.length initial);
    (* A suspended iteration keeps the outer registers live. Guard every
       prefix lifted from the body, even inside a skipped outer call. *)
    (path :=
       match active with
       | Literal 1 -> []
       | _ -> [ { test = active; on_zero = false; prefix = [] } ]);
    let suffix = Straight (finish (compile base)) in
    path := [];
    let body = prepend (take_calls ()) suffix in
    Loop { setup; base; initial; body; resume }
  and compile_loop ~result active id initial resume =
    let arity = Array.length initial in
    if arity > 63 then Scalar.unsupported "expected at most 63 loop arguments";
    (* A Boolean split before the recursion position, on an argument the
       call fixes to a literal, selects its arm once. A primitive
       recursion then passes the same literal on every call. *)
    let rec settle bound = function
      | Core.Bind rest when bound < arity -> Core.Bind (settle (bound + 1) rest)
      | Core.Split { slot; data; branches = [: Some (0, f); Some (0, t) :]; _ }
        when data <> datatype && is_boolean checked data && slot >= 0
             && slot < bound
             && (initial.(slot) = Literal 0 || initial.(slot) = Literal 1) ->
          visit ();
          settle bound (if initial.(slot) = Literal 0 then f else t)
      | tree -> tree
    in
    match
      split id arity 0
        (settle 0 (natural_tree ~records:true checked ~datatype ~arity id))
    with
    | Some _ when fields_of result <> None ->
        Scalar.unsupported "expected a natural or Boolean fold result"
    | Some (bound, slot, z, s, paired) ->
        for _ = 1 to bound + 1 do
          visit ()
        done;
        (* The base clause runs once, before the loop, and can itself
           suspend. Keep its own calls between the caller's prefix and
           this header. Inactive arms must skip the entire seed chain. *)
        let guarded test compute =
          match test with
          | Literal 1 -> compute ()
          | _ -> under test false (branch test false compute)
        in
        let change = if paired then Fixed else progression id initial slot s in
        let distance product step n =
          match step with Literal 1 -> n | _ -> emit product step n
        in
        (* Recover decreasing parameters from the original argument.
           Once subtraction reaches zero, the terminal value alone loses
           the distance to the first nonzero value on the way back. *)
        let decrease start step depth =
          emit Minus start (distance Capped_product step depth)
        in
        (* Check the total distance before adding it to the parameter.
           Even a discarded seed checks both operations on the active path. *)
        let terminal =
          match change with
          | Changing steps ->
              Array.mapi
                (fun i arg ->
                  match steps.(i) with
                  | Increase step ->
                      guarded active (fun () ->
                          emit Plus arg (distance Times step initial.(slot)))
                  | Decrease step -> decrease arg step initial.(slot)
                  | Unchanged -> arg)
                initial
          | Fixed | Paired _ -> initial
        in
        let initialize () =
          clause id terminal bound slot (Literal 0) None Plain z
        in
        (* A one-seed fold always uses its most recent answer. *)
        let history =
          if paired then
            Option.value ~default:Both (List.assoc_opt id histories)
          else Recent
        in
        let state =
          if not paired then
            [| initial.(slot); Literal 0; guarded active initialize |]
          else
            let n = initial.(slot) in
            let empty output = { steps = [||]; output } in
            let one () =
              clause id initial bound slot (Literal 1) (Some (Literal 0)) One s
            in
            match history with
            | Both ->
                (* Inputs zero and one evaluate only their own seed. For
                   larger inputs compute both seeds in ascending order. *)
                let rest = emit Minus n (Literal 1) in
                let need_zero =
                  assign (fun dst ->
                      Split
                        {
                          dst;
                          test = n;
                          zero = empty (Literal 1);
                          successor = empty rest;
                        })
                in
                let older =
                  guarded active (fun () -> guarded need_zero initialize)
                in
                let recent =
                  guarded active (fun () ->
                      let successor = branch n false one in
                      assign (fun dst ->
                          Split { dst; test = n; zero = empty older; successor }))
                in
                [| rest; Literal 0; recent; older |]
            | Recent | Older ->
                (* A single predecessor reaches only one seed. With stride two,
                   start at the low bit and leave an even distance. *)
                let start =
                  if history = Older then emit Bit_and n (Literal 1) else n
                in
                let seed =
                  guarded active (fun () ->
                      let zero = branch start true initialize in
                      let successor = branch start false one in
                      assign (fun dst ->
                          Split { dst; test = start; zero; successor }))
                in
                if history = Older then
                  [| emit Difference n start; start; seed |]
                else [| emit Minus n (Literal 1); Literal 0; seed |]
        in
        let seeds = take_calls () in
        (* The answer holds f(index) for a one-seed fold or an older-only
           step. For a recent or rolling step it holds f(index + 1) on
           each live iteration. Only a rolling step also needs f(index). *)
        let code =
          loop active resume state (fun base ->
              let test = Register base
              and index = Register (base + 1)
              and answer = Register (base + 2) in
              let zero = { steps = [||]; output = answer } in
              let successor =
                branch test false (fun () ->
                    let rest =
                      emit Difference test
                        (Literal (if history = Older then 2 else 1))
                    in
                    (* A live step computes at most the original input.
                       Its source index is index + 1 for one seed, or
                       index + 2 for two seeds. *)
                    let next = emit Index_sum index (Literal 1) in
                    let expected = Array.copy initial in
                    expected.(slot) <- index;
                    let args =
                      if paired then (
                        let p =
                          {
                            position = slot;
                            recent_index = next;
                            recent_answer = answer;
                            uses_older = false;
                            uses_recent = false;
                          }
                        in
                        let older =
                          if history = Both then Register (base + 3) else answer
                        in
                        previous := Some (id, expected, older, Paired p);
                        let current = emit Index_sum next (Literal 1) in
                        let value =
                          clause id initial bound slot current (Some next)
                            (Two index) s
                        in
                        let used =
                          match (p.uses_older, p.uses_recent) with
                          | true, true -> Both
                          | true, false -> Older
                          | false, true -> Recent
                          | false, false -> mismatch ()
                        in
                        if used <> history then (
                          if history <> Both then mismatch ();
                          raise_notrace (Single_answer (id, used)));
                        match history with
                        | Both -> [| rest; next; value; answer |]
                        | Recent -> [| rest; next; value |]
                        | Older -> [| rest; current; value |])
                      else (
                        (* For an increase, k + 1 <= n bounds the product
                           by the checked distance. For a decrease, rest
                           is the depth of the original recursive call. *)
                        (match change with
                        | Changing steps ->
                            Array.iteri
                              (fun i last ->
                                match steps.(i) with
                                | Unchanged -> ()
                                | Decrease step ->
                                    expected.(i) <-
                                      decrease initial.(i) step rest
                                | Increase step ->
                                    expected.(i) <-
                                      emit Difference last
                                        (distance Bounded_product step next))
                              terminal
                        | Fixed | Paired _ -> ());
                        previous := Some (id, expected, answer, change);
                        let value =
                          clause id expected bound slot next (Some index) Plain
                            s
                        in
                        [| rest; next; value |])
                    in
                    previous := None;
                    assign (fun dst -> Repeat { dst; base; args }))
              in
              assign (fun dst -> Split { dst; test; zero; successor }))
        in
        prepend seeds code
    | None -> (
        (* Carry only the relevant arguments. An irrelevant formal reads
           the placeholder in every iteration. *)
        let skipped = erased id arity in
        let kept =
          List.filter
            (fun i -> not (List.mem i skipped))
            (List.init arity Fun.id)
        in
        let carried =
          Array.of_list (List.concat_map (fun i -> flatten initial.(i)) kept)
        in
        (* A record result leaves the body as its first word, which is the
           repeat marker on a backedge. The continuation copies the final
           words into the registers the call reserved. *)
        let words = ref None in
        let code =
          loop active resume carried (fun base ->
              let rec formals slot i =
                if i = arity then []
                else if List.mem i skipped then Literal 0 :: formals slot (i + 1)
                else
                  let formal, next = rebuild initial.(i) (base + slot) in
                  formal :: formals (next - base) (i + 1)
              in
              let state =
                (base, ref [], Array.make (Array.length carried) true)
              in
              let output = invoke ~loop:state id (formals 0 0) in
              match fields_of output with
              | None -> output
              | Some _ ->
                  let leaves = flatten output in
                  words := Some leaves;
                  List.hd leaves)
        in
        match (!words, code) with
        | None, _ -> code
        | Some leaves, Loop body -> (
            let targets = flatten result in
            if List.length targets <> List.length leaves then
              Scalar.unsupported "recursive record result changed shape";
            let copies =
              Array.of_list
                (List.map2
                   (fun target leaf ->
                     match target with
                     | Register dst ->
                         Binary
                           {
                             dst;
                             op = Index_sum;
                             left = leaf;
                             right = Literal 0;
                           }
                     | _ -> Scalar.unsupported "expected a reserved record word")
                   targets leaves)
            in
            let before = function
              | Straight block ->
                  Straight
                    { block with steps = Array.append copies block.steps }
              | Loop next ->
                  Loop
                    {
                      next with
                      setup =
                        {
                          next.setup with
                          steps = Array.append copies next.setup.steps;
                        };
                    }
            in
            match body.resume with
            | Some (slot, suffix) ->
                Loop { body with resume = Some (slot, before suffix) }
            | None -> Scalar.unsupported "expected a continuation for a record")
        | Some _, Straight _ -> Scalar.unsupported "expected a record loop")
  and prepend pending suffix =
    match pending with
    | None -> suffix
    | Some last -> assemble (Some (last.slot, suffix)) last
  (* Read calls in evaluation order and assemble from the last call
     backwards. A seed's inner calls use the same counter and slots. *)
  and assemble resume call =
    instructions := call.setup;
    let code =
      compile_loop ~result:call.result call.active call.fn call.args resume
    in
    match call.prior with
    | None -> code
    | Some prior -> assemble (Some (prior.slot, code)) prior
  in
  let code =
    if List.mem entry targets then (
      calls := 1;
      compile_loop ~result:(Literal 0) (Literal 1) entry [| Input |] None)
    else
      let output = invoke entry [ Input ] in
      match take_calls () with
      | None -> Straight (finish output)
      | Some ({ slot; _ } as calls) ->
          let resume =
            if !instructions = [] && output = Register slot then (
              decr count;
              None)
            else Some (slot, Straight (finish output))
          in
          assemble resume calls
  in
  { slots = !count; code; heap = !uses_heap }

let lower checked entry =
  (* Each of at most eight recursive definitions can require one
     discovery pass and one refinement of its two-seed schedule.
     Recheck all argument bindings and the step's actual dependencies
     on the final pass, under the same expansion budget. *)
  let rec discover targets histories =
    try build checked entry targets histories with
    | Recursive id ->
        if List.length targets = max_loops then raise_notrace Too_many_loops;
        discover (id :: targets) histories
    | Single_answer (id, history) ->
        discover targets ((id, history) :: histories)
  in
  discover [] []

let[@inline always] operand registers input = function
  | Input -> input
  | Literal n -> n
  | Register i -> registers.(i)

(* The portable arena. [top] is the next free byte offset, starting after
   the scratch word, and every access masks its offset like native code. *)
type heap = { mutable top : int; words : int array; mask : int }

exception Memory_exhausted

let heap bytes = { top = 8; words = Array.make (bytes / 8) 0; mask = bytes - 8 }
let no_heap () = { top = 8; words = [||]; mask = 0 }

let rec evaluate registers heap input body =
  let get value = operand registers input value in
  for i = 0 to Array.length body.steps - 1 do
    match body.steps.(i) with
    | Allocate { dst; tag; fields } ->
        let words = Array.length fields + 1 in
        let cell = heap.top in
        if cell + (8 * words) > 8 * Array.length heap.words then
          raise_notrace Memory_exhausted;
        heap.words.(cell / 8) <- tag;
        Array.iteri
          (fun j field -> heap.words.((cell / 8) + 1 + j) <- get field)
          fields;
        heap.top <- cell + (8 * words);
        registers.(dst) <- cell
    | Load { dst; cell; index } ->
        registers.(dst) <-
          heap.words.((get cell + (8 * index)) land heap.mask / 8)
    | Repeat { dst; base; args } ->
        let n = Array.length args in
        for j = 0 to n - 1 do
          registers.(base + n + j) <- get args.(j)
        done;
        registers.(dst) <- -1
    | Split { dst; test; zero; successor } ->
        let arm = if get test = 0 then zero else successor in
        registers.(dst) <- evaluate registers heap input arm
    | Binary { dst; op; left; right } ->
        let x = get left and y = get right in
        registers.(dst) <-
          (match op with
          | Bit_and -> x land y
          | Plus -> Core.checked_add x y
          | Minus -> max 0 (x - y)
          | Difference -> x - y
          | Index_sum -> x + y
          (* On the selected path both operands are naturals. The largest
             natural has the successor 2^62, which exceeds every dividend. *)
          | Equal -> if x = y then 1 else 0
          | Less -> if x < y then 1 else 0
          | Quotient -> if y = max_int then 0 else x / (y + 1)
          | Remainder -> if y = max_int then x else x mod (y + 1)
          | Times | Bounded_product | Capped_product ->
              if x <> 0 && y > max_int / x then
                if op = Capped_product then max_int
                else raise (Core.Resource_exhausted Core.Literal)
              else x * y)
  done;
  get body.output

let rec iterate registers heap input body base width remaining =
  let #(result, remaining) =
    match body with
    (* A single split whose result is returned has no later reader
       of its destination. Dispatch directly to the chosen arm. *)
    | Straight
        {
          steps = [| Split { dst; test; zero; successor } |];
          output = Register i;
        }
      when i = dst ->
        let arm =
          if operand registers input test = 0 then zero else successor
        in
        #(evaluate registers heap input arm, remaining)
    | Straight step -> #(evaluate registers heap input step, remaining)
    | Loop _ -> execute registers heap input remaining body
  in
  if result <> -1 then #(result, remaining)
  else if remaining = 0 then #(-2, 0)
  else (
    (* The short tuples used for folds and accumulators fit a few
       register moves. Current and next state never overlap. *)
    if width <= 4 then
      for i = 0 to width - 1 do
        registers.(base + i) <- registers.(base + width + i)
      done
    else Array.blit registers (base + width) registers base width;
    iterate registers heap input body base width (remaining - 1))

and execute registers heap input fuel = function
  | Straight body -> #(evaluate registers heap input body, fuel)
  | Loop { setup; base; initial; body; resume } -> (
      let #(result, left) =
        if evaluate registers heap input setup = 0 then #(0, fuel)
        else
          let width = Array.length initial in
          for i = 0 to width - 1 do
            registers.(base + i) <- operand registers input initial.(i)
          done;
          iterate registers heap input body base width fuel
      in
      match resume with
      | Some (slot, suffix) when result >= 0 ->
          registers.(slot) <- result;
          execute registers heap input left suffix
      | _ -> #(result, left))

(* Each input starts with an empty arena. Exhausting it returns -3. *)
let interpret registers heap plan input =
  heap.top <- 8;
  match execute registers heap input reentries plan.code with
  | #(result, _) -> result
  | exception Memory_exhausted -> -3

let emit ~check_input ~arena finish plan =
  let builder = Cranelift.create ~max_words:16_384 () in
  (* Only a plan that allocates or loads takes the arena as its second
     argument, so every other plan emits the same code as before. *)
  let parameters = if plan.heap then 2 else 1 in
  let entry = Cranelift.declare builder ~parameters in
  let block, args = Cranelift.block entry ~parameters in
  let initial_failure =
    if check_input then
      Cranelift.compare block Cranelift.Unsigned_less
        (Cranelift.iconst block max_int)
        args.(0)
    else Cranelift.iconst block 0
  in
  let registers = Array.make plan.slots initial_failure in
  (* The next free arena offset, and whether a selected allocation has run
     out of arena. Both flow through every block in order. *)
  let top = ref (Cranelift.iconst block 8) in
  let memory = ref (Cranelift.iconst block 0) in
  let compile ?active block incoming body =
    let literal = Cranelift.iconst block in
    let binary = Cranelift.binary block in
    let compare = Cranelift.compare block in
    let zero = literal 0 and one = literal 1 and limit = literal max_int in

    let get = function
      | Input -> args.(0)
      | Literal n -> literal n
      | Register i -> registers.(i)
    in
    (* Until the first failure source operands are in [0,max_int]. A sum fits
     in I64. For products the high half must also be zero. Every failure
     sticks to the result, including after multiplication by zero. *)
    (* A literal divisor stays a constant, so the bridge can use the
       hardware instruction. A runtime m + 1 is at most 2^62, and on the
       selected path the dividend is a natural, as the estimated
       sequence requires. *)
    let divide exact estimated x operand value =
      match operand with
      | Literal m -> binary exact x (literal (m + 1))
      | _ -> binary estimated x (binary Cranelift.Add value one)
    in
    let failed = ref incoming and next = ref None in
    let guard flag = failed := binary Cranelift.Or !failed flag in
    let bounded n =
      guard (compare Cranelift.Unsigned_less limit n);
      n
    in
    (* Both arms of a split run branch-free. An arm allocates, stores and
       advances the top only while its path is selected. *)
    let rec run active body =
      Array.iter (step active) body.steps;
      get body.output
    and step active = function
      | Allocate { dst; tag; fields } ->
          let words = Array.length fields + 1 in
          let cell = !top in
          let after = binary Cranelift.Add cell (literal (8 * words)) in
          let over = compare Cranelift.Unsigned_less (literal arena) after in
          let hit = binary Cranelift.And active over in
          memory := binary Cranelift.Or !memory hit;
          guard hit;
          let condition =
            binary Cranelift.And active (binary Cranelift.Xor over one)
          in
          let put index word =
            Cranelift.store block ~arena:args.(1) ~condition
              (binary Cranelift.Add cell (literal (8 * index)))
              word
          in
          put 0 (literal tag);
          Array.iteri (fun j field -> put (j + 1) (get field)) fields;
          top :=
            binary Cranelift.Add cell
              (binary Cranelift.And
                 (literal (8 * words))
                 (binary Cranelift.Sub zero active));
          registers.(dst) <- cell
      | Load { dst; cell; index } ->
          registers.(dst) <-
            Cranelift.load block ~arena:args.(1)
              (binary Cranelift.Add (get cell) (literal (8 * index)))
      | Repeat { dst; args; _ } ->
          next := Some (Array.map get args);
          registers.(dst) <- literal (-1)
      | Split { dst; test; zero = base; successor } ->
          (* The case tree contains only total arithmetic. Execute
           both arms from the same incoming failure flag. Only the selected
           value and flag can reach the continuation. *)
          let is_zero = compare Cranelift.Equal (get test) zero in
          let mask = binary Cranelift.Sub zero is_zero in
          let select x y =
            binary Cranelift.Xor y
              (binary Cranelift.And mask (binary Cranelift.Xor x y))
          in
          let zero_active, successor_active =
            if plan.heap then
              ( binary Cranelift.And active is_zero,
                binary Cranelift.And active (binary Cranelift.Xor is_zero one)
              )
            else (active, active)
          in
          let incoming = !failed in
          let x = run zero_active base in
          let base_failed = !failed in
          let left = !next in
          next := None;
          failed := incoming;
          let y = run successor_active successor in
          (* Only a repeat result can reach the backedge. If one arm
           finishes, its next-state fields are dead. *)
          (match (left, !next) with
          | Some a, Some b -> next := Some (Array.map2 select a b)
          | Some _, None -> next := left
          | None, _ -> ());
          failed := select base_failed !failed;
          registers.(dst) <- select x y
      | Binary { dst; op; left; right } ->
          let x = get left and y = get right in
          registers.(dst) <-
            (match op with
            | Bit_and -> binary Cranelift.And x y
            | Index_sum -> binary Cranelift.Add x y
            | Plus -> bounded (binary Cranelift.Add x y)
            | Times ->
                let high = binary Cranelift.Unsigned_mul_high x y in
                guard (compare Cranelift.Not_equal high zero);
                bounded (binary Cranelift.Mul x y)
            | Capped_product ->
                (* Cap at the unsigned word limit. This internal distance
                   feeds only the unsigned comparison and subtraction in
                   Minus. Every valid starting argument is below the cap. *)
                let low = binary Cranelift.Mul x y in
                let high = binary Cranelift.Unsigned_mul_high x y in
                let wide = compare Cranelift.Not_equal high zero in
                binary Cranelift.Or low (binary Cranelift.Sub zero wide)
            | Bounded_product -> binary Cranelift.Mul x y
            (* Naturals are below 2^62, so unsigned order is their order. *)
            | Equal -> compare Cranelift.Equal x y
            | Less -> compare Cranelift.Unsigned_less x y
            | Quotient ->
                divide Cranelift.Unsigned_div Cranelift.Natural_div x right y
            | Remainder ->
                divide Cranelift.Unsigned_rem Cranelift.Natural_rem x right y
            | Difference ->
                (* An untaken successor may wrap. Its split discards the result. *)
                binary Cranelift.Sub x y
            | Minus ->
                let borrow = compare Cranelift.Unsigned_less x y in
                binary Cranelift.And (binary Cranelift.Sub x y)
                  (binary Cranelift.Sub borrow one))
    in
    let active = match active with Some bit -> bit | None -> one in
    let result = run active body in
    (result, !failed, !next, get)
  in
  let ends_in_repeat body =
    let n = Array.length body.steps in
    n > 0
    &&
    match (body.steps.(n - 1), body.output) with
    | Repeat { dst; _ }, Register i -> dst = i
    | _ -> false
  in
  (* A memory failure also sets [failed], so it turns -1 into -3. *)
  let finish_result block result failed =
    let mask =
      Cranelift.binary block Cranelift.Sub (Cranelift.iconst block 0) failed
    in
    let value = Cranelift.binary block Cranelift.Or result mask in
    let value =
      if plan.heap then
        Cranelift.binary block Cranelift.Sub value
          (Cranelift.binary block Cranelift.Add !memory !memory)
      else value
    in
    Cranelift.return block value
  in
  (* Emit the entire prefix up to its final block. When nested, this
     block decides whether to take the enclosing loop's backedge. *)
  let rec emit_code block incoming fuel = function
    | Straight body -> Some (block, incoming, fuel, body)
    | Loop { setup; base; initial; body; resume } -> (
        let active, invalid, _, get = compile block incoming setup in
        let width = Array.length initial in
        (* The arena top is loop state after the fuel. *)
        let extra = if plan.heap then 1 else 0 in
        let header, state =
          Cranelift.block entry ~parameters:(width + 1 + extra)
        in
        let with_fuel fuel args =
          Array.init
            (width + 1 + extra)
            (fun i ->
              if i = 0 then fuel
              else if i <= extra then !top
              else args.(i - 1 - extra))
        in
        let fuel =
          match fuel with
          | None -> Cranelift.iconst block reentries
          | Some remaining -> remaining
        in
        Cranelift.jump block header (with_fuel fuel (Array.map get initial));
        Array.blit state (1 + extra) registers base width;
        if plan.heap then top := state.(1);
        let start = header in
        let header, invalid, left, body =
          match body with
          | Straight step -> (header, invalid, state.(0), step)
          | Loop _ -> (
              match emit_code header invalid (Some state.(0)) body with
              | Some (guard, flag, Some left, step) -> (guard, flag, left, step)
              | _ ->
                  Scalar.unsupported
                    "expected a continuation after a nested loop")
        in
        let again, _ = Cranelift.block entry ~parameters:0 in
        let done_block, _ = Cranelift.block entry ~parameters:0 in
        let zero = Cranelift.iconst header 0 in
        (* Only the selected arm may repeat or report an arithmetic error.
           Prefix errors and invalid object arguments always survive. *)
        let guarded = setup.output <> Literal 1 in
        let value = function
          | Input -> args.(0)
          | Literal n -> Cranelift.iconst header n
          | Register i -> registers.(i)
        in
        let select bit =
          if guarded then Cranelift.binary header Cranelift.And active bit
          else bit
        in
        let result, failed, repeat, next =
          match (body.steps, body.output) with
          | ( [|
                Split { test; zero = { steps = [||]; output }; successor; dst };
              |],
              Register i )
            when i = dst && ends_in_repeat successor ->
              (* A single test decides whether the loop returns its base
               operand or repeats. Keep that bit for the backedge rather
               than rebuilding it from a masked result. The untaken step
               cannot contribute an overflow, but setup failures persist. *)
              (* Only a repeating iteration of a selected loop runs the
                 successor, so only then may it allocate. *)
              let running =
                let repeats =
                  Cranelift.compare header Cranelift.Not_equal (value test) zero
                in
                if guarded then
                  Cranelift.binary header Cranelift.And active repeats
                else repeats
              in
              let _, overflow, next, get =
                compile ~active:running header zero successor
              in
              let repeat =
                select
                  (Cranelift.compare header Cranelift.Not_equal (get test) zero)
              in
              let binary = Cranelift.binary header in
              let failed =
                binary Cranelift.Or invalid
                  (binary Cranelift.And repeat overflow)
              in
              let result =
                binary Cranelift.Or (get output)
                  (binary Cranelift.Sub zero repeat)
              in
              (result, failed, repeat, next)
          | _ ->
              let result, failed, next, _ =
                compile
                  ?active:(if guarded then Some active else None)
                  header
                  (if guarded then zero else invalid)
                  body
              in
              let failed =
                if guarded then
                  Cranelift.binary header Cranelift.Or invalid (select failed)
                else failed
              in
              let repeat =
                select
                  (Cranelift.compare header Cranelift.Equal result
                     (Cranelift.iconst header (-1)))
              in
              (result, failed, repeat, next)
        in
        let valid = Cranelift.compare header Cranelift.Equal failed zero in
        let keep = Cranelift.binary header Cranelift.And repeat valid in
        let available =
          Cranelift.compare header Cranelift.Not_equal left zero
        in
        let more = Cranelift.binary header Cranelift.And keep available in
        Cranelift.branch header more ~yes:again ~no:done_block;
        let fuel =
          Cranelift.binary again Cranelift.Sub left (Cranelift.iconst again 1)
        in
        let next =
          match next with
          | Some values -> values
          | None -> Scalar.unsupported "expected a natural tail call"
        in
        Cranelift.jump again start (with_fuel fuel next);
        (* A request for one more step at zero fuel maps -1 to -2.
         Invalid inputs and arithmetic failures always take priority. *)
        let stop block =
          finish_result block
            (Cranelift.binary block Cranelift.Sub result repeat)
            failed
        in
        match resume with
        | None ->
            stop done_block;
            None
        | Some (slot, suffix) ->
            (* The loop can exit on failure, exhaustion or a value. Only a
             value can enter the suffix, even if it ignores its input. *)
            let error, _ = Cranelift.block entry ~parameters:0 in
            let success, _ = Cranelift.block entry ~parameters:0 in
            let abort =
              Cranelift.binary done_block Cranelift.Or failed repeat
            in
            Cranelift.branch done_block abort ~yes:error ~no:success;
            stop error;
            registers.(slot) <-
              (if guarded then
                 Cranelift.binary success Cranelift.And result
                   (Cranelift.binary success Cranelift.Sub zero active)
               else result);
            emit_code success zero (Some left) suffix)
  in
  (match emit_code block initial_failure None plan.code with
  | None -> ()
  | Some (block, incoming, _, body) ->
      let result, failed, _, _ = compile block incoming body in
      finish_result block result failed);
  finish builder ~entry

type kind = Natural | Boolean

(* A Nat → Bool entry returns the Boolean word, 0 or 1. *)
let entry_result checked ~entry =
  match Scalar.definition checked entry with
  | Core.Pi (binder, Core.Def domain, Core.Def result), _
    when Scalar.explicit binder ->
      ignore (Scalar.natural_layout checked domain);
      if result = domain then Natural
      else if is_boolean checked result then Boolean
      else
        Scalar.unsupported "expected an explicit Nat → Nat or Nat → Bool entry"
  | _ -> Scalar.unsupported "expected an explicit Nat → Nat or Nat → Bool entry"

exception Front_end of Scalar.error

let with_plan ?front_end checked ~entry use =
  let plan () =
    match front_end with
    | None -> lower checked entry
    | Some lower -> (
        match lower checked ~entry with
        | Ok plan -> plan
        | Error error -> raise_notrace (Front_end error))
  in
  try use (plan ()) with
  | Front_end error -> Error error
  | Scalar.Refused (Scalar.Unsupported reason) ->
      Error (Scalar.Unsupported_entry reason)
  | Scalar.Refused Scalar.Resource_limit -> Error Scalar.visit_limit
  | Too_many_loops ->
      Error (Scalar.Limit "expected at most 8 recursive helper calls")
  | Too_many reason -> Error (Scalar.Limit reason)
  | Core.Resource_exhausted Core.Literal -> Error Scalar.out_of_range
  | Cranelift.Error reason -> Error (Scalar.Backend_error reason)

let kind checked ~entry =
  try Ok (entry_result checked ~entry) with
  | Scalar.Refused (Scalar.Unsupported reason) ->
      Error (Scalar.Unsupported_entry reason)
  | Scalar.Refused Scalar.Resource_limit -> Error Scalar.visit_limit

let prepare ?front_end ?(native = true) ?(arena = default_arena) checked ~entry
    =
  if not (valid_arena arena) then
    Error (Scalar.Limit "expected a power-of-two arena from 16 bytes to 1 GiB")
  else
    with_plan ?front_end checked ~entry (fun plan ->
        let map builder ~entry =
          if plan.heap then
            Option.map
              (fun code -> Native_arena (code, arena))
              (Cranelift.arena_unary builder ~entry ~bytes:arena)
          else
            Option.map
              (fun code -> Native code)
              (Cranelift.unary builder ~entry)
        in
        match
          if native then emit ~check_input:false ~arena map plan else None
        with
        | None -> Ok (Portable (plan, arena))
        | Some code -> Ok code)

let artifact plain arena_finish message ?front_end ?(arena = default_arena)
    ~max_bytes checked ~entry =
  if not (valid_arena arena) then
    Error (Scalar.Limit "expected a power-of-two arena from 16 bytes to 1 GiB")
  else
    with_plan ?front_end checked ~entry (fun plan ->
        let finish builder ~entry =
          if plan.heap then arena_finish builder ~entry ~bytes:arena
          else plain builder ~entry
        in
        let bytes = emit ~check_input:true ~arena finish plan in
        if String.length bytes > max_bytes then Error (Scalar.Limit message)
        else Ok bytes)

let object_code =
  artifact Cranelift.unary_object Cranelift.arena_object
    "native object byte budget exhausted"

let dump =
  artifact Cranelift.unary_dump Cranelift.arena_dump
    "CLIF dump byte budget exhausted"

let uses_arena ?front_end checked ~entry =
  with_plan ?front_end checked ~entry (fun plan -> Ok plan.heap)

let arena_buffer bytes =
  Bigarray.Array1.create Bigarray.char Bigarray.c_layout bytes

(* -2 is the step budget, -3 the arena and -4 a refused arena call. *)
let outcome result =
  if result = -2 then Error exhausted
  else if result = -3 then Error arena_exhausted
  else if result = -4 then Error (Scalar.Backend_error "arena call refused")
  else if result < 0 then Error Scalar.out_of_range
  else Ok result

let call program input =
  if input < 0 then
    Error (Scalar.Unsupported_entry "expected a natural argument")
  else
    try
      outcome
        (match program with
        | Portable (plan, bytes) ->
            let heap = if plan.heap then heap bytes else no_heap () in
            interpret (Array.make plan.slots 0) heap plan input
        | Native code -> Cranelift.invoke_unary code input
        | Native_arena (code, bytes) ->
            Cranelift.invoke_arena code input (arena_buffer bytes))
    with Core.Resource_exhausted Core.Literal -> Error Scalar.out_of_range

exception Failed of Scalar.error

(* Keep the input array intact on failure. Portable instructions write
   every register they read on the selected path before returning, so one
   scratch array and one arena suffice for the entire batch. *)
let batch program inputs =
  let count = Array.length inputs in
  if count = 0 || count > 4096 then
    Error (Scalar.Limit "expected 1 to 4096 natural inputs")
  else if Array.exists (fun n -> n < 0) inputs then
    Error (Scalar.Unsupported_entry "expected a natural argument")
  else
    try
      let output = Array.make count 0 in
      let record i result =
        match outcome result with
        | Ok value -> output.(i) <- value
        | Error error -> raise_notrace (Failed error)
      in
      (match program with
      | Native code ->
          for i = 0 to count - 1 do
            record i (Cranelift.invoke_unary code inputs.(i))
          done
      | Native_arena (code, bytes) ->
          let buffer = arena_buffer bytes in
          for i = 0 to count - 1 do
            record i (Cranelift.invoke_arena code inputs.(i) buffer)
          done
      | Portable (plan, bytes) ->
          let registers = Array.make plan.slots 0 in
          let heap = if plan.heap then heap bytes else no_heap () in
          for i = 0 to count - 1 do
            record i (interpret registers heap plan inputs.(i))
          done);
      Ok output
    with
    | Failed error -> Error error
    | Core.Resource_exhausted Core.Literal -> Error Scalar.out_of_range

let code_size = function
  | Native code | Native_arena (code, _) -> Cranelift.code_size code
  | Portable _ -> 0
