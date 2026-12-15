type refusal = Unsupported of string | Resource_limit

exception Refused of refusal

let unsupported message = raise_notrace (Refused (Unsupported message))

let definition checked id =
  if id < Check.Hir.first_definition || id >= Check.Hir.global_count checked
  then unsupported "global outside the checked HIR";
  Check.Hir.definition checked id

let earlier ~owner id =
  if id >= owner then unsupported "reference must precede its caller"

type kind = Bool_result | Nat_result

type error =
  | Unsupported_entry of string
  | Limit of string
  | Backend_error of string

let kind checked ~entry =
  let first = Check.Hir.first_definition in
  let stop = Check.Hir.global_count checked in
  if entry < first || entry >= stop then
    Error (Unsupported_entry "entry is outside the checked HIR")
  else
    match Check.Hir.definition checked entry with
    | Term.Def datatype, Term.Function _
      when datatype >= first && datatype < stop -> (
        match Check.Hir.global_name checked datatype with
        | "Agda.Builtin.Bool.Bool" -> Ok Bool_result
        | "Agda.Builtin.Nat.Nat" -> Ok Nat_result
        | _ -> Error (Unsupported_entry "entry must return builtin Bool or Nat")
        )
    | _ ->
        Error
          (Unsupported_entry
             "entry must be a zero-argument Bool or Nat definition")

let visit_limit = Limit "native lowering visit budget exhausted"

let out_of_range =
  Unsupported_entry "natural intermediate exceeds the native representation"

type arithmetic = Plus | Minus | Times

module type Code = sig @@ portable
  type t
  type value

  val literal : t -> int -> value
  val binary : t -> arithmetic -> magnitude:int -> value -> value -> value
  val branch : t -> value -> yes:(unit -> value) -> no:(unit -> value) -> value
end

type natural = { datatype : int; zero : int; suc : int }
type boolean = { datatype : int; false_ : int; true_ : int }

let boolean_layout checked datatype =
  let constructor id ordinal name =
    match definition checked id with
    | Term.Def result, Term.Constructor info ->
        result = datatype && info.datatype = datatype && info.ordinal = ordinal
        && info.parameters = 0 && info.fields = 0
        && String.equal (Check.Hir.global_name checked id) name
    | _ -> false
  in
  match definition checked datatype with
  | _, Term.Datatype info
    when info.defined && (not info.record) && info.parameters = 0
         && info.indices = 0
         && String.equal
              (Check.Hir.global_name checked datatype)
              "Agda.Builtin.Bool.Bool" -> (
      match info.constructors with
      | [| false_; true_ |]
        when constructor false_ 0 "Agda.Builtin.Bool.false"
             && constructor true_ 1 "Agda.Builtin.Bool.true" ->
          if Check.Hir.rewrites_boolean checked ~false_ ~true_ then
            unsupported "Boolean constructors have active rewrite rules";
          { datatype; false_; true_ }
      | _ -> unsupported "Boolean constructor representation")
  | _ -> unsupported "entry must return the checked builtin Boolean type"

let explicit (binder : Term.binder) =
  binder.visibility = Term.Explicit && not (binder.irrelevant || binder.erased)

let rec selector_type datatype arity = function
  | Term.Pi (binder, Term.Def domain, codomain)
    when arity > 0 && domain = datatype && explicit binder ->
      selector_type datatype (arity - 1) codomain
  | Term.Def result -> arity = 0 && result = datatype
  | _ -> false

let reject_rewrites checked id =
  if Check.Hir.rewrites checked id then
    unsupported "natural definition has active rewrite rules"

let natural_layout checked datatype =
  let constructor id ordinal fields name =
    match definition checked id with
    | type_, Term.Constructor info -> (
        info.datatype = datatype && info.ordinal = ordinal
        && info.parameters = 0 && info.fields = fields
        && String.equal (Check.Hir.global_name checked id) name
        &&
        match type_ with
        | Term.Def result -> fields = 0 && result = datatype
        | Term.Pi (binder, Term.Def domain, Term.Def result) ->
            fields = 1 && domain = datatype && result = datatype
            && explicit binder
        | _ -> false)
    | _ -> false
  in
  match definition checked datatype with
  | _, Term.Datatype info
    when info.defined && (not info.record) && info.parameters = 0
         && info.indices = 0
         && String.equal
              (Check.Hir.global_name checked datatype)
              "Agda.Builtin.Nat.Nat" -> (
      match info.constructors with
      | [| zero; suc |]
        when constructor zero 0 0 "Agda.Builtin.Nat.zero"
             && constructor suc 1 1 "Agda.Builtin.Nat.suc" ->
          reject_rewrites checked zero;
          reject_rewrites checked suc;
          { datatype; zero; suc }
      | _ -> unsupported "natural constructor representation")
  | _ -> unsupported "entry must return the checked builtin natural type"

let arithmetic checked datatype id =
  match definition checked id with
  | ( Term.Pi
        ( left,
          Term.Def domain,
          Term.Pi (right, Term.Def argument, Term.Def result) ),
      Term.Function { tree = Some _; constant = None; builtin = Some builtin } )
    when domain = datatype && argument = datatype && result = datatype
         && explicit left && explicit right -> (
      reject_rewrites checked id;
      match builtin with
      | Term.Nat_plus -> Plus
      | Term.Nat_minus -> Minus
      | Term.Nat_times -> Times
      | _ -> unsupported "unsupported natural builtin")
  | _ -> unsupported "expected a checked natural arithmetic builtin"

let natural_function checked ~datatype ~arity id =
  match definition checked id with
  | ( signature,
      Term.Function { tree = Some tree; constant = None; builtin = None } )
    when arity > 0 && arity <= 64 && selector_type datatype arity signature ->
      reject_rewrites checked id;
      tree
  | _ -> unsupported "expected a saturated explicit natural function"

let natural_body checked id =
  match definition checked id with
  | ( Term.Def datatype,
      Term.Function
        { tree = Some (Term.Body body); constant = None; builtin = None } ) ->
      reject_rewrites checked id;
      (datatype, body)
  | _ -> unsupported "expected a closed natural definition"

module Make (Code : Code) = struct
  type 'a traversal = {
    checked : Check.t;
    layout : 'a;
    code : Code.t;
    mutable remaining : int;
  }

  let spend state =
    if state.remaining = 0 then raise_notrace (Refused Resource_limit);
    state.remaining <- state.remaining - 1

  type inputs = #{
    arity : int;
    first : Code.value or_null;
    second : Code.value or_null;
  }

  let closed () = #{ arity = 0; first = Null; second = Null }

  let argument inputs slot =
    match if slot = 0 then inputs.#first else inputs.#second with
    | This value -> value
    | Null -> unsupported "Boolean operand is missing"

  (* Terms address bindings from the newest. Case-tree split slots are in
   introduction order, as are the two operands in [inputs]. *)
  let rec emit state owner inputs term =
    spend state;
    match term with
    | Term.Var index when index >= 0 && index < inputs.#arity ->
        argument inputs (inputs.#arity - 1 - index)
    | Term.Con constructor ->
        if constructor = state.layout.false_ then Code.literal state.code 0
        else if constructor = state.layout.true_ then Code.literal state.code 1
        else unsupported "constructor outside the checked Boolean type"
    | Term.Def id when inputs.#arity = 0 -> (
        earlier ~owner id;
        match definition state.checked id with
        | ( Term.Def datatype,
            Term.Function
              { tree = Some (Term.Body term); constant = None; builtin = None }
          )
          when datatype = state.layout.datatype ->
            emit state id (closed ()) term
        | _ -> unsupported "expected a closed Boolean definition")
    | Term.App (Term.Def id, operand) ->
        earlier ~owner id;
        let first = emit state owner inputs operand in
        selector state id #{ arity = 1; first = This first; second = Null }
    | Term.App (Term.App (Term.Def id, left), right) ->
        earlier ~owner id;
        spend state;
        let first = emit state owner inputs left in
        let second = emit state owner inputs right in
        selector state id
          #{ arity = 2; first = This first; second = This second }
    | _ -> unsupported "unsupported Boolean expression"

  and selector state id inputs =
    match definition state.checked id with
    | ( signature,
        Term.Function { tree = Some tree; constant = None; builtin = None } )
      when selector_type state.layout.datatype inputs.#arity signature ->
        emit_tree state id inputs 0 true tree
    | _ -> unsupported "expected a saturated explicit Boolean selector"

  and emit_tree state owner inputs bound first_split = function
    | Term.Bind tree when bound < inputs.#arity ->
        emit_tree state owner inputs (bound + 1) first_split tree
    | Term.Body term when bound = inputs.#arity -> emit state owner inputs term
    | Term.Split
        {
          slot;
          data;
          branches = [: Some (0, no); Some (0, yes) :];
          index_refinements = None;
        }
      when slot >= 0 && slot < bound && data = state.layout.datatype ->
        (* The application pays for its first split. Every additional split on
         either branch spends another visit. *)
        if not first_split then spend state;
        let input = argument inputs slot in
        Code.branch state.code input
          ~yes:(fun () -> emit_tree state owner inputs bound false yes)
          ~no:(fun () -> emit_tree state owner inputs bound false no)
    | _ ->
        unsupported "Boolean selector requires an exhaustive Boolean case tree"

  let boolean code checked ~entry =
    match definition checked entry with
    | ( Term.Def datatype,
        Term.Function
          { tree = Some (Term.Body term); constant = None; builtin = None } ) ->
        let layout = boolean_layout checked datatype in
        emit { checked; layout; code; remaining = 256 } entry (closed ()) term
    | _ -> unsupported "entry must be a represented zero-argument definition"

  let boolean_function code checked ~entry argument =
    match definition checked entry with
    | Term.Pi (_, Term.Def datatype, Term.Def result), _ when datatype = result
      ->
        let layout = boolean_layout checked datatype in
        selector
          { checked; layout; code; remaining = 256 }
          entry
          #{ arity = 1; first = This argument; second = Null }
    | _ -> unsupported "expected an explicit Bool to Bool definition"

  type natural_value = #{ code : Code.value; magnitude : int }

  let literal block magnitude =
    #{ code = Code.literal block magnitude; magnitude }

  let unsupported_value reason =
    (* The pinned raise primitive returns a value layout. Raise before forming
     the unboxed product. *)
    let code = unsupported reason in
    #{ code; magnitude = 0 }

  let emit_binary block operation left right =
    if operation = Minus && left.#magnitude < right.#magnitude then
      literal block 0
    else
      let magnitude =
        match operation with
        | Plus -> Term.checked_add left.#magnitude right.#magnitude
        | Times -> Term.checked_mul left.#magnitude right.#magnitude
        | Minus -> left.#magnitude - right.#magnitude
      in
      #{
         code = Code.binary block operation ~magnitude left.#code right.#code;
         magnitude;
       }

  let[@inline always] emit_nat_step (descend @ local) state owner term =
    spend state;
    match term with
    | Term.Lit (Term.Nat number) when number >= 0 -> literal state.code number
    | Term.Con id when id = state.layout.zero -> literal state.code 0
    | Term.App (Term.Con id, operand) when id = state.layout.suc ->
        let value = descend state owner operand in
        emit_binary state.code Plus value (literal state.code 1)
    | Term.Def id -> (
        earlier ~owner id;
        match definition state.checked id with
        | ( Term.Def datatype,
            Term.Function
              { tree = Some (Term.Body term); constant = None; builtin = None }
          )
          when datatype = state.layout.datatype ->
            descend state id term
        | _ -> unsupported_value "expected a closed natural definition")
    | Term.App (Term.App (Term.Def id, left), right) ->
        earlier ~owner id;
        spend state;
        let operation = arithmetic state.checked state.layout.datatype id in
        let left = descend state owner left in
        let right = descend state owner right in
        emit_binary state.code operation left right
    | _ -> unsupported_value "unsupported natural expression"

  let rec emit_nat state owner term = emit_nat_step emit_nat state owner term

  let natural code checked ~entry =
    match definition checked entry with
    | ( Term.Def datatype,
        Term.Function
          { tree = Some (Term.Body term); constant = None; builtin = None } ) ->
        let layout = natural_layout checked datatype in
        (emit_nat { checked; layout; code; remaining = 256 } entry term).#code
    | _ -> unsupported "entry must be a represented zero-argument definition"

  (* Check the entire reachable first-order program, including both arms of
     each case, before specializing a call. A self edge stays finite in this
     representation. All other references must point to earlier definitions. *)
  module Natural = struct
    type expression =
      | Literal of int
      | Variable of int
      | Successor of expression
      | Arithmetic of arithmetic * expression * expression
      | Call of target * expression list

    and target = Self | Earlier of tree

    and tree =
      | Return of expression
      | Bind of tree
      | Alias of int * tree
      | Split of int * tree * tree

    let charge remaining n =
      if !remaining < n then raise_notrace (Refused Resource_limit);
      remaining := !remaining - n

    let admit checked entry =
      let datatype, body = natural_body checked entry in
      let layout = natural_layout checked datatype in
      let remaining = ref 256 in
      let rec term owner size expr =
        charge remaining 1;
        match expr with
        | Term.Lit (Term.Nat n) when n >= 0 -> Literal n
        | Term.Con id when id = layout.zero -> Literal 0
        | Term.App (Term.Con id, arg) when id = layout.suc ->
            Successor (term owner size arg)
        | Term.Var index when index >= 0 && index < size -> Variable index
        | Term.Def id ->
            earlier ~owner id;
            let result, body = natural_body checked id in
            if result <> datatype then
              unsupported "expected a natural definition";
            term id 0 body
        | Term.App (head, arg) -> application owner size head [ arg ] 1
        | _ -> unsupported "unsupported natural expression"
      and application owner size head args arity =
        match head with
        | Term.App (head, arg) when arity < 64 ->
            charge remaining 1;
            application owner size head (arg :: args) (arity + 1)
        | Term.Def id -> (
            if id <> owner then earlier ~owner id;
            match (definition checked id, args) with
            | (_, Term.Function { builtin = Some _; _ }), [ x; y ] ->
                let op = arithmetic checked datatype id in
                Arithmetic (op, term owner size x, term owner size y)
            | _ ->
                let tree = natural_function checked ~datatype ~arity id in
                let target =
                  if id = owner then Self else Earlier (branch id 0 arity tree)
                in
                Call (target, List.map (term owner size) args))
        | _ ->
            unsupported
              "expected a first-order natural call with at most 64 arguments"
      (* Slots count from the oldest binding. Variables count from the newest.
       A successor introduces its predecessor before more arguments arrive. *)
      and branch owner size pending tree =
        charge remaining 1;
        match tree with
        | Term.Body body when pending = 0 -> Return (term owner size body)
        | Term.Bind rest when pending > 0 ->
            Bind (branch owner (size + 1) (pending - 1) rest)
        | Term.Bound (Term.Var i, rest) when i >= 0 && i < size ->
            Alias (i, branch owner (size + 1) pending rest)
        | Term.Split
            {
              slot;
              data;
              branches = [: Some (0, zero); Some (1, suc) :];
              index_refinements = None;
            }
          when data = datatype && slot >= 0 && slot < size ->
            Split
              ( size - 1 - slot,
                branch owner size pending zero,
                branch owner (size + 1) pending suc )
        | _ ->
            unsupported
              "expected a saturated natural function with exhaustive \
               constructor splits"
      in
      term entry 0 body

    type value = { operand : natural_value }

    external box : int64_u -> (int64[@local_opt]) @@ portable = "%box_int64"
    external unbox : (int64[@local_opt]) -> int64_u @@ portable = "%unbox_int64"

    type frame = {
      body : tree;
      parameters : value array;
      code : Code.t;
      descent : int64_u;
    }

    (* One measure must work for the entire chain. Bit zero tracks the
       declared lexicographic order, which already covers a decreasing first
       parameter. Each remaining bit tracks strict descent of that parameter
       alone. Saturated calls have at most 64 parameters. *)
    let[@zero_alloc] surviving_measures frame next =
      if Array.length next <> Array.length frame.parameters then
        unsupported "recursive natural call changed arity";
      let rec scan i order smaller =
        if i = Array.length next then
          let measures =
            if order < 0 then Int64.logor 1L (box smaller) else box smaller
          in
          unbox (Int64.logand (box frame.descent) measures)
        else
          let previous = frame.parameters.(i).operand.#magnitude in
          let change = Int.compare next.(i).operand.#magnitude previous in
          let smaller =
            if change < 0 then
              unbox (Int64.logor (box smaller) (Int64.shift_left 1L i))
            else smaller
          in
          scan (i + 1) (if order = 0 then change else order) smaller
      in
      let remaining = scan 0 0 #0L in
      if box remaining = 0L then
        unsupported "recursive natural arguments must decrease";
      remaining

    (* The backend binds operand slots for one closed invocation. Each slot
     retains its input's checked magnitude throughout specialization. *)
    let lower ~call (code : Code.t) checked ~entry =
      let expression = admit checked entry in
      let remaining = ref 256 in
      let rec term frame env expr : natural_value =
        charge remaining 1;
        match expr with
        | Literal n -> literal frame.code n
        | Variable i -> (List.nth env i).operand
        | Successor arg ->
            let operand = term frame env arg in
            emit_binary frame.code Plus operand (literal frame.code 1)
        | Arithmetic (op, x, y) ->
            charge remaining 1;
            let left = term frame env x in
            let right = term frame env y in
            emit_binary frame.code op left right
        | Call (target, args) ->
            let arity = List.length args in
            charge remaining (arity - 1);
            let inputs =
              Array.of_list
                (List.map (fun arg -> { operand = term frame env arg }) args)
            in
            let #(body, descent) =
              match target with
              | Earlier body -> #(body, unbox Int64.minus_one)
              | Self -> #(frame.body, surviving_measures frame inputs)
            in
            let operands = Array.map (fun arg -> arg.operand.#code) inputs in
            call frame.code operands (fun code slots ->
                let parameters =
                  Array.mapi
                    (fun i input ->
                      { operand = #{ input.operand with code = slots.(i) } })
                    inputs
                in
                branch { body; parameters; code; descent } [] 0 body)
      and branch frame env next tree : natural_value =
        charge remaining 1;
        match tree with
        | Return body -> term frame env body
        | Bind rest ->
            branch frame (frame.parameters.(next) :: env) (next + 1) rest
        | Alias (i, rest) -> branch frame (List.nth env i :: env) next rest
        | Split (i, zero, suc) ->
            let n = (List.nth env i).operand in
            if n.#magnitude = 0 then branch frame env next zero
            else
              let operand =
                emit_binary frame.code Minus n (literal frame.code 1)
              in
              branch frame ({ operand } :: env) next suc
      in
      (term
         {
           body = Return expression;
           parameters = [||];
           code;
           descent = unbox Int64.minus_one;
         }
         [] expression)
        .#code
  end

  let natural_with_calls = Natural.lower

  type saved_operand = {
    mutable id : int;
    mutable cost : int;
    mutable magnitude : int;
    mutable emitted : Code.value or_null;
  }

  let natural_branches state entry no yes =
    let last = stack_ { id = -1; cost = 0; magnitude = 0; emitted = Null } in
    let rec operand state owner term =
      match term with
      | Term.Def id -> (
          match last.emitted with
          | This code when id = last.id && id < owner ->
              if last.cost > state.remaining then
                raise_notrace (Refused Resource_limit);
              state.remaining <- state.remaining - last.cost;
              #{ code; magnitude = last.magnitude }
          | _ ->
              (* Expand the whole closed definition with the ordinary traversal.
                 Its aliases are private to this miss. *)
              let before = state.remaining in
              let value = emit_nat state owner term in
              last.id <- id;
              last.cost <- before - state.remaining;
              last.magnitude <- value.#magnitude;
              last.emitted <- This value.#code;
              value)
      | _ -> emit_nat_step operand state owner term
    in
    let first = operand state entry no in
    let second = operand state entry yes in
    ((Nat_result, first.#code), (Nat_result, second.#code))

  (* A closed two-equation type family acts as the result descriptor. Follow
     the actual checked index in both the family and the value's case tree. *)
  let indexed_function code checked ~entry =
    let split datatype = function
      | Term.Bind
          (Term.Split
            {
              slot = 0;
              data;
              branches = [: Some (0, Term.Body no); Some (0, Term.Body yes) :];
              _;
            })
        when data = datatype ->
          (no, yes)
      | _ -> unsupported "expected an exhaustive split on the Boolean index"
    in
    match definition checked entry with
    | ( Term.Pi (binder, Term.Def datatype, codomain),
        Term.Function { tree = Some tree; constant = None; builtin = None } )
      when explicit binder -> (
        let layout = boolean_layout checked datatype in
        let types =
          match codomain with
          | Term.Def _ -> (codomain, codomain)
          | Term.App (Term.Def family, Term.Var 0) -> (
              earlier ~owner:entry family;
              match definition checked family with
              | ( Term.Pi (b, Term.Def domain, Term.Sort (Term.Universe _)),
                  Term.Function
                    { tree = Some tree; constant = None; builtin = None } )
                when explicit b && domain = datatype ->
                  split datatype tree
              | _ -> unsupported "unsupported Boolean-indexed result family")
          | _ ->
              unsupported "expected a scalar or Boolean-indexed result family"
        in
        let no, yes =
          match tree with
          | Term.Bind (Term.Body body) -> (body, body)
          | _ -> split datatype tree
        in
        let arm remaining index type_ body =
          match type_ with
          | Term.Def id when id = datatype ->
              let state = { checked; layout; code; remaining } in
              let value =
                emit state entry
                  #{
                     arity = 1;
                     first = This (Code.literal code index);
                     second = Null;
                   }
                  body
              in
              ((Bool_result, value), state.remaining)
          | Term.Def id ->
              let state =
                { checked; layout = natural_layout checked id; code; remaining }
              in
              let value = (emit_nat state entry body).#code in
              ((Nat_result, value), state.remaining)
          | _ -> unsupported "expected a builtin scalar result at each index"
        in
        let budget = 256 in
        match types with
        | Term.Def a, Term.Def b when a = b && a <> datatype -> (
            let state =
              {
                checked;
                layout = natural_layout checked a;
                code;
                remaining = budget;
              }
            in
            match (tree, codomain) with
            | Term.Bind (Term.Body _), Term.Def _ ->
                let first = (Nat_result, (emit_nat state entry no).#code) in
                if budget - state.remaining > state.remaining then
                  raise_notrace (Refused Resource_limit);
                (first, first)
            | _ -> natural_branches state entry no yes)
        | _ ->
            let first, remaining = arm budget 0 (fst types) no in
            let second, _ = arm remaining 1 (snd types) yes in
            (first, second))
    | _ -> unsupported "expected a function with one explicit Boolean index"
end
