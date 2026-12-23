module Hir = Check.Hir
module Program = Natural_program

type refusal = Layouts.refusal = Unsupported of string | Resource_limit

exception Refused = Layouts.Refused

type arithmetic = Layouts.arithmetic = Plus | Minus | Times
type natural = Layouts.natural = { datatype : int; zero : int; suc : int }
type boolean = Layouts.boolean = { datatype : int; false_ : int; true_ : int }

let definition, earlier, unsupported, explicit =
  Layouts.(definition, earlier, unsupported, explicit)

let natural_layout, boolean_layout = Layouts.(natural_layout, boolean_layout)

type kind = Bool_result | Nat_result

type error =
  | Unsupported_entry of string
  | Limit of string
  | Backend_error of string

let kind checked ~entry =
  let first = Hir.first_definition in
  let stop = Hir.global_count checked in
  if entry < first || entry >= stop then
    Error (Unsupported_entry "entry is outside the checked HIR")
  else
    match Hir.definition checked entry with
    | Term.Def datatype, Term.Function _
      when datatype >= first && datatype < stop -> (
        match Hir.global_name checked datatype with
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

module type Code = sig @@ portable
  type t
  type value

  val literal : t -> int -> value
  val binary : t -> arithmetic -> magnitude:int -> value -> value -> value
  val branch : t -> value -> yes:(unit -> value) -> no:(unit -> value) -> value
end

let visit_budget = 256
let exhausted () = raise_notrace (Refused Resource_limit)

module Make (Code : Code) = struct
  type 'a traversal = {
    checked : Check.t;
    layout : 'a;
    code : Code.t;
    mutable remaining : int;
  }

  let start code checked layout =
    { checked; layout; code; remaining = visit_budget }

  let spend state =
    if state.remaining = 0 then exhausted ();
    state.remaining <- state.remaining - 1

  (* {1 Booleans} *)

  type inputs = #{
    arity : int;
    first : Code.value or_null;
    second : Code.value or_null;
  }

  let no_inputs () = #{ arity = 0; first = Null; second = Null }
  let one_input value = #{ arity = 1; first = This value; second = Null }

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
        match Layouts.closed_body state.checked id with
        | Some (datatype, body) when datatype = state.layout.datatype ->
            emit state id (no_inputs ()) body
        | _ -> unsupported "expected a closed Boolean definition")
    | Term.App (Term.Def id, operand) ->
        earlier ~owner id;
        let first = emit state owner inputs operand in
        selector state id (one_input first)
    | Term.App (Term.App (Term.Def id, left), right) ->
        earlier ~owner id;
        spend state;
        let first = emit state owner inputs left in
        let second = emit state owner inputs right in
        selector state id
          #{ arity = 2; first = This first; second = This second }
    | _ -> unsupported "unsupported Boolean expression"

  and selector state id inputs =
    match Layouts.defined_function state.checked id with
    | Some (signature, tree)
      when Layouts.is_operation ~datatype:state.layout.datatype
             ~arity:inputs.#arity signature ->
        emit_tree state id inputs ~bound:0 ~first_split:true tree
    | _ -> unsupported "expected a saturated explicit Boolean selector"

  and emit_tree state owner inputs ~bound ~first_split = function
    | Term.Bind tree when bound < inputs.#arity ->
        emit_tree state owner inputs ~bound:(bound + 1) ~first_split tree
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
        let arm tree =
          emit_tree state owner inputs ~bound ~first_split:false tree
        in
        Code.branch state.code input
          ~yes:(fun () -> arm yes)
          ~no:(fun () -> arm no)
    | _ ->
        unsupported "Boolean selector requires an exhaustive Boolean case tree"

  let boolean code checked ~entry =
    match Layouts.closed_body checked entry with
    | Some (datatype, body) ->
        let state = start code checked (boolean_layout checked datatype) in
        emit state entry (no_inputs ()) body
    | None -> unsupported "entry must be a represented zero-argument definition"

  let boolean_function code checked ~entry argument =
    match definition checked entry with
    | Term.Pi (_, Term.Def datatype, Term.Def result), _ when datatype = result
      ->
        let state = start code checked (boolean_layout checked datatype) in
        selector state entry (one_input argument)
    | _ -> unsupported "expected an explicit Bool to Bool definition"

  (* {1 Closed naturals} *)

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

  (* One visit, leaving subterms to [descend]. *)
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
        match Layouts.closed_body state.checked id with
        | Some (datatype, body) when datatype = state.layout.datatype ->
            descend state id body
        | _ -> unsupported_value "expected a closed natural definition")
    | Term.App (Term.App (Term.Def id, left), right) ->
        earlier ~owner id;
        spend state;
        let operation =
          Layouts.arithmetic state.checked state.layout.datatype id
        in
        let left = descend state owner left in
        let right = descend state owner right in
        emit_binary state.code operation left right
    | _ -> unsupported_value "unsupported natural expression"

  let rec emit_nat state owner term = emit_nat_step emit_nat state owner term

  let natural code checked ~entry =
    match Layouts.closed_body checked entry with
    | Some (datatype, body) ->
        let state = start code checked (natural_layout checked datatype) in
        (emit_nat state entry body).#code
    | None -> unsupported "entry must be a represented zero-argument definition"

  (* {1 Naturals with calls} *)

  type value = { operand : natural_value }

  external box : int64_u -> (int64[@local_opt]) @@ portable = "%box_int64"
  external unbox : (int64[@local_opt]) -> int64_u @@ portable = "%unbox_int64"

  type frame = {
    body : Program.tree;
    parameters : value array;
    code : Code.t;
    descent : int64_u;
  }

  (* One measure must work for the entire chain. Bit zero tracks the
     declared lexicographic order, which already covers a decreasing first
     parameter. Each remaining bit tracks strict descent of that parameter
     alone. Saturated calls have at most 64 parameters. *)
  let[@zero_alloc] surviving_measures frame next =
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
    scan 0 0 #0L

  let descend frame next =
    if Array.length next <> Array.length frame.parameters then
      unsupported "recursive natural call changed arity";
    let remaining = surviving_measures frame next in
    if box remaining = 0L then
      unsupported "recursive natural arguments must decrease";
    remaining

  (* The backend binds operand slots for one closed invocation. Each slot
     retains its input's checked magnitude throughout specialization. *)
  let natural_with_calls ~call (code : Code.t) checked ~entry =
    let expression = Program.admit checked entry in
    let remaining = ref Program.visit_budget in
    let rec term frame env (expr : Program.expression) : natural_value =
      Program.charge remaining 1;
      match expr with
      | Literal n -> literal frame.code n
      | Variable i -> (List.nth env i).operand
      | Successor arg ->
          let operand = term frame env arg in
          emit_binary frame.code Plus operand (literal frame.code 1)
      | Arithmetic (op, x, y) ->
          Program.charge remaining 1;
          let left = term frame env x in
          let right = term frame env y in
          emit_binary frame.code op left right
      | Call (target, args) ->
          let arity = List.length args in
          Program.charge remaining (arity - 1);
          let inputs =
            Array.of_list
              (List.map (fun arg -> { operand = term frame env arg }) args)
          in
          let #(body, descent) =
            match target with
            | Earlier body -> #(body, unbox Int64.minus_one)
            | Self -> #(frame.body, descend frame inputs)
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
    and branch frame env next (tree : Program.tree) : natural_value =
      Program.charge remaining 1;
      match tree with
      | Return body -> term frame env body
      | Bind rest ->
          branch frame (frame.parameters.(next) :: env) (next + 1) rest
      | Alias (i, rest) -> branch frame (List.nth env i :: env) next rest
      | Split { variable; zero; successor } ->
          let n = (List.nth env variable).operand in
          if n.#magnitude = 0 then branch frame env next zero
          else
            let operand =
              emit_binary frame.code Minus n (literal frame.code 1)
            in
            branch frame ({ operand } :: env) next successor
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

  (* {1 Boolean-indexed results} *)

  (* The last closed definition expanded by [natural_branches]. *)
  type saved_operand = {
    mutable id : int;
    mutable cost : int;
    mutable magnitude : int;
    mutable emitted : Code.value or_null;
  }

  (* Both arms are often built from the same closed definitions. Reuse the
     last one at its full visit cost. *)
  let natural_branches state entry no yes =
    let last = stack_ { id = -1; cost = 0; magnitude = 0; emitted = Null } in
    let rec operand state owner term =
      match term with
      | Term.Def id -> (
          match last.emitted with
          | This code when id = last.id && id < owner ->
              if last.cost > state.remaining then exhausted ();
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

  (* The bodies of a function that splits on its Boolean argument. *)
  let boolean_split datatype = function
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

  (* A closed two-equation type family acts as the result descriptor. Follow
     the actual checked index in both the family and the value's case tree. *)
  let indexed_types checked ~entry datatype codomain =
    match codomain with
    | Term.Def _ -> (codomain, codomain)
    | Term.App (Term.Def family, Term.Var 0) -> (
        earlier ~owner:entry family;
        match Layouts.defined_function checked family with
        | Some
            ( Term.Pi (binder, Term.Def domain, Term.Sort (Term.Universe _)),
              tree )
          when explicit binder && domain = datatype ->
            boolean_split datatype tree
        | _ -> unsupported "unsupported Boolean-indexed result family")
    | _ -> unsupported "expected a scalar or Boolean-indexed result family"

  let indexed_function code checked ~entry =
    match Layouts.defined_function checked entry with
    | Some (Term.Pi (binder, Term.Def datatype, codomain), tree)
      when explicit binder -> (
        let layout = boolean_layout checked datatype in
        let no_type, yes_type =
          indexed_types checked ~entry datatype codomain
        in
        let no, yes =
          match tree with
          | Term.Bind (Term.Body body) -> (body, body)
          | _ -> boolean_split datatype tree
        in
        let arm ~remaining ~index type_ body =
          match type_ with
          | Term.Def id when id = datatype ->
              let state = { checked; layout; code; remaining } in
              let input = one_input (Code.literal code index) in
              let value = emit state entry input body in
              ((Bool_result, value), state.remaining)
          | Term.Def id ->
              let layout = natural_layout checked id in
              let state = { checked; layout; code; remaining } in
              let value = (emit_nat state entry body).#code in
              ((Nat_result, value), state.remaining)
          | _ -> unsupported "expected a builtin scalar result at each index"
        in
        match (no_type, yes_type) with
        | Term.Def a, Term.Def b when a = b && a <> datatype -> (
            let state = start code checked (natural_layout checked a) in
            match (tree, codomain) with
            | Term.Bind (Term.Body _), Term.Def _ ->
                (* One body serves both indices and pays for each. *)
                let shared = (Nat_result, (emit_nat state entry no).#code) in
                if visit_budget - state.remaining > state.remaining then
                  exhausted ();
                (shared, shared)
            | _ -> natural_branches state entry no yes)
        | _ ->
            let first, remaining =
              arm ~remaining:visit_budget ~index:0 no_type no
            in
            let second, _ = arm ~remaining ~index:1 yes_type yes in
            (first, second))
    | _ -> unsupported "expected a function with one explicit Boolean index"
end
