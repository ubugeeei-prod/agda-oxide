(* Fields pushed onto an environment, first field outermost, as [fields @
   env] would place them. *)
let[@tail_mod_cons] rec push_fields fields env =
  match fields with [] -> env | field :: more -> field :: push_fields more env

(* [List.rev_append values operands], with each value as an operand. *)
let rec rev_operands values operands =
  match values with
  | [] -> operands
  | value :: more -> rev_operands more ({ Term.operand_raw = value } :: operands)

(* Demand a value through this function or [read_cell]. Speculative
   guards that cannot commit to evaluation use [peek_operand]. *)
let[@inline] [@zero_alloc] force_operand (_ : Term.t) (operand : Term.operand) =
  operand.Term.operand_raw

(* A speculative guard must be able to decline a suspended cell without
   observing it. Today every cell already contains its value. *)
let[@inline] [@zero_alloc] peek_operand (operand : Term.operand) =
  This operand.Term.operand_raw

(* Identity substitutions for closing lines. Every nonempty tail of a shared
   environment is shared too. The head selects a candidate, but only
   identity of the list proves that all later levels are smaller. *)
module Identity_environment : sig
  val make : int -> Term.operand list
  (** Bind levels [size - 1] through zero. Sizes up to 64 reuse immutable cells.
      The caller still owns any charge for the context. *)

  val is_shared : Term.operand list -> bool
  [@@zero_alloc]
  (** True only for a nonempty suffix from the shared table. *)
end = struct
  let shared =
    let entries = Array.make 65 [] in
    for n = 1 to Array.length entries - 1 do
      let head = { Term.operand_raw = Term.VRigid (n - 1, []) } in
      entries.(n) <- head :: entries.(n - 1)
    done;
    Iarray.of_array entries

  let make size =
    if size >= 0 && size < Iarray.length shared then Iarray.get shared size
    else
      List.init size (fun i ->
          { Term.operand_raw = Term.VRigid (size - i - 1, []) })

  let[@inline] is_shared = function
    | [] -> false
    | head :: _ as env -> (
        match peek_operand head with
        | This (Term.VRigid (level, [])) ->
            level >= 0
            && level < Iarray.length shared - 1
            && env == Iarray.get shared (level + 1)
        | _ -> false)
end

(* [List.rev_append operands values], forcing each operand. *)
let rec rev_values st operands values =
  match operands with
  | [] -> values
  | operand :: more -> rev_values st more (force_operand st operand :: values)

(* [List.exists], [List.for_all] and [List.iter] over the forced values of
   operands. *)
let rec exists_value st predicate = function
  | [] -> false
  | operand :: more ->
      predicate (force_operand st operand) || exists_value st predicate more

let rec for_all_values st predicate = function
  | [] -> true
  | operand :: more ->
      predicate (force_operand st operand) && for_all_values st predicate more

let rec iter_values st action = function
  | [] -> ()
  | operand :: more ->
      action (force_operand st operand);
      iter_values st action more

(* [List.combine] over the forced values of two operand lists. *)
let[@tail_mod_cons] rec combine_values st left right =
  match (left, right) with
  | [], [] -> []
  | left :: lefts, right :: rights ->
      (force_operand st left, force_operand st right)
      :: combine_values st lefts rights
  | _ -> invalid_arg "List.combine"

(* The operands directly inside a value forced: the fields of a
   constructor and the arguments of a spine. A pattern that looks through
   an operand at [operand_raw] matches a value, spine or field list
   observed this way. [observed] leaves a closure environment alone:
   observe its cells with [observed_fields] or [force_operand]. A pattern
   that reaches through two operands observes the inner value again. *)
let[@inline] observed (_ : Term.t) (value : Term.value) = value
let[@inline] observed_spine (_ : Term.t) (spine : Term.spine) = spine
let[@inline] observed_fields (_ : Term.t) (fields : Term.operand list) = fields

(* The forced arguments of an application spine, in call order. *)
let rec reverse_arguments st values = function
  | [] -> values
  | Term.EApp value :: spine ->
      reverse_arguments st (force_operand st value :: values) spine
  | Term.EProj _ :: _ -> raise (Term.Internal "projection in an argument spine")

(* The forced value in an environment cell. *)
let[@inline] [@zero_alloc] read_cell st env index =
  force_operand st (Term.lookup env index)

(* A level as a term: the maximum of its shifted atoms and its constant. *)
let level_term constant atoms =
  let rec successor term count =
    if count = 0 then term
    else successor (Term.App (Term.Def Term.level_suc, term)) (count - 1)
  in
  let append left (atom, offset) =
    Term.App (Term.App (Term.Def Term.level_max, left), successor atom offset)
  in
  match atoms with
  | (atom, offset) :: rest when constant <= 0 ->
      List.fold_left append (successor atom offset) rest
  | _ ->
      List.fold_left append
        (successor (Term.Def Term.level_zero) constant)
        atoms

let[@inline] [@zero_alloc] rewriting_active st =
  Iarray.length st.Term.rewriting.heads <> 0

let with_operand_capture ?omega_quotation st ~quotation ~return (action @ local)
    =
  let previous = st.Term.operand_capture in
  st.operand_capture <-
    Some
      {
        Term.quotation;
        Term.omega_quotation;
        Term.return;
        Term.operands = [||];
        Term.next_operand = 0;
      };
  Fun.protect ~finally:(fun () -> st.operand_capture <- previous) action

let same_operand_key left right =
  match (left, right) with
  | Term.Application_operand left, Term.Application_operand right ->
      left == right
  | Term.Bound_operand left, Term.Bound_operand right -> left == right
  | _ -> false

let find_operand st key =
  match st.Term.operand_capture with
  | None -> None
  | Some capture ->
      let capacity = Array.length capture.Term.operands in
      let rec search left index =
        if left = 0 then None
        else
          let index = if index = 0 then capacity - 1 else index - 1 in
          match capture.operands.(index) with
          | Some (candidate, operand) when same_operand_key key candidate ->
              Some operand
          | Some _ -> search (left - 1) index
          | None -> None
      in
      search capacity capture.next_operand

let captured_operand st computation =
  find_operand st (Term.Application_operand computation)

let captured_binding st env = find_operand st (Term.Bound_operand env)

let remember_operand st capture key operand =
  Term.tick st;
  (* TC computations are normally consumed in evaluation order. A bounded
     window keeps the source of recent calls without retaining an entire
     metaprogram's evaluation history. *)
  if Array.length capture.Term.operands = 0 then
    capture.operands <- Array.make 64 None;
  let index = capture.next_operand in
  capture.operands.(index) <- Some (key, operand);
  capture.next_operand <-
    (if index + 1 = Array.length capture.operands then 0 else index + 1)

let captures_operation st capture id =
  (id = capture.Term.quotation || Some id = capture.return)
  && Term.rewrite_rules_for st id = []

let captures_omega st capture id =
  Some id = capture.Term.omega_quotation && Term.rewrite_rules_for st id = []

let captures_operand st capture = function
  | Term.App (Term.App (Term.Def id, _), _) -> captures_operation st capture id
  | Term.App (Term.Def id, _) -> captures_omega st capture id
  | _ -> false

let captures_continuation st capture id = function
  | [ Term.EApp _; Term.EApp _ ] -> captures_operation st capture id
  | [ Term.EApp _ ] -> captures_omega st capture id
  | _ -> false

(* Terms that a Kan reduction builds, written with variables as OCaml
   functions as upstream writes them with [NamesT]. A [built] term takes the
   number of binders above it. Its other free variables are the values that
   [capture] records, which [Build.environment] lists in order. *)
module Build = struct
  type t = { mutable captured : Term.operand list; mutable count : int }
  type built = int -> Term.term

  let create () = { captured = []; count = 0 }

  let capture builder value : built =
    let index = builder.count in
    builder.captured <- { Term.operand_raw = value } :: builder.captured;

    builder.count <- index + 1;
    fun depth -> Term.Var (depth + index)

  let environment builder = List.rev builder.captured
  let global id : built = fun _ -> Term.Def id

  let ( <@> ) fn argument : built =
   fun depth -> Term.App (fn depth, argument depth)

  let applied fn arguments = List.fold_left ( <@> ) fn arguments

  let lambda ?(irrelevant = false) name body : built =
   fun depth ->
    let variable : built = fun inner -> Term.Var (inner - depth - 1) in
    Term.Lam
      ({ (Term.explicit name) with Term.irrelevant }, body variable (depth + 1))
end

let ( <@> ) = Build.( <@> )

(* Count only binders with a supplied argument. [last] is the innermost
   argument and [rest] starts at the first surplus argument. *)
let rec curried_leaf body last rest distance =
  match (body, rest) with
  | Term.Lam (_, inner), next :: more ->
      curried_leaf inner next more (distance + 1)
  | _ -> #(body, last, rest, distance)

(* [tail] is the original list suffix returned by [curried_leaf]. *)
let rec bind_prefix env arguments tail =
  if arguments == tail then env
  else
    match arguments with
    | next :: more -> bind_prefix ({ Term.operand_raw = next } :: env) more tail
    | [] -> assert false

(* Only a unary call to a candidate family needs the family dispatch.
   The general case tree is always valid for an unclassified definition. *)
let[@inline] direct_case_entry mode plan rest =
  match mode with
  | Term.Uncached -> true
  | Term.Families _ -> (
      match plan with
      | Term.Family_call _ -> not (List.is_empty rest)
      | _ -> true)
  | Term.Projections _ -> false

(* Only Bind consumes an argument without observing it. Stop at the first
   other node, or at the first binder that still needs an argument. *)
let rec bind_call tree env size arguments =
  match (tree, arguments) with
  | Term.Bind (Term.Bind tree), a :: b :: rest ->
      bind_call tree
        ({ Term.operand_raw = b } :: { Term.operand_raw = a } :: env)
        (size + 2) rest
  | Term.Bind tree, a :: rest ->
      bind_call tree ({ Term.operand_raw = a } :: env) (size + 1) rest
  | _ -> #(tree, env, size, arguments)

(* [remaining] counts available arguments after the outer lambda. A partial
   application can therefore leave another lambda as its residual body. *)
let rec applied_leaf body remaining =
  if remaining = 0 then This body
  else
    match body with
    | Term.Lam (_, inner) -> (
        if remaining = 1 then This inner
        else
          match inner with
          | Term.Lam (_, leaf) -> applied_leaf leaf (remaining - 2)
          | _ -> Null)
    | _ -> Null

(* [tail] is a suffix of [values]. In this interval values already occur in
   de Bruijn order. A residual closure needs fresh binding cells above its
   own captures because the caller's cells can carry quotation provenance. *)
let[@tail_mod_cons] rec bind_slice values tail captured =
  if values == tail then captured
  else
    match values with
    | value :: more -> value :: bind_slice more tail captured
    | [] -> assert false

let[@tail_mod_cons] rec slice_spine values tail =
  if values == tail then []
  else
    match values with
    | value :: more -> Term.EApp value :: slice_spine more tail
    | [] -> assert false

(* Reconstruct the ordinary collector state at the first gap or other head.
   [rest] grows in call order, leaving the first argument outside the list. *)
let rec collect_slice st values tail rest =
  match values with
  | value :: more ->
      if more == tail then #(force_operand st value, rest)
      else collect_slice st more tail (force_operand st value :: rest)
  | [] -> assert false

let[@inline] slice_variable st supplied count captured slot =
  if slot < count then read_cell st supplied slot
  else read_cell st captured (slot - count)

let rec field_argument remaining argument rest =
  if remaining = 0 then #(This argument, rest)
  else
    match rest with
    | next :: more -> field_argument (remaining - 1) next more
    | [] -> #(Null, [])

(* Only consume the next variable if its slot is present. Leave the first
   gap, nonvariable or missing slot for the ordinary application collector. *)
let[@zero_alloc] rec variable_run head tail next =
  match (head, tail) with
  | Term.App (fn, Term.Var slot), _ :: more when slot = next -> (
      let next = next + 1 in
      match (fn, more) with
      | Term.App (inner, Term.Var slot), _ :: rest when slot = next ->
          variable_run inner rest (next + 1)
      | _ -> #(fn, more, next))
  | _ -> #(head, tail, next)

(* Recognize just the checked trees whose output constructor is known
   without reading a branch payload. Bound each telescope and clause. *)
module Constructor_tag = struct
  exception Unknown

  let require cond = if not cond then raise Unknown

  let ordinary st d =
    let g = Term.global st d in
    match g.Term.definition with
    | Term.Datatype info when info.Term.defined && not (g.sealed || info.record)
      ->
        info
    | _ -> raise Unknown

  let rec target st count = function
    | Term.Pi (_, _, body) when count > 0 ->
        Term.tick st;
        target st (count - 1) body
    | ty when count = 0 -> ty
    | _ -> raise Unknown

  (* Every point must return the declared datatype. The indexed
     case uses the first two fields in order, without any patterns.
     Inspect the result of each telescope to exclude path constructors. *)
  let points st d info =
    let rec applied n = function
      | Term.Def h -> h = d && n = 0
      | Term.App (t, _) when n > 0 ->
          Term.tick st;
          applied (n - 1) t
      | _ -> false
    in
    require (Array.length info.Term.constructors <= 32 && info.parameters <= 62);
    (match
       target st (info.parameters + info.indices) (Term.global st d).Term.type_
     with
    | Term.Sort (Term.Universe _) -> ()
    | _ -> raise Unknown);
    Array.iter
      (fun c ->
        let meta = Term.constructor_info st c in
        let arity = meta.Term.parameters + meta.fields in
        require (arity <= 64 && not (Term.global st c).Term.sealed);
        let result = target st arity (Term.global st c).Term.type_ in
        match (info.indices, result) with
        | 0, t -> require (applied meta.parameters t)
        | 2, Term.App (Term.App (head, Term.Var x), Term.Var y)
          when meta.fields >= 2 && x = meta.fields - 1 && y = meta.fields - 2 ->
            require (applied meta.parameters head)
        | _ -> raise Unknown)
      info.constructors

  let indexed st d =
    let info = ordinary st d in
    require (info.Term.indices = 2);
    points st d info

  let root st f =
    let g = Term.global st f in
    match g.Term.definition with
    | Term.Function { Term.tree = Some t; Term.builtin = None; _ }
      when not g.sealed ->
        t
    | _ -> raise Unknown

  let rec split st k = function
    | Term.Bind t when k < 64 ->
        Term.tick st;
        split st (k + 1) t
    | Term.Split { slot; data; branches; _ } when k > 0 && slot = k - 1 ->
        (k, data, branches)
    | _ -> raise Unknown

  (* An overloaded constructor can be a solved meta applied to its
     context. Only accept a constant solution or its exact eta expansion. *)
  let constructor st fn =
    let rec constant count = function
      | Term.Lam (_, body) when count > 0 ->
          Term.tick st;
          constant (count - 1) body
      | Term.Con c when count = 0 -> c
      | Term.Lam (_, Term.App (Term.Con c, Term.Var 0)) when count = 0 -> c
      | _ -> raise Unknown
    in
    let rec parameters n = function
      | Term.App (head, Term.Var _) when n < 32 ->
          Term.tick st;
          parameters (n + 1) head
      | Term.Con c when n = 0 -> c
      | Term.Meta m when n > 0 -> (
          match st.Term.metas.(m).Term.solution with
          | Some (Term.VLam (_, { Term.body; _ })) -> constant (n - 1) body
          | _ -> raise Unknown)
      | _ -> raise Unknown
    in
    parameters 0 fn

  (* A checked application combinator can wrap a constructor. Only
     accept an exact, saturated call with the function and argument
     in the last two slots and no intervening case split. *)
  let applies st prefix =
    let rec exact n = function
      | Term.Bind t when n > 0 -> exact (n - 1) t
      | Term.Body (Term.App (Term.Var 1, Term.Var 0)) -> n = 0
      | _ -> false
    in
    let rec call n = function
      | Term.App (fn, _) when n < 16 ->
          Term.tick st;
          call (n + 1) fn
      | Term.Def id -> exact (n + 2) (root st id)
      | _ -> false
    in
    call 0 prefix

  let select ?(through_apply = false) st d branches c extra result =
    let ci = Term.constructor_info st c in
    require (ci.Term.datatype = d && not (Term.global st c).Term.sealed);
    let rec leaf n extra t =
      if n = 0 then raise Unknown;
      Term.tick st;
      match t with
      | Term.Bound (Term.Var _, t) -> leaf (n - 1) extra t
      | Term.Bind t when extra > 0 -> leaf (n - 1) (extra - 1) t
      | Term.Body body when extra = 0 ->
          let rec head n = function
            | Term.App (Term.App (prefix, fn), _)
              when through_apply && n = 0 && applies st prefix ->
                head 1 (Term.Con (constructor st fn))
            | Term.App (t, _) when n < 64 ->
                Term.tick st;
                head (n + 1) t
            | Term.Con c
              when (Term.constructor_info st c).Term.datatype = result
                   && (Term.constructor_info st c).Term.fields = n
                   && not (Term.global st c).Term.sealed ->
                c
            | _ -> raise Unknown
          in
          head 0 body
      | _ -> raise Unknown
    in
    match Iarray.get branches ci.ordinal with
    | Some (n, t) when n = ci.fields -> leaf 64 extra t
    | _ -> raise Unknown

  let candidate st data = function
    | Term.VBlocked (f, _, blocker) when blocker = Term.rigid && f >= 0 -> (
        let n = (Term.datatype_info st data).Term.indices in
        (n = 0 || n = 2)
        &&
        match (Term.global st f).Term.definition with
        | Term.Function { Term.tree = Some _; _ } -> true
        | _ -> false)
    | Term.VDef (f, _) ->
        f = st.Term.faces.transport
        && (Term.datatype_info st data).Term.indices = 2
    | _ -> false
end

(* A restart at slot zero needs no traversal. For a gap, skip four cells
   per iteration as in [Term.lookup], retaining the original suffix. *)
let[@zero_alloc] rec drop_variables env n =
  if n = 0 then env
  else
    match env with
    | _ :: _ :: _ :: _ :: tail when n >= 4 -> drop_variables tail (n - 4)
    | _ :: tail when n = 1 -> tail
    | _ :: _ :: tail when n = 2 -> tail
    | _ :: _ :: _ :: tail when n = 3 -> tail
    | _ -> raise (Term.Internal "unbound variable")

(* Inference from calls needs every call. Without it, a session can still
   retain calls for conversion by arguments, outside Cubical paths, whose
   specialized comparisons read unfolded lines. *)
let[@inline] retains_calls st =
  st.Term.call_inference <> Term.Unique || (st.retain_calls && st.faces.path < 0)

(* A definition whose clauses only bind their arguments, as a proof term
   usually does, unfolds by plain substitution. Its call is worth keeping:
   the unfolded value has no data to inspect and can be large. *)
let unfolds_without_matching st id =
  let rec plain = function
    | Term.Bind tree | Term.Bound (_, tree) -> plain tree
    | Term.Body _ -> true
    | _ -> false
  in
  match st.Term.globals.(id).Term.definition with
  | Term.Function { Term.tree = Some tree; _ } -> plain tree
  | _ -> false

(* A constant defined as a constructor of itself cannot project an
   argument. Keep the recursive tail available as a deferred call. *)
let returns_recursive_field core id =
  match (Term.global core id).Term.definition with
  | Term.Function
      {
        builtin = None;
        tree = Some (Term.Body (Term.App (Term.Con _, Term.Def tail)));
        _;
      } ->
      tail = id
  | _ -> false

(* Retain nonempty record builders for split telescopes, and plain
   functions, Pi types and applied neutrals for conversion. *)
let unique_retains st id result =
  retains_calls st
  && st.Term.operand_capture = None
  && (not st.scope.reading_line)
  &&
  match result with
  | Term.VCon (c, _ :: _) ->
      (not (rewriting_active st))
      && Term.eta_record st (Term.constructor_info st c).datatype
  | Term.VLam _ | Term.VPi _ -> unfolds_without_matching st id
  | Term.VRigid (_, elims) | Term.VDef (_, elims) ->
      List.exists (function Term.EApp _ -> true | _ -> false) elims
      && unfolds_without_matching st id
  | _ -> false

(* Whether [id]'s type ends in [Level]: level arithmetic reads levels
   directly, so a call computing one is not deferred. *)
let returns_level st id =
  let rec codomain = function
    | Term.Pi (_, _, body) -> codomain body
    | Term.Def head -> head = Term.level_type
    | _ -> false
  in
  codomain st.Term.globals.(id).Term.type_

(* Defer the unfolding of a call that a session retains, as Agda leaves a
   definition unreduced until something needs its value. Comparison can
   then decide equal calls by their arguments. *)
let defers_call st id =
  st.Term.call_inference = Term.Unique
  && retains_calls st && st.operand_capture = None
  && (not st.scope.reading_line)
  && (not (rewriting_active st))
  && (let global = st.Term.globals.(id) in
      match
        (global.Term.definition, global.call_plan, global.projection_status)
      with
      (* A projection stays visible to instance keys and record checks. *)
      | ( Term.Function { Term.builtin = None; _ },
          (Term.Ordinary_call | Term.Demand_call _),
          (Term.No_projection | Term.Pattern_projection) ) ->
          true
      | _ -> false)
  && unfolds_without_matching st id
  && not (returns_level st id)

(* Whether [count] arguments reach the body of [id]. An under-applied call
   is not deferred: its value is the partial application itself. *)
let saturates st id count =
  let rec binders count = function
    | Term.Bind tree | Term.Bound (_, tree) -> binders (count - 1) tree
    | _ -> count >= 0
  in
  match st.Term.globals.(id).Term.definition with
  | Term.Function { Term.tree = Some tree; _ } -> binders count tree
  | _ -> false

(* A call to [id] whose reduct is computed when first needed. *)
let deferred_call id arguments =
  let spine = Term.spine_of arguments in
  Term.VCall
    ( id,
      spine,
      Term.VPending
        { Term.callee = id; arguments = spine; reduct = Atomic.make None } )

let remember_call st id spine result =
  let unfolded = match result with Term.VCall (_, _, v) -> v | _ -> result in
  if st.Term.call_inference <> Term.Unique then (
    Term.tick st;
    Term.VCall (id, spine, unfolded))
  else if unique_retains st id unfolded then Term.VCall (id, spine, unfolded)
  else result

let arguments_of st spine = reverse_arguments st [] spine

(* Only these operations complete a recursive cycle across reduction rules.
   The evaluator ties them once. All mutable state, including the budget,
   remains explicit in the first argument of each operation. *)
type engine = {
  eval : Term.t -> Term.operand list -> Term.term -> Term.value @@ portable;
  apply : Term.t -> Term.value -> Term.value -> Term.value @@ portable;
  force : Term.t -> Term.value -> Term.value @@ portable;
  apply_all : Term.t -> Term.value -> Term.value list -> Term.value @@ portable;
  instantiate : Term.t -> Term.closure -> Term.value -> Term.value @@ portable;
  apply_global : Term.t -> int -> Term.value list -> Term.value @@ portable;
  project : Term.t -> Term.value -> int -> int -> Term.value @@ portable;
  eval_application_from :
    Term.t ->
    Term.operand list ->
    Term.operand list ->
    int ->
    Term.term ->
    Term.value ->
    Term.value list ->
    Term.value
  @@ portable;
  leaf_body :
    Term.t ->
    int ->
    Term.term ->
    Term.operand list ->
    Term.value list ->
    Term.value
  @@ portable;
  leaf_eval : Term.t -> int -> Term.operand list -> Term.term -> Term.value
  @@ portable;
  apply_body :
    Term.t ->
    Term.operand list ->
    Term.term ->
    Term.value ->
    Term.value list ->
    Term.value
  @@ portable;
  open_record_line : Term.t -> Term.value -> #(int * Term.value) @@ portable;
}
