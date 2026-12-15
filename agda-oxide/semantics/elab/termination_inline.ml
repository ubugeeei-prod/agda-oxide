(* Agda looks through a function marked INLINE when it checks termination.
   Such a function defined without patterns is replaced, at a call with
   enough arguments, by its body with the arguments substituted. Head
   redexes that this exposes are reduced the same way. Nothing else is
   unfolded, so no call disappears by computation. *)
let rec shift_from cutoff amount term =
  match term with
  | Core.Var index when index >= cutoff -> Core.Var (index + amount)
  | Core.Var _ | Core.Def _ | Core.Con _ | Core.Meta _ | Core.Lit _
  | Core.Sort
      ( Core.Omega _ | Core.Strict_omega _ | Core.Proposition_omega _
      | Core.Interval_universe | Core.Level_universe | Core.Size_universe ) ->
      term
  | Core.Lam (binder, body) ->
      let body' = shift_from (cutoff + 1) amount body in
      if body' == body then term else Core.Lam (binder, body')
  | Core.Pi (binder, domain, body) ->
      let binder' = Core.map_binder_terms (shift_from cutoff amount) binder
      and domain' = shift_from cutoff amount domain
      and body' = shift_from (cutoff + 1) amount body in
      if binder' == binder && domain' == domain && body' == body then term
      else Core.Pi (binder', domain', body')
  | Core.App (fn, argument) ->
      let fn' = shift_from cutoff amount fn
      and argument' = shift_from cutoff amount argument in
      if fn' == fn && argument' == argument then term
      else Core.App (fn', argument')
  | Core.Proj (record, field, projection) ->
      let record' = shift_from cutoff amount record in
      if record' == record then term else Core.Proj (record', field, projection)
  | Core.Sort (Core.Universe level) ->
      let level' = shift_from cutoff amount level in
      if level' == level then term else Core.Sort (Core.Universe level')
  | Core.Sort (Core.Proposition level) ->
      let level' = shift_from cutoff amount level in
      if level' == level then term else Core.Sort (Core.Proposition level')
  | Core.Sort (Core.Strict level) ->
      let level' = shift_from cutoff amount level in
      if level' == level then term else Core.Sort (Core.Strict level')

(* Terms are immutable, so a subterm without a variable to shift is kept. *)
let shift cutoff amount term =
  if amount = 0 then term else shift_from cutoff amount term

(* Replace the [count] outermost variables of [body], where [arguments.(i)]
   stands for variable [count - 1 - i]. *)
let substitute count (arguments : Core.term array) body =
  let rec go depth term =
    match term with
    | Core.Var index when index >= depth + count -> Core.Var (index - count)
    | Core.Var index when index >= depth ->
        shift 0 depth arguments.(count - 1 - (index - depth))
    | Core.Var _ | Core.Def _ | Core.Con _ | Core.Meta _ | Core.Lit _
    | Core.Sort
        ( Core.Omega _ | Core.Strict_omega _ | Core.Proposition_omega _
        | Core.Interval_universe | Core.Level_universe | Core.Size_universe ) ->
        term
    | Core.Lam (binder, body) ->
        let body' = go (depth + 1) body in
        if body' == body then term else Core.Lam (binder, body')
    | Core.Pi (binder, domain, body) ->
        let binder' = Core.map_binder_terms (go depth) binder
        and domain' = go depth domain
        and body' = go (depth + 1) body in
        if binder' == binder && domain' == domain && body' == body then term
        else Core.Pi (binder', domain', body')
    | Core.App (fn, argument) ->
        let fn' = go depth fn and argument' = go depth argument in
        if fn' == fn && argument' == argument then term
        else Core.App (fn', argument')
    | Core.Proj (record, field, projection) ->
        let record' = go depth record in
        if record' == record then term
        else Core.Proj (record', field, projection)
    | Core.Sort (Core.Universe level) ->
        let level' = go depth level in
        if level' == level then term else Core.Sort (Core.Universe level')
    | Core.Sort (Core.Proposition level) ->
        let level' = go depth level in
        if level' == level then term else Core.Sort (Core.Proposition level')
    | Core.Sort (Core.Strict level) ->
        let level' = go depth level in
        if level' == level then term else Core.Sort (Core.Strict level')
  in
  go 0 body

(* Whether variable [index] of [count] substituted variables occurs. *)
let occurs count index body =
  let rec go depth = function
    | Core.Var found -> found = depth + count - 1 - index
    | Core.Def _ | Core.Con _ | Core.Meta _ | Core.Lit _
    | Core.Sort
        ( Core.Omega _ | Core.Strict_omega _ | Core.Proposition_omega _
        | Core.Interval_universe | Core.Level_universe | Core.Size_universe ) ->
        false
    | Core.Lam (_, body) -> go (depth + 1) body
    | Core.Pi (_, domain, body) -> go depth domain || go (depth + 1) body
    | Core.App (fn, argument) -> go depth fn || go depth argument
    | Core.Proj (record, _, _) -> go depth record
    | Core.Sort
        (Core.Universe level | Core.Proposition level | Core.Strict level) ->
        go depth level
  in
  go 0 body

(* Upstream instantiates and eta-contracts every argument of a call before
   comparing it ([etaContract] in [Agda.Termination.TermCheck]). An
   implicit function passed on, as [wf] in [acc wf] with
   [wf : ∀ {y} → y < x → Acc y], is elaborated as [λ {y} → wf {y}], which
   contracts back to [wf]. *)
let rec eta_contract = function
  | Core.Lam (binder, body) -> (
      match eta_contract body with
      | Core.App (fn, Core.Var 0) when not (occurs 1 0 fn) -> shift 0 (-1) fn
      | body -> Core.Lam (binder, body))
  | term -> term

let rec inline_body count = function
  | Core.Bind rest -> inline_body (count + 1) rest
  | Core.Body body -> Some (count, body)
  | Core.Bound _ | Core.Split _ | Core.Split_literal _ | Core.Unreachable
  | Core.Copattern _ ->
      None

let inlinable tree = Option.is_some (inline_body 0 tree)

(* [kept] identifies arguments whose calls must stay visible. If
   substitution would discard one, visit it separately or keep the call
   intact when the caller cannot inspect unused arguments. *)
let rec unfold_inline ?(depth = 0) ?visit_unused e core ~kept fuel term =
  if fuel = 0 then term
  else
    let head, arguments = Core.spine_view [] term in
    let apply head arguments =
      List.fold_left (fun fn argument -> Core.App (fn, argument)) head arguments
    in
    let reduce count body arguments =
      let given =
        Array.of_list (List.filteri (fun i _ -> i < count) arguments)
      in
      let dropped = ref false in
      Array.iteri
        (fun index argument ->
          Core.tick core;
          if (not (occurs count index body)) && kept depth argument then
            match visit_unused with
            | None -> dropped := true
            | Some visit -> visit depth argument)
        given;
      if !dropped then term
      else
        unfold_inline ~depth ?visit_unused e core ~kept (fuel - 1)
          (apply
             (substitute count given body)
             (List.filteri (fun i _ -> i >= count) arguments))
    in
    match head with
    | Core.Lam (_, body) when arguments <> [] -> reduce 1 body arguments
    | Core.Def id when Session.Ids.mem e.Session.session.inline id -> (
        match (Core.global core id).Core.definition with
        | Core.Function { Core.tree = Some tree; _ } -> (
            match inline_body 0 tree with
            | Some (count, body) when List.length arguments >= count ->
                reduce count body arguments
            | Some (count, _) ->
                (* The missing arguments become lambdas, as the clause
                   [f ∘ g = λ x → …] is checked with [x] as a parameter. *)
                let missing = count - List.length arguments in
                let rec variables index =
                  if index < 0 then []
                  else Core.Var index :: variables (index - 1)
                in
                let rec abstract count term =
                  if count = 0 then term
                  else abstract (count - 1) (Core.Lam (Core.explicit "", term))
                in
                let applied =
                  apply (shift 0 missing term) (variables (missing - 1))
                in
                let unfolded =
                  unfold_inline ~depth:(depth + missing) ?visit_unused e core
                    ~kept fuel applied
                in
                if unfolded == applied then term else abstract missing unfolded
            | _ -> term)
        | _ -> term)
    | _ -> term

(* A body that is a lambda, possibly after inlining, takes further
   parameters, as the lambdas at the start of a clause's right side do in
   Agda's termination checker. *)
let rec body_arity e core ~kept term =
  match unfold_inline e core ~kept:(fun _ -> kept) 16 term with
  | Core.Lam (_, body) -> 1 + body_arity e core ~kept body
  | _ -> 0

let rec tree_arity e core ~kept = function
  | Core.Bind rest -> 1 + tree_arity e core ~kept rest
  | Core.Bound (_, rest) -> tree_arity e core ~kept rest
  | Core.Split_literal { cases; fallback; _ } ->
      Iarray.fold_left
        (fun arity (_, subtree) -> max arity (tree_arity e core ~kept subtree))
        (tree_arity e core ~kept fallback)
        cases
  | Core.Split { branches; _ } ->
      Iarray.fold_left
        (fun arity branch ->
          match branch with
          | Some (_, subtree) -> max arity (tree_arity e core ~kept subtree)
          | None -> arity)
        0 branches
  | Core.Body term -> body_arity e core ~kept term
  | Core.Unreachable | Core.Copattern _ -> 0
