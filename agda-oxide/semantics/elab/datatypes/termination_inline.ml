(* Agda looks through a function marked INLINE when it checks termination.
   Such a function defined without patterns is replaced, at a call with
   enough arguments, by its body with the arguments substituted. Head
   redexes that this exposes are reduced the same way. Nothing else is
   unfolded, so no call disappears by computation. *)
let rec shift_from cutoff amount term =
  match term with
  | Term.Var index when index >= cutoff -> Term.Var (index + amount)
  | Term.Var _ | Term.Def _ | Term.Con _ | Term.Meta _ | Term.Lit _
  | Term.Sort
      ( Term.Omega _ | Term.Strict_omega _ | Term.Proposition_omega _
      | Term.Interval_universe | Term.Level_universe | Term.Size_universe ) ->
      term
  | Term.Lam (binder, body) ->
      let body' = shift_from (cutoff + 1) amount body in
      if body' == body then term else Term.Lam (binder, body')
  | Term.Pi (binder, domain, body) ->
      let binder' = Term.map_binder_terms (shift_from cutoff amount) binder
      and domain' = shift_from cutoff amount domain
      and body' = shift_from (cutoff + 1) amount body in
      if binder' == binder && domain' == domain && body' == body then term
      else Term.Pi (binder', domain', body')
  | Term.App (fn, argument) ->
      let fn' = shift_from cutoff amount fn
      and argument' = shift_from cutoff amount argument in
      if fn' == fn && argument' == argument then term
      else Term.App (fn', argument')
  | Term.Proj (record, field, projection) ->
      let record' = shift_from cutoff amount record in
      if record' == record then term else Term.Proj (record', field, projection)
  | Term.Sort (Term.Universe level) ->
      let level' = shift_from cutoff amount level in
      if level' == level then term else Term.Sort (Term.Universe level')
  | Term.Sort (Term.Proposition level) ->
      let level' = shift_from cutoff amount level in
      if level' == level then term else Term.Sort (Term.Proposition level')
  | Term.Sort (Term.Strict level) ->
      let level' = shift_from cutoff amount level in
      if level' == level then term else Term.Sort (Term.Strict level')

(* Terms are immutable, so a subterm without a variable to shift is kept. *)
let shift cutoff amount term =
  if amount = 0 then term else shift_from cutoff amount term

(* Replace the [count] outermost variables of [body], where [arguments.(i)]
   stands for variable [count - 1 - i]. *)
let substitute count (arguments : Term.term array) body =
  let rec go depth term =
    match term with
    | Term.Var index when index >= depth + count -> Term.Var (index - count)
    | Term.Var index when index >= depth ->
        shift 0 depth arguments.(count - 1 - (index - depth))
    | Term.Var _ | Term.Def _ | Term.Con _ | Term.Meta _ | Term.Lit _
    | Term.Sort
        ( Term.Omega _ | Term.Strict_omega _ | Term.Proposition_omega _
        | Term.Interval_universe | Term.Level_universe | Term.Size_universe ) ->
        term
    | Term.Lam (binder, body) ->
        let body' = go (depth + 1) body in
        if body' == body then term else Term.Lam (binder, body')
    | Term.Pi (binder, domain, body) ->
        let binder' = Term.map_binder_terms (go depth) binder
        and domain' = go depth domain
        and body' = go (depth + 1) body in
        if binder' == binder && domain' == domain && body' == body then term
        else Term.Pi (binder', domain', body')
    | Term.App (fn, argument) ->
        let fn' = go depth fn and argument' = go depth argument in
        if fn' == fn && argument' == argument then term
        else Term.App (fn', argument')
    | Term.Proj (record, field, projection) ->
        let record' = go depth record in
        if record' == record then term
        else Term.Proj (record', field, projection)
    | Term.Sort (Term.Universe level) ->
        let level' = go depth level in
        if level' == level then term else Term.Sort (Term.Universe level')
    | Term.Sort (Term.Proposition level) ->
        let level' = go depth level in
        if level' == level then term else Term.Sort (Term.Proposition level')
    | Term.Sort (Term.Strict level) ->
        let level' = go depth level in
        if level' == level then term else Term.Sort (Term.Strict level')
  in
  go 0 body

(* Whether variable [index] of [count] substituted variables occurs. *)
let occurs count index body =
  let rec go depth = function
    | Term.Var found -> found = depth + count - 1 - index
    | Term.Def _ | Term.Con _ | Term.Meta _ | Term.Lit _
    | Term.Sort
        ( Term.Omega _ | Term.Strict_omega _ | Term.Proposition_omega _
        | Term.Interval_universe | Term.Level_universe | Term.Size_universe ) ->
        false
    | Term.Lam (_, body) -> go (depth + 1) body
    | Term.Pi (_, domain, body) -> go depth domain || go (depth + 1) body
    | Term.App (fn, argument) -> go depth fn || go depth argument
    | Term.Proj (record, _, _) -> go depth record
    | Term.Sort
        (Term.Universe level | Term.Proposition level | Term.Strict level) ->
        go depth level
  in
  go 0 body

(* Upstream instantiates and eta-contracts every argument of a call before
   comparing it ([etaContract] in [Agda.Termination.TermCheck]). An
   implicit function passed on, as [wf] in [acc wf] with
   [wf : ∀ {y} → y < x → Acc y], is elaborated as [λ {y} → wf {y}], which
   contracts back to [wf]. *)
let rec eta_contract = function
  | Term.Lam (binder, body) -> (
      match eta_contract body with
      | Term.App (fn, Term.Var 0) when not (occurs 1 0 fn) -> shift 0 (-1) fn
      | body -> Term.Lam (binder, body))
  | term -> term

let rec inline_body count = function
  | Term.Bind rest -> inline_body (count + 1) rest
  | Term.Body body -> Some (count, body)
  | Term.Bound _ | Term.Split _ | Term.Split_literal _ | Term.Unreachable
  | Term.Copattern _ ->
      None

let inlinable tree = Option.is_some (inline_body 0 tree)

type composition_input = Source | Family of int

(* A partially applied composition can infer a recursive source type or
   result family. The checked result at [x] uses that family at [f x].
   Require the exact body and result type, with a variable for [f]. *)
let composition_input e core term argument =
  let rec result ~source count type_ =
    Term.tick core;
    match type_ with
    | Term.Pi (binder, domain, body)
      when count > 0
           && (count <> 4 || binder.visibility = Term.Implicit)
           && ((not source) || count <> 6 || binder.visibility = Term.Implicit)
           && ((not source) || count <> 1 || domain = Term.Var 4) ->
        result ~source (count - 1) body
    | Term.App (Term.Var 3, Term.App (Term.Var 1, Term.Var 0)) -> count = 0
    | _ -> false
  in
  let recognized id args f =
    let global = Term.global core id in
    match global.definition with
    | Term.Function { tree = Some tree; _ } -> (
        match inline_body 0 tree with
        | Some
            ( count,
              Term.Lam
                ( binder,
                  Term.App (Term.Var 2, Term.App (Term.Var 1, Term.Var 0)) ) )
          when count >= 3 && count <= 16
               && List.length args = count
               && binder.visibility = Term.Explicit
               && (not binder.erased) && not binder.irrelevant ->
            let check source = result ~source (count + 1) global.type_ in
            if List.nth args (count - 3) == argument && check false then
              Some (Family f)
            else if
              count >= 5 && List.nth args (count - 5) == argument && check true
            then Some Source
            else None
        | _ -> None)
    | _ -> None
  in
  match (term, Term.spine_view [] argument) with
  | Term.App (_, Term.Var f), (Term.Meta m, parameters)
    when Term.meta_solved core m
         && List.for_all (function Term.Var _ -> true | _ -> false) parameters
    -> (
      match Term.spine_view [] term with
      | Term.Def id, args when Session.Ids.mem e.Session.session.inline id ->
          recognized id args f
      | _ -> None)
  | _ -> None

(* [kept] identifies arguments whose calls must stay visible. If
   substitution would discard one, visit it separately or keep the call
   intact when the caller cannot inspect unused arguments. *)
let rec unfold_inline ?(depth = 0) ?visit_unused e core ~kept fuel term =
  if fuel = 0 then term
  else
    let head, arguments = Term.spine_view [] term in
    let apply head arguments =
      List.fold_left (fun fn argument -> Term.App (fn, argument)) head arguments
    in
    let reduce count body arguments =
      let given =
        Array.of_list (List.filteri (fun i _ -> i < count) arguments)
      in
      let dropped = ref false in
      Array.iteri
        (fun index argument ->
          Term.tick core;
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
    | Term.Lam (_, body) when arguments <> [] -> reduce 1 body arguments
    | Term.Def id when Session.Ids.mem e.Session.session.inline id -> (
        match (Term.global core id).Term.definition with
        | Term.Function { Term.tree = Some tree; _ } -> (
            match inline_body 0 tree with
            | Some (count, body) when List.length arguments >= count ->
                reduce count body arguments
            | Some (count, _) ->
                (* The missing arguments become lambdas, as the clause
                   [f ∘ g = λ x → …] is checked with [x] as a parameter. *)
                let missing = count - List.length arguments in
                let rec variables index =
                  if index < 0 then []
                  else Term.Var index :: variables (index - 1)
                in
                let rec abstract count term =
                  if count = 0 then term
                  else abstract (count - 1) (Term.Lam (Term.explicit "", term))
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
  | Term.Lam (_, body) -> 1 + body_arity e core ~kept body
  | _ -> 0

let rec tree_arity e core ~kept = function
  | Term.Bind rest -> 1 + tree_arity e core ~kept rest
  | Term.Bound (_, rest) -> tree_arity e core ~kept rest
  | Term.Split_literal { cases; fallback; _ } ->
      Iarray.fold_left
        (fun arity (_, subtree) -> max arity (tree_arity e core ~kept subtree))
        (tree_arity e core ~kept fallback)
        cases
  | Term.Split { branches; _ } ->
      Iarray.fold_left
        (fun arity branch ->
          match branch with
          | Some (_, subtree) -> max arity (tree_arity e core ~kept subtree)
          | None -> arity)
        0 branches
  | Term.Body term -> body_arity e core ~kept term
  | Term.Unreachable | Term.Copattern _ -> 0
