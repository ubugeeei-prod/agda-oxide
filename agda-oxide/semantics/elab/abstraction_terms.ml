let free_levels size term =
  let found = ref [] in
  Context.iter_free_levels size
    (fun level -> if not (List.mem level !found) then found := level :: !found)
    term;
  !found

(* Remove a range of binders from a term that does not use them. *)
let rec lower count depth = function
  | Core.Var index when index >= depth ->
      if index < depth + count then raise Exit else Core.Var (index - count)
  | ( Core.Var _ | Core.Def _ | Core.Con _ | Core.Meta _ | Core.Lit _
    | Core.Sort
        ( Core.Omega _ | Core.Strict_omega _ | Core.Proposition_omega _
        | Core.Interval_universe | Core.Level_universe | Core.Size_universe ) )
    as term ->
      term
  | Core.Lam (binder, body) -> Core.Lam (binder, lower count (depth + 1) body)
  | Core.Pi (binder, domain, body) ->
      Core.Pi
        ( Core.map_binder_terms (lower count depth) binder,
          lower count depth domain,
          lower count (depth + 1) body )
  | Core.App (fn, argument) ->
      Core.App (lower count depth fn, lower count depth argument)
  | Core.Proj (record, field, projection) ->
      Core.Proj (lower count depth record, field, projection)
  | Core.Sort (Core.Universe level) ->
      Core.Sort (Core.Universe (lower count depth level))
  | Core.Sort (Core.Proposition level) ->
      Core.Sort (Core.Proposition (lower count depth level))
  | Core.Sort (Core.Strict level) ->
      Core.Sort (Core.Strict (lower count depth level))

(* [λ x y → f x y] and [f] can occur in two quotations of the same
   expression. Peel binders and their matching applications in one pass
   before lowering the head. *)
let eta_head term =
  let rec arguments count index term =
    if index = count then lower count 0 term
    else
      match term with
      | Core.App (fn, Core.Var argument) when argument = index ->
          arguments count (index + 1) fn
      | _ -> raise Exit
  in
  let rec binders count = function
    | Core.Lam (binder, body) when not binder.Core.irrelevant ->
        binders (count + 1) body
    | Core.Lam _ -> raise Exit
    | body -> arguments count 0 body
  in
  binders 0 term

(* Is [term], found under [depth] more binders, the same as [needle]?
   Placeholders are negative indices and are never shifted. *)
let rec same_shifted depth inner term needle =
  match (term, needle) with
  (* Irrelevant arguments agree whatever their evidence, as in conversion. *)
  | ( (Core.Def left | Core.App (Core.Def left, _)),
      (Core.Def right | Core.App (Core.Def right, _)) )
    when left = Core.erased && right = Core.erased ->
      true
  | Core.Var left, Core.Var right ->
      if right < 0 || right < inner then left = right else left = right + depth
  | Core.Def left, Core.Def right
  | Core.Con left, Core.Con right
  | Core.Meta left, Core.Meta right ->
      left = right
  | Core.Lit left, Core.Lit right -> Core.equal_literals left right
  | Core.Lam (_, left), Core.Lam (_, right) ->
      same_shifted depth (inner + 1) left right
  | Core.Lam _, _ -> (
      try same_shifted depth inner (eta_head term) needle with Exit -> false)
  | _, Core.Lam _ -> (
      try same_shifted depth inner term (eta_head needle) with Exit -> false)
  | ( Core.Pi (left_binder, left_domain, left),
      Core.Pi (right_binder, right_domain, right) ) ->
      left_binder.Core.visibility = right_binder.Core.visibility
      && same_shifted depth inner left_domain right_domain
      && same_shifted depth (inner + 1) left right
  | Core.App (left_fn, left), Core.App (right_fn, right) ->
      same_shifted depth inner left_fn right_fn
      && same_shifted depth inner left right
  | Core.Proj (left, left_field, _), Core.Proj (right, right_field, _) ->
      left_field = right_field && same_shifted depth inner left right
  | Core.Sort (Core.Universe left), Core.Sort (Core.Universe right)
  | Core.Sort (Core.Proposition left), Core.Sort (Core.Proposition right)
  | Core.Sort (Core.Strict left), Core.Sort (Core.Strict right) ->
      same_shifted depth inner left right
  | Core.Sort (Core.Omega left), Core.Sort (Core.Omega right)
  | Core.Sort (Core.Strict_omega left), Core.Sort (Core.Strict_omega right)
  | ( Core.Sort (Core.Proposition_omega left),
      Core.Sort (Core.Proposition_omega right) ) ->
      left = right
  | Core.Sort Core.Interval_universe, Core.Sort Core.Interval_universe
  | Core.Sort Core.Level_universe, Core.Sort Core.Level_universe ->
      true
  | Core.Sort Core.Size_universe, Core.Sort Core.Size_universe -> true
  | _ -> false

let rec replace needle placeholder depth term =
  if same_shifted depth 0 term needle then placeholder
  else
    match term with
    | Core.Var _ | Core.Def _ | Core.Con _ | Core.Meta _ | Core.Lit _
    | Core.Sort
        ( Core.Omega _ | Core.Strict_omega _ | Core.Proposition_omega _
        | Core.Interval_universe | Core.Level_universe | Core.Size_universe ) ->
        term
    | Core.Lam (binder, body) ->
        Core.Lam (binder, replace needle placeholder (depth + 1) body)
    | Core.Pi (binder, domain, body) ->
        Core.Pi
          ( Core.map_binder_terms (replace needle placeholder depth) binder,
            replace needle placeholder depth domain,
            replace needle placeholder (depth + 1) body )
    | Core.App (fn, argument) ->
        Core.App
          ( replace needle placeholder depth fn,
            replace needle placeholder depth argument )
    | Core.Proj (record, field, projection) ->
        Core.Proj (replace needle placeholder depth record, field, projection)
    | Core.Sort (Core.Universe level) ->
        Core.Sort (Core.Universe (replace needle placeholder depth level))
    | Core.Sort (Core.Proposition level) ->
        Core.Sort (Core.Proposition (replace needle placeholder depth level))
    | Core.Sort (Core.Strict level) ->
        Core.Sort (Core.Strict (replace needle placeholder depth level))

(* Move a term over the parent context (with placeholders) to a position at
   level [base] of the auxiliary telescope. *)
let relevel ~size ~base ~of_level ~of_placeholder term =
  let rec go depth = function
    | Core.Var index ->
        if index < 0 then
          Core.Var (base + depth - of_placeholder (-1 - index) - 1)
        else if index < depth then Core.Var index
        else
          let target = of_level (size - 1 - (index - depth)) in
          if target < 0 || target >= base then raise Exit;
          Core.Var (base + depth - target - 1)
    | ( Core.Def _ | Core.Con _ | Core.Meta _ | Core.Lit _
      | Core.Sort
          ( Core.Omega _ | Core.Strict_omega _ | Core.Proposition_omega _
          | Core.Interval_universe | Core.Level_universe | Core.Size_universe )
        ) as term ->
        term
    | Core.Lam (binder, body) -> Core.Lam (binder, go (depth + 1) body)
    | Core.Pi (binder, domain, body) ->
        Core.Pi
          ( Core.map_binder_terms (go depth) binder,
            go depth domain,
            go (depth + 1) body )
    | Core.App (fn, argument) -> Core.App (go depth fn, go depth argument)
    | Core.Proj (record, field, projection) ->
        Core.Proj (go depth record, field, projection)
    | Core.Sort (Core.Universe level) ->
        Core.Sort (Core.Universe (go depth level))
    | Core.Sort (Core.Proposition level) ->
        Core.Sort (Core.Proposition (go depth level))
    | Core.Sort (Core.Strict level) -> Core.Sort (Core.Strict (go depth level))
  in
  go 0 term
