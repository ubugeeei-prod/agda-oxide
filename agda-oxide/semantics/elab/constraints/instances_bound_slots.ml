(* [term] over the variables a metavariable made in [ctx] is applied to,
   the bound slots, with how many there are. A defined slot stands for its
   value, which mentions only earlier slots. *)
let over_bound (e : Session.state) ctx term =
  let bound = Array.of_list (List.rev ctx.Context.bound) in
  let position = Array.make (ctx.level + 1) 0 in
  Array.iteri
    (fun level b ->
      position.(level + 1) <- (position.(level) + if b then 1 else 0))
    bound;
  let count = position.(ctx.level) in
  (* [outer] binders stand between the place of [term] and the context. *)
  let rec go outer depth term =
    Term.tick e.core;
    match term with
    | Term.Var index when index < depth -> term
    | Term.Var index ->
        let level = ctx.level - 1 - (index - depth) in
        if bound.(level) then
          Term.Var (outer + depth + count - 1 - position.(level))
        else
          go (outer + depth) 0
            (Eval.quote e.core ctx.level
               (Eval.force_operand e.core (List.nth ctx.env (index - depth))))
    | Term.Def _ | Term.Con _ | Term.Meta _ | Term.Lit _
    | Term.Sort
        ( Term.Omega _ | Term.Strict_omega _ | Term.Proposition_omega _
        | Term.Interval_universe | Term.Level_universe | Term.Size_universe ) ->
        term
    | Term.Lam (binder, body) -> Term.Lam (binder, go outer (depth + 1) body)
    | Term.Pi (binder, domain, body) ->
        Term.Pi
          ( Term.map_binder_terms (go outer depth) binder,
            go outer depth domain,
            go outer (depth + 1) body )
    | Term.App (fn, argument) ->
        Term.App (go outer depth fn, go outer depth argument)
    | Term.Proj (record, field, projection) ->
        Term.Proj (go outer depth record, field, projection)
    | Term.Sort (Term.Universe level) ->
        Term.Sort (Term.Universe (go outer depth level))
    | Term.Sort (Term.Proposition level) ->
        Term.Sort (Term.Proposition (go outer depth level))
    | Term.Sort (Term.Strict level) ->
        Term.Sort (Term.Strict (go outer depth level))
  in
  (count, go 0 0 term)
