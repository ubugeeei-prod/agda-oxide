let applies_context core level spine =
  Rename.full_context level (Eval.observed_spine core spine)

let spine term arguments = Term.spine_view arguments term

(* Put variables for the metavariables [metas], the first outermost, into a
   term that moves under one new binder for each of them. A metavariable is
   applied to the [arity] variables in scope where it was made; the variable
   stands for that application. A slot that a split defined is not one of
   them ([Context.meta_term]), so [arity] counts the bound slots. *)
let abstract_metas ?(depth = 0) ~arity metas term =
  let count = List.length metas in
  let rec position meta index = function
    | [] -> None
    | other :: rest ->
        if Int.equal other meta then Some index
        else position meta (index + 1) rest
  in
  let rec go depth term =
    match term with
    | Term.Var index ->
        if index >= depth then Term.Var (index + count) else term
    | Term.Def _ | Term.Con _ | Term.Lit _ -> term
    | Term.Meta _ | Term.App _ -> (
        let head, arguments = spine term [] in
        let apply head arguments =
          List.fold_left
            (fun fn argument -> Term.App (fn, go depth argument))
            head arguments
        in
        match head with
        | Term.Meta meta -> (
            match position meta 0 metas with
            | Some index when List.length arguments >= arity ->
                apply
                  (Term.Var (depth + count - 1 - index))
                  (Context.drop arity arguments)
            | _ -> apply head arguments)
        | _ -> apply (go depth head) arguments)
    | Term.Lam (binder, body) -> Term.Lam (binder, go (depth + 1) body)
    | Term.Pi (binder, domain, body) ->
        Term.Pi
          ( Term.map_binder_terms (go depth) binder,
            go depth domain,
            go (depth + 1) body )
    | Term.Proj (record, field, projection) ->
        Term.Proj (go depth record, field, projection)
    | Term.Sort (Term.Universe level) ->
        Term.Sort (Term.Universe (go depth level))
    | Term.Sort (Term.Proposition level) ->
        Term.Sort (Term.Proposition (go depth level))
    | Term.Sort (Term.Strict level) -> Term.Sort (Term.Strict (go depth level))
    | Term.Sort
        ( Term.Omega _ | Term.Strict_omega _ | Term.Proposition_omega _
        | Term.Interval_universe | Term.Level_universe | Term.Size_universe ) ->
        term
  in
  go depth term

(* A term with the metavariables that are solved replaced by what they were
   solved to. Only what stands under such a metavariable is normalized. *)
let zonk ?(quote = Eval.quote) e (ctx : Session.ctx) term =
  let core = e.Session.core in
  let rec solved_receiver = function
    | Term.App (fn, _) ->
        Term.tick core;
        solved_receiver fn
    | Term.Meta meta -> Term.meta_solved core meta
    | _ -> false
  in
  let rec go level env term =
    match term with
    | Term.Var _ | Term.Def _ | Term.Con _ | Term.Lit _ -> term
    | Term.Meta _ | Term.App _ -> (
        match (fst (spine term []), term) with
        | Term.Meta meta, _ when Term.meta_solved core meta ->
            quote core level (Eval.eval core env term)
        | _, Term.App (fn, argument) ->
            Term.App (go level env fn, go level env argument)
        | _ -> term)
    | Term.Lam (binder, body) ->
        Term.Lam
          ( binder,
            go (level + 1)
              ({ Term.operand_raw = Term.VRigid (level, []) } :: env)
              body )
    | Term.Pi (binder, domain, body) ->
        Term.Pi
          ( Term.map_binder_terms (go level env) binder,
            go level env domain,
            go (level + 1)
              ({ Term.operand_raw = Term.VRigid (level, []) } :: env)
              body )
    | Term.Proj (record, _, _) when solved_receiver record ->
        (* Read the field together with its solved receiver. Reading
           only the receiver can strand a projection on a constructor
           whose erased parameters cannot be inferred in isolation. *)
        Term.tick core;
        quote core level (Eval.eval core env term)
    | Term.Proj (record, field, projection) ->
        Term.Proj (go level env record, field, projection)
    | Term.Sort (Term.Universe inner) ->
        Term.Sort (Term.Universe (go level env inner))
    | Term.Sort (Term.Proposition inner) ->
        Term.Sort (Term.Proposition (go level env inner))
    | Term.Sort (Term.Strict inner) ->
        Term.Sort (Term.Strict (go level env inner))
    | Term.Sort
        ( Term.Omega _ | Term.Strict_omega _ | Term.Proposition_omega _
        | Term.Interval_universe | Term.Level_universe | Term.Size_universe ) ->
        term
  in
  go ctx.level ctx.env term

(* The first application of an unsolved metavariable that [wanted] accepts,
   and how many binders it stands under. *)
let find_meta ?(charge = false) e wanted term =
  let rec go depth term =
    if charge then Term.tick e.Session.core;
    match term with
    | Term.Var _ | Term.Def _ | Term.Con _ | Term.Lit _
    | Term.Sort
        ( Term.Omega _ | Term.Strict_omega _ | Term.Proposition_omega _
        | Term.Interval_universe | Term.Level_universe | Term.Size_universe ) ->
        None
    | Term.Meta _ | Term.App _ -> (
        let head, arguments = spine term [] in
        match head with
        | Term.Meta meta
          when (not (Term.meta_solved e.Session.core meta))
               && wanted meta depth arguments ->
            Some (meta, term, depth, arguments)
        | _ ->
            List.fold_left
              (fun found argument ->
                match found with None -> go depth argument | found -> found)
              (match head with Term.Meta _ -> None | head -> go depth head)
              arguments)
    | Term.Lam (_, body) -> go (depth + 1) body
    | Term.Pi (_, domain, body) -> (
        match go depth domain with
        | None -> go (depth + 1) body
        | found -> found)
    | Term.Proj (record, _, _) -> go depth record
    | Term.Sort
        (Term.Universe level | Term.Proposition level | Term.Strict level) ->
        go depth level
  in
  go 0 term

(* The unsolved metavariables of [term], each once, in order. *)
let open_metas e term =
  let rec go found term =
    match term with
    | Term.Var _ | Term.Def _ | Term.Con _ | Term.Lit _
    | Term.Sort
        ( Term.Omega _ | Term.Strict_omega _ | Term.Proposition_omega _
        | Term.Interval_universe | Term.Level_universe | Term.Size_universe ) ->
        found
    | Term.Meta meta ->
        if Term.meta_solved e.Session.core meta || List.mem meta found then
          found
        else meta :: found
    | Term.App (left, right) | Term.Pi (_, left, right) ->
        go (go found left) right
    | Term.Lam (_, body)
    | Term.Proj (body, _, _)
    | Term.Sort (Term.Universe body | Term.Proposition body | Term.Strict body)
      ->
        go found body
  in
  List.rev (go [] term)
