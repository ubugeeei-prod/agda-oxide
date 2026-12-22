(* The variables of a context of [level] slots that a term mentions. *)
let free_variables level term =
  (* The accumulator only grows. After a complete visit, every slot of
     this application at this binder depth is already in the result.
     Keep a bounded table for large terms with shared subexpressions. *)
  let seen = ref [||] and left = ref 512 in
  let rec go depth found term =
    match term with
    | Term.App _ when !left = 0 -> (
        if Array.length !seen = 0 then seen := Array.make 4096 Null;
        let slot = Hashtbl.hash_param 20 32 term lxor depth land 4095 in
        match !seen.(slot) with
        | This (d, t) when d = depth && t == term -> found
        | _ ->
            let found = visit depth found term in
            !seen.(slot) <- This (depth, term);
            found)
    | Term.App _ ->
        decr left;
        visit depth found term
    | _ -> visit depth found term
  and visit depth found = function
    | Term.Var index ->
        if index >= depth then
          let variable = level - 1 - (index - depth) in
          if List.mem variable found then found else variable :: found
        else found
    | Term.Def _ | Term.Con _ | Term.Meta _ | Term.Lit _ -> found
    | Term.Lam (_, body) -> go (depth + 1) found body
    | Term.Pi (binder, domain, body) ->
        let found =
          match binder.Term.tactic with
          | Some tactic -> go depth found tactic
          | None -> found
        in
        let found =
          match binder.transport_levels with
          | Term.Open_levels (d, c) -> go depth (go depth found d) c
          | _ -> found
        in
        go (depth + 1) (go depth found domain) body
    | Term.App (fn, argument) -> go depth (go depth found fn) argument
    | Term.Proj (record, _, _) -> go depth found record
    | Term.Sort
        (Term.Universe level | Term.Proposition level | Term.Strict level) ->
        go depth found level
    | Term.Sort
        ( Term.Omega _ | Term.Strict_omega _ | Term.Proposition_omega _
        | Term.Interval_universe | Term.Level_universe | Term.Size_universe ) ->
        found
  in
  go 0 [] term
