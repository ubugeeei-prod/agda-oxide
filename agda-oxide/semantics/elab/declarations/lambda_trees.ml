(* The case tree of the auxiliary function that a pattern lambda becomes. *)

(* The function and its tree, once it has been checked by its clauses. *)
let checked (global : Term.global) =
  match global.definition with
  | Term.Function
      ({ Term.tree = Some tree; Term.constant = None; Term.builtin = None } as
       fn) ->
      Some (fn, tree)
  | _ -> None

(* Rewrite the terms at the leaves. Each is given with the number of binders
   above it. *)
let rec map_terms f inner = function
  | (Term.Unreachable | Term.Copattern _) as tree -> tree
  | Term.Body term -> Term.Body (f inner term)
  | Term.Bind rest -> Term.Bind (map_terms f (inner + 1) rest)
  | Term.Bound (term, rest) ->
      Term.Bound (f inner term, map_terms f (inner + 1) rest)
  | Term.Split ({ branches; _ } as split) ->
      let branch (fields, tree) = (fields, map_terms f (inner + fields) tree) in
      Term.Split
        { split with branches = Iarray.map (Option.map branch) branches }
  | Term.Split_literal { slot; cases; fallback } ->
      let case (key, tree) = (key, map_terms f inner tree) in
      Term.Split_literal
        {
          slot;
          cases = Iarray.map case cases;
          fallback = map_terms f inner fallback;
        }

(* Move a tree to another telescope: [slot] renames the variables that it
   splits, [offset] those that a split refines, and [rename_clause] terms. *)
let rename ~visit ~slot ~offset ~rename_clause =
  let rec rewrite inner tree =
    visit ();
    match tree with
    | Term.Unreachable -> Term.Unreachable
    | Term.Copattern _ as tree -> tree
    | Term.Body term -> Term.Body (rename_clause inner term)
    | Term.Bind rest -> Term.Bind (rewrite (inner + 1) rest)
    | Term.Bound (term, rest) ->
        Term.Bound (rename_clause inner term, rewrite (inner + 1) rest)
    | Term.Split { slot = split; data; branches; index_refinements } ->
        let index_refinements =
          Option.map
            (fun facts ->
              Iarray.mapi
                (fun ordinal refinements ->
                  visit ();
                  match Iarray.get branches ordinal with
                  | None -> []
                  | Some (fields, _) ->
                      let inner = inner + fields in
                      List.map
                        (fun (index, term) ->
                          (offset ~inner index, rename_clause inner term))
                        refinements)
                facts)
            index_refinements
        in
        let branches =
          Iarray.map
            (fun branch ->
              visit ();
              Option.map
                (fun (fields, branch) ->
                  (fields, rewrite (inner + fields) branch))
                branch)
            branches
        in
        Term.Split { slot = slot split; data; branches; index_refinements }
    | Term.Split_literal { slot = split; cases; fallback } ->
        let cases =
          Iarray.map (fun (key, branch) -> (key, rewrite inner branch)) cases
        in
        Term.Split_literal
          { slot = slot split; cases; fallback = rewrite inner fallback }
  in
  rewrite
