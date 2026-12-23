(* The signature of a member that an applied module copies. *)

(* The body of a signature at the arguments for its first parameters. Use the
   checked argument syntax instead of quoting the normal form of
   a whole record for every member. Closed arguments can be shared, but
   free variables in local arguments must cross the remaining binders. *)
let substitute core ~shift arguments count term =
  let rec subst depth term =
    Term.tick core;
    Term.enter core;
    let result =
      match term with
      | Term.Var index when index >= depth ->
          (* Module parameters are supplied in telescope order. *)
          let argument = arguments.(count - 1 - (index - depth)) in
          if shift && depth > 0 then
            Quotation.map_variables ~lambda_annotations:true core
              (fun bound index -> Term.Var (bound + index + depth))
              argument
          else argument
      | Term.Var _ | Term.Def _ | Term.Con _ | Term.Meta _ | Term.Lit _
      | Term.Sort
          ( Term.Omega _ | Term.Strict_omega _ | Term.Proposition_omega _
          | Term.Interval_universe | Term.Level_universe | Term.Size_universe )
        ->
          term
      | Term.Lam (binder, body) ->
          (* A lambda may inherit the original Pi's tactic and transport
             levels. Neither belongs to the reclosed lambda's scope. *)
          Term.Lam (Context.context_binder binder, subst (depth + 1) body)
      | Term.Pi (binder, domain, body) ->
          Term.Pi
            ( Term.map_binder_terms (subst depth) binder,
              subst depth domain,
              subst (depth + 1) body )
      | Term.App (fn, argument) ->
          Term.App (subst depth fn, subst depth argument)
      | Term.Proj (record, field, projection) ->
          Term.Proj (subst depth record, field, projection)
      | Term.Sort (Term.Universe level) ->
          Term.Sort (Term.Universe (subst depth level))
      | Term.Sort (Term.Proposition level) ->
          Term.Sort (Term.Proposition (subst depth level))
      | Term.Sort (Term.Strict level) ->
          Term.Sort (Term.Strict (subst depth level))
    in
    Term.restore_depth core (Term.depth core - 1);
    result
  in
  subst 0 term

(* The signature after [count] parameters, if its binders are visible without
   reduction. *)
let specialized core ~shift arguments count type_ =
  let rec drop remaining = function
    | term when remaining = 0 ->
        Some (substitute core ~shift arguments count term)
    | Term.Pi (_, _, body) ->
        Term.tick core;
        drop (remaining - 1) body
    | _ -> None
  in
  drop count type_

(* Projection calls hide the module parameters. When a partially applied
   module copies a record module, the remaining parent parameters keep
   their original visibility for [open]. The record's own parameters
   remain hidden. Read only the binders, keeping the instantiated types
   and the receiver of the copied projection. *)
let inherit_visibility e token ~skip ~remaining telescope member =
  let rec copy skip remaining parent member =
    if remaining = 0 then member
    else (
      Term.tick e.Session.core;
      match (parent, member) with
      | Term.Pi (_, _, rest), _ when skip > 0 ->
          copy (skip - 1) remaining rest member
      | Term.Pi (binder, _, rest), Term.Pi (field, domain, body) ->
          let depth = Term.depth e.core in
          Term.enter e.core;
          let inner = copy 0 (remaining - 1) rest body in
          Term.restore_depth e.core depth;
          if field.visibility = binder.visibility && body == inner then member
          else
            Term.Pi
              ({ field with visibility = binder.visibility }, domain, inner)
      | _ ->
          Session.unsupported e token
            "a projection with a reduced parent telescope")
  in
  copy skip remaining telescope.Scope.closed_type member
