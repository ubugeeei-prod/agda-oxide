module Terms = Generalized_terms

(* Whether a metavariable is applied to distinct variables, listed from the
   innermost. *)
let rec context_arguments previous = function
  | [] -> true
  | Term.Var variable :: rest when variable < previous ->
      context_arguments variable rest
  | _ -> false

(* An occurrence of the metavariable on distinct variables, with the number
   of binders it stands under. A family can first occur at a repeated
   argument. Reuse an occurrence on distinct variables, including an
   application with fewer arguments that still represents the family. *)
let invertible_occurrence e (ctx : Session.ctx) term
    (meta, occurrence, depth, supplied) =
  if context_arguments (ctx.level + depth) supplied then (occurrence, depth)
  else
    let arity = List.length supplied in
    match
      Terms.find_meta ~charge:true e
        (fun other depth args ->
          other = meta
          && List.length args <= arity
          && context_arguments (ctx.level + depth) args)
        term
    with
    | Some (_, occurrence, depth, _) -> (occurrence, depth)
    | None -> (occurrence, depth)

(* A new metavariable that also takes [arguments], from the same place in
   the source as [meta]. *)
let wider_meta core meta ~arguments ~spine =
  let origin = Term.origin core in
  Term.set_origin core (Term.meta_origin core meta);
  let wider = Term.fresh_meta core in
  if Unify.default_level_arity core meta >= 0 then
    Term.mark_default_level core wider
      (List.length arguments + List.length spine);
  Term.set_origin core origin;
  wider

(* Solve the metavariable [meta] by a wider one, which is returned. *)
let widen core (ctx : Session.ctx) ~arguments meta (occurrence, depth) =
  let level = ctx.level + depth in
  let env =
    List.init depth (fun index ->
        { Term.operand_raw = Term.VRigid (level - 1 - index, []) })
    @ ctx.env
  in
  match Eval.eval core env occurrence with
  | Term.VFlex (found, spine) when Int.equal found meta ->
      let wider = wider_meta core meta ~arguments ~spine in
      let saved = Term.depth core in
      (try
         Unify.equate core level
           (Term.VFlex (meta, spine))
           (Term.VFlex (wider, arguments @ spine))
       with Term.Mismatch -> Term.restore_depth core saved);
      Some wider
  | _ -> None

(* Other metavariables that a signature leaves open, such as the level in
   [… → Set _], are solved later by the clauses, and their solutions may
   need the generalized arguments. Each is replaced by a new metavariable
   that takes those as well. A hole inherited from a forward declaration
   must retain its own telescope, including when it has been pruned. *)
let rescope e (ctx : Session.ctx) ~mark ~deferred generalized term =
  let core = e.Session.core in
  let outer meta = Eval.eval core ctx.env (Context.meta_term ctx meta) in
  let arguments =
    List.rev_map
      (fun meta -> Term.EApp { Term.operand_raw = outer meta })
      generalized
  in
  let rec go seen term =
    let term = Terms.zonk ~quote:Eval.quote_for_split e ctx term in
    let is_open meta _ _ =
      Term.meta_birth core meta >= mark
      && (not (List.mem meta generalized))
      && (not (List.mem meta seen))
      && not (Term.meta_frozen core meta)
    in
    match Terms.find_meta e is_open term with
    | None -> term
    | Some ((meta, _, _, _) as found) -> (
        match
          widen core ctx ~arguments meta
            (invertible_occurrence e ctx term found)
        with
        | Some wider -> go (wider :: meta :: seen) term
        | None -> go (meta :: seen) term)
  in
  go (List.map (fun (meta, _, _) -> meta) deferred) term
