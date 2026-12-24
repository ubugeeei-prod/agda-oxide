module Terms = Generalized_terms

(* A level that the type of a generalizable variable leaves open, made since
   [mark], as a metavariable over the variables of [outer] alone. One made
   under a binder of the type is first restricted to those. *)
let open_level e (outer : Session.ctx) mark obligation =
  match
    ( Eval.force e.Session.core obligation.Session.obligation_meta,
      Eval.force e.core obligation.obligation_type )
  with
  | Term.VFlex (meta, spine), Term.VDef (id, [])
    when meta >= mark && id = Term.level_type -> (
      if List.length spine = outer.level then Some (meta, outer.level)
      else
        let restricted = Session.eval e outer (Session.fresh_meta e outer) in
        let depth = Term.depth e.core in
        (try
           Unify.equate e.core obligation.obligation_ctx.level
             obligation.obligation_meta restricted
         with Term.Mismatch -> Term.restore_depth e.core depth);
        match
          ( Eval.force e.core restricted,
            Eval.force e.core obligation.obligation_meta )
        with
        | Term.VFlex (fresh, spine), Term.VFlex (found, _)
          when Int.equal fresh found ->
            Some (fresh, List.length spine)
        | _ -> None)
  | _ -> None

let bound_arity (ctx : Session.ctx) =
  List.fold_left
    (fun count bound -> if bound then count + 1 else count)
    0 ctx.bound

(* In [cong f eq], solving the type of [f] prunes the implicit
   codomain to the outer scope. Its universe level was also inserted
   under [eq] and must follow the codomain out. Only restrict an
   actual level argument, never an arbitrary level expression. *)
let restrict_sort e ctx (g : Session.generalization) type_ =
  let core = e.Session.core in
  let restrict level obligation =
    Term.tick core;
    match Eval.force core obligation.Session.obligation_meta with
    | Term.VFlex (found, _) when found = level ->
        open_level e ctx g.mark obligation
    | _ -> None
  in
  match Eval.force core type_ with
  | Term.VSort (Term.VUniverse value) -> (
      match Eval.force core value with
      | Term.VFlex (level, _) when level >= g.mark ->
          ignore (List.find_map (restrict level) e.obligations)
      | _ -> ())
  | _ -> ()

(* Whether a spine lists the bound slots of a scope, the innermost first. *)
let rec lists_bound_slots core level bound arguments =
  Term.tick core;
  match (bound, arguments) with
  | [], [] -> true
  | false :: bound, _ -> lists_bound_slots core (level - 1) bound arguments
  | true :: bound, Term.EApp { operand_raw = Term.VRigid (slot, []) } :: rest ->
      slot = level - 1 && lists_bound_slots core slot bound rest
  | _ -> false

(* A pruned index under a later binder may still have the exact
   accessible spine of an outer split. Reject projections and aliases. *)
let same_scope core (ctx : Session.ctx) (origin : Session.ctx) spine =
  let arity = List.length spine and extra = origin.level - ctx.level in
  arity = ctx.level
  || Context.drop extra origin.bound == ctx.bound
     && arity = bound_arity ctx
     && (extra = 0
        || Context.drop extra origin.telescope == ctx.telescope
           && lists_bound_slots core ctx.level ctx.bound
                (Eval.observed_spine core spine))

(* The arity and type that an obligation gives a metavariable, when the type
   makes sense in the signature's own context. *)
let type_from_obligation e (ctx : Session.ctx) (g : Session.generalization) meta
    obligation =
  let core = e.Session.core in
  let level = obligation.Session.obligation_ctx.level in
  let type_ = obligation.obligation_type in
  match Eval.force core obligation.obligation_meta with
  | Term.VFlex (found, spine)
    when Int.equal found meta && level >= ctx.level
         && same_scope core ctx obligation.obligation_ctx spine ->
      if level > ctx.level then restrict_sort e ctx g type_;
      if Term.free_in_prefix (level - ctx.level) (Eval.quote core level type_)
      then None
      else (
        (* Aliasing an implicit carrier also links its universe. *)
        Metas.link_outer_sort e ctx g.token meta spine type_;
        Some (List.length spine, type_))
  | Term.VLam (_, body) when level = ctx.level ->
      Metas.eta_family_type e ctx obligation meta body
  | _ -> None

let is_known (g : Session.generalization) meta =
  List.exists (fun (other, _, _) -> Int.equal other meta) g.created

(* Generalize the metavariables made for the signature, with those that
   their types leave open. Agda names the [k]th of them after the variable:
   [xs.n.1]. *)
let rec take e (ctx : Session.ctx) (g : Session.generalization) parent count =
  function
  | [] -> ()
  | meta :: rest when meta < g.mark || is_known g meta ->
      take e ctx g parent count rest
  | meta :: rest -> (
      match List.find_map (type_from_obligation e ctx g meta) e.obligations with
      | None -> take e ctx g parent count rest
      | Some (_, type_)
        when !(e.size_constraints) <> []
             && Option.is_some (Sizes.size_type e type_)
             && Sizes.constrained e meta ->
          take e ctx g parent count rest
      | Some (arity, type_) ->
          let name = parent ^ "." ^ string_of_int (count + 1) in
          Session.keep_meta_type e meta ~level:ctx.level ~arity type_;
          Session.Ids.replace e.session.meta_names meta name;
          g.created <- (meta, name, type_) :: g.created;
          take e ctx g name 0
            (Terms.open_metas e (Session.quote_type e ctx type_));
          take e ctx g parent (count + 1) rest)

(* A variable solved to a term with open metavariables passes them on, as
   in Agda: in [Any P ⊆ Any Q] with [Q : Pred V q], [V] becomes [Key × V′]
   for the implicit [V′] of [Any], which is generalized as well. Only a
   metavariable made for this signature over its context alone and of a
   known type is taken, with the metavariables its type leaves open.

   A solved variable can reveal several indices in a different order
   from the applications that introduced them. Generalize the inherited
   indices by creation order before sorting their type dependencies. *)
let inherit_dependencies e (ctx : Session.ctx) (g : Session.generalization)
    parent metas =
  take e ctx g parent 0
    (match metas with [] | [ _ ] -> metas | _ -> List.sort Int.compare metas)

(* The metavariables that the solved variables pass on. *)
let inherit_open_metas e (ctx : Session.ctx) (g : Session.generalization) =
  let created = g.created in
  (* Let a solved carrier introduce its parameters in creation order
     before collecting any remaining levels from their joins. *)
  let levels, others =
    List.partition
      (function _, _, Term.VDef (id, []) -> id = Term.level_type | _ -> false)
      (List.rev created)
  in
  List.iter
    (fun (meta, name, _) ->
      if Term.meta_solved e.Session.core meta then
        inherit_dependencies e ctx g name
          (Terms.open_metas e (Terms.zonk e ctx (Context.meta_term ctx meta))))
    (others @ levels);
  (* Knowing the inherited codomain's sort can now determine the level
     of the whole function type. Do this before freezing the variables. *)
  if g.created != created then Metas.settle e
