module Terms = Generalized_terms

(* Types that the elaborator made for a dotted name inherit what is known
   of the variable before the dot. *)
let is_inherited_name name = String.contains name '.'

(* Settling here must not disturb a trial or a rewriting run. *)
let may_settle core =
  core.Term.operand_capture = None && not (Eval.rewriting_active core)

(* An equality parameter may inherit its type from a relation projected
   through a second record. The receiver stays rigid. Only its two
   endpoints can lose local binders, never arguments of the receiver. *)
let projected_endpoints (e : Session.state) (ctx : Session.ctx)
    (g : Session.generalization) level id x y =
  let st = e.core in
  let rec family skip = function
    | Term.Pi (_, _, body) when skip > 0 ->
        Term.tick st;
        family (skip - 1) body
    | Term.Pi (a, _, Term.Pi (b, _, Term.Sort (Term.Universe _))) ->
        not (a.irrelevant || a.erased || b.irrelevant || b.erased)
    | _ -> false
  in
  let endpoint operand =
    match Eval.force st (Eval.force_operand st operand) with
    | Term.VFlex (m, args)
      when Term.meta_birth st m >= g.mark
           && (not (st.metas.(m).kept || Term.meta_frozen st m))
           && Terms.applies_context st level args ->
        let rec keep i @ local =
          Term.tick st;
          if i = level then [] else exclave_ (i < ctx.level) :: keep (i + 1)
        in
        Unify.narrow st m level (keep 0) (fun x -> x);
        Term.meta_solved st m
    | _ -> false
  in
  match Session.Ids.find_opt e.session.fields id with
  | Some (data, i) -> (
      match Session.datatype_of e data with
      | Some info
        when info.record && info.defined
             && (not (Term.irrelevant_field info i))
             && (not
                   ((Term.global st data).sealed || (Term.global st id).sealed))
             && family (info.parameters + 2) (Term.global st id).type_ ->
          let first = endpoint x in
          endpoint y || first
      | _ -> false)
  | _ -> false

(* The inferred type of a dotted name, applied to the whole context. *)
let is_inherited_type (e : Session.state) (ctx : Session.ctx)
    (g : Session.generalization) meta spine =
  let core = e.core in
  meta >= g.mark
  && (not (Term.meta_frozen core meta))
  && Terms.applies_context core ctx.level spine
  && List.exists
       (fun (id, name, _) ->
         Term.tick core;
         meta = id && is_inherited_name name)
       g.created

(* Restrict the argument of a projected family to the outer context. *)
let restrict_argument (e : Session.state) (g : Session.generalization) level
    meta spine family argument =
  let core = e.core in
  match Eval.force core (Eval.force_operand core argument) with
  | Term.VFlex (id, arguments)
    when Term.meta_birth core id >= g.mark
         && (not core.metas.(id).kept)
         && Terms.applies_context core level arguments ->
      Unify.restrict_datatype_arguments
        ~projection:(Session.Ids.find_opt e.session.fields)
        core level meta spine family
  | _ -> false

let retry_carrier (e : Session.state) (ctx : Session.ctx) g
    (equation : Term.postponed) =
  let core = e.core and level = equation.level in
  let is_inherited = is_inherited_type e ctx g in
  Term.tick core;
  level > ctx.level && (not equation.guarded)
  &&
  match (Eval.force core equation.left, Eval.force core equation.right) with
  | ( Term.VFlex (meta, spine),
      (Term.VRigid (_, [ Term.EApp argument; Term.EProj _ ]) as family) )
  | ( (Term.VRigid (_, [ Term.EApp argument; Term.EProj _ ]) as family),
      Term.VFlex (meta, spine) )
    when level = ctx.level + 1 && is_inherited meta spine ->
      restrict_argument e g level meta spine family argument
  | ( Term.VFlex (meta, spine),
      Term.VRigid
        ( head,
          Term.EApp y
          :: Term.EApp x
          :: Term.EApp _
          :: Term.EProj (_, id)
          :: Term.EProj _ :: _ ) )
  | ( Term.VRigid
        ( head,
          Term.EApp y
          :: Term.EApp x
          :: Term.EApp _
          :: Term.EProj (_, id)
          :: Term.EProj _ :: _ ),
      Term.VFlex (meta, spine) )
    when head < ctx.level && is_inherited meta spine ->
      projected_endpoints e ctx g level id x y
  | _ -> false

(* In [op x y] with [x] generalized outside [y], the inferred carrier
   of [x] can be [M.F (?A M y)]. Restrict the fresh argument of the
   projected family before collecting the carrier's dependencies. *)
let projected_carrier (e : Session.state) (ctx : Session.ctx)
    (g : Session.generalization) =
  let core = e.core in
  if
    ctx.level > 0 && g.created <> [] && core.postponed <> [] && may_settle core
    && List.exists (retry_carrier e ctx g) core.postponed
  then (
    Metas.retry_equations e;
    Metas.settle e)

(* A family of types and the level of its universe, when that is open and
   applied to the whole context. *)
let open_family (e : Session.state) (ctx : Session.ctx)
    (g : Session.generalization) type_ =
  let core = e.core in
  match Eval.force core type_ with
  | Term.VPi (binder, domain, range)
    when binder.visibility = Term.Explicit
         && not (binder.erased || binder.irrelevant) -> (
      let variable = Term.VRigid (ctx.level, []) in
      match Eval.force core (Eval.instantiate core range variable) with
      | Term.VSort (Term.VUniverse (Term.VFlex (id, spine) as level))
        when id >= g.mark && Terms.applies_context core ctx.level spine ->
          Some (domain, level)
      | _ -> None)
  | _ -> None

(* Whether the obligation gives the type of [meta] in this context. *)
let is_type_of (e : Session.state) (ctx : Session.ctx) meta
    (obligation : Session.obligation) =
  let inner = obligation.obligation_ctx in
  inner.level = ctx.level && inner.bound == ctx.bound
  && (not obligation.obligation_irrelevant)
  &&
  match obligation.obligation_meta with
  | Term.VFlex (id, spine) ->
      id = meta && Terms.applies_context e.core ctx.level spine
  | _ -> false

(* A family inherited through an eta expansion can also occur as a
   direct implicit argument. Both occurrences have the same result
   universe. Link the levels while they are still open, before a join
   containing either one is abstracted into the telescope. *)
let inherited_families (e : Session.state) (ctx : Session.ctx)
    (g : Session.generalization) =
  let core = e.core in
  let link meta (domain, level) obligation =
    Term.tick core;
    if is_type_of e ctx meta obligation then
      match open_family e ctx g obligation.obligation_type with
      | Some (other, other_level)
        when Unify.convertible core ctx.level domain other ->
          Session.unify e ctx g.token level other_level
      | _ -> ()
  in
  let link_created (meta, name, type_) =
    Term.tick core;
    if is_inherited_name name && not (Term.meta_solved core meta) then
      match open_family e ctx g type_ with
      | None -> ()
      | Some family -> List.iter (link meta family) e.obligations
  in
  if
    core.operand_capture = None
    && not (Options.cumulativity e.options || Eval.rewriting_active core)
  then List.iter link_created g.created

(* Whether the metavariable stands for a variable the signature writes. *)
let is_written (e : Session.state) (g : Session.generalization) meta =
  List.exists
    (fun (_, value, _) ->
      Term.tick e.core;
      match Eval.force e.core value with
      | Term.VFlex (id, _) -> id = meta
      | _ -> false)
    g.instances

(* The type of the projections [fields] of a pending instance, read from
   its declared type. *)
let instance_field_type (e : Session.state) id fields =
  match Instances.find_instance e id with
  | Some instance
    when instance.instance_ctx.level = 0 && instance.instance_relevant ->
      Session.spine_type e instance.instance_goal instance.instance_meta fields
  | _ -> None

(* In [Σ (carrier A) B] the inferred domain of [B] may already be
   assigned to [carrier A]. Its own implicit level must agree with the
   sort of that projection before the telescope becomes rigid. Read the
   fields from the declared type of the pending instance. Search must
   still supply the receiver and check the original assignment. *)
let projected_levels (e : Session.state) (ctx : Session.ctx)
    (g : Session.generalization) =
  let core = e.core in
  let constrain (meta, name, type_) =
    Term.tick core;
    match Eval.force core type_ with
    | Term.VSort (Term.VUniverse level)
      when Term.meta_solved core meta && is_inherited_name name -> (
        match
          (Eval.force core level, Eval.force core (Term.VFlex (meta, [])))
        with
        | Term.VFlex (open_level, []), Term.VFlex (id, spine)
          when open_level >= g.mark && id >= g.mark
               && not
                    (Term.meta_frozen core open_level
                    || is_written e g open_level) -> (
            match List.rev spine with
            | Term.EProj _ :: _ as fields -> (
                match instance_field_type e id fields with
                | Some (Term.VSort (Term.VUniverse _) as inferred) ->
                    Session.unify e ctx g.token inferred type_
                | _ -> ())
            | _ -> ())
        | _ -> ())
    | _ -> ()
  in
  if
    ctx.level = 0
    && e.instance_obligations <> []
    && (not (Options.cumulativity e.options))
    && may_settle core
  then List.iter constrain g.created
