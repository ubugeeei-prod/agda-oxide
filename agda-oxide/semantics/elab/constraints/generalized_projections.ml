module Terms = Generalized_terms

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

(* In [op x y] with [x] generalized outside [y], the inferred carrier
   of [x] can be [M.F (?A M y)]. Restrict the fresh argument of the
   projected family before collecting the carrier's dependencies. *)
let projected_carrier (e : Session.state) (ctx : Session.ctx)
    (g : Session.generalization) =
  let st = e.core in
  let inherited m args =
    m >= g.mark
    && (not (Term.meta_frozen st m))
    && Terms.applies_context st ctx.level args
    && List.exists
         (fun (id, name, _) ->
           Term.tick st;
           m = id && String.contains name '.')
         g.created
  in
  let retry (q : Term.postponed) =
    Term.tick st;
    q.level > ctx.level && (not q.guarded)
    &&
    match (Eval.force st q.left, Eval.force st q.right) with
    | ( Term.VFlex (m, args),
        (Term.VRigid (_, [ Term.EApp a; Term.EProj _ ]) as rhs) )
    | ( (Term.VRigid (_, [ Term.EApp a; Term.EProj _ ]) as rhs),
        Term.VFlex (m, args) )
      when q.level = ctx.level + 1 && inherited m args -> (
        match Eval.force st (Eval.force_operand st a) with
        | Term.VFlex (h, spine)
          when Term.meta_birth st h >= g.mark
               && (not st.metas.(h).kept)
               && Terms.applies_context st q.level spine ->
            Unify.restrict_datatype_arguments
              ~projection:(Session.Ids.find_opt e.session.fields)
              st q.level m args rhs
        | _ -> false)
    | ( Term.VFlex (m, args),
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
        Term.VFlex (m, args) )
      when head < ctx.level && inherited m args ->
        projected_endpoints e ctx g q.level id x y
    | _ -> false
  in
  if
    ctx.level > 0 && g.created <> [] && st.postponed <> []
    && st.operand_capture = None
    && (not (Eval.rewriting_active st))
    && List.exists retry st.postponed
  then (
    Metas.retry_equations e;
    Metas.settle e)

(* Comparing two families can expose just the projections of their
   hidden record parameters. If every field agrees on fresh variables,
   eta gives an equation between the parameters themselves. Recover it
   before generalizing their levels independently. *)
let projected_records (e : Session.state) (g : Session.generalization) =
  let st = e.core in
  let ctx = g.outer in
  let full args = Terms.applies_context st ctx.level args in
  let rec field level left right =
    Term.tick st;
    match (left, right) with
    | Term.EProj (i, p) :: xs, Term.EProj (j, q) :: ys
      when i = j && p = q && full xs && full ys ->
        Some (i, p)
    | Term.EApp a :: xs, Term.EApp b :: ys when level > ctx.level -> (
        match
          ( Eval.force st (Eval.force_operand st a),
            Eval.force st (Eval.force_operand st b) )
        with
        | Term.VRigid (x, []), Term.VRigid (y, [])
          when x >= ctx.level && x < level && x = y ->
            field x xs ys
        | _ -> None)
    | _ -> None
  in
  let equation (q : Term.postponed) =
    Term.tick st;
    if q.guarded then None
    else
      match (Eval.force st q.left, Eval.force st q.right) with
      | Term.VFlex (m, xs), Term.VFlex (n, ys)
        when m <> n && m >= g.mark && n >= g.mark -> (
          match field q.level xs ys with
          | Some (i, p) -> Some (min m n, max m n, i, p)
          | None -> None)
      | _ -> None
  in
  let dependency m =
    List.find_map
      (fun (h, name, ty) ->
        Term.tick st;
        if h = m && String.contains name '.' then
          match Eval.force st ty with
          | Term.VDef (id, _) as t when id >= 0 -> Some (id, t)
          | _ -> None
        else None)
      g.created
  in
  let try_pair m n fields =
    let rec complete projections i =
      if i = Array.length projections then true
      else (
        Term.tick st;
        List.exists
          (fun (a, b, j, q) ->
            Term.tick st;
            a = m && b = n && i = j && projections.(i) = q)
          fields
        && complete projections (i + 1))
    in
    match (dependency m, dependency n) with
    | Some (id, t), Some (other, u) when id = other -> (
        let id = Option.value ~default:id (Session.record_origin e id) in
        match Session.datatype_of e id with
        | Some
            {
              Term.record = true;
              eta = true;
              defined = true;
              projections;
              irrelevant;
              _;
            }
          when Array.length projections > 0
               && (not (Array.exists Fun.id irrelevant))
               && complete projections 0 ->
            Unify.trial ~commit:true st (fun () ->
                Unify.equate st ctx.level t u;
                let value m = Session.eval e ctx (Context.meta_term ctx m) in
                Unify.equate st ctx.level (value m) (value n))
            = Unify.Fits
        | _ -> false)
    | _ -> false
  in
  if
    st.postponed <> [] && st.operand_capture = None
    && not (Options.cumulativity e.options || Eval.rewriting_active st)
  then
    let fields = List.filter_map equation st.postponed in
    if List.exists (fun (m, n, i, _) -> i = 0 && try_pair m n fields) fields
    then Metas.retry_equations e

(* A family inherited through an eta expansion can also occur as a
   direct implicit argument. Both occurrences have the same result
   universe. Link the levels while they are still open, before a join
   containing either one is abstracted into the telescope. *)
let inherited_families (e : Session.state) (ctx : Session.ctx)
    (g : Session.generalization) =
  let st = e.core in
  let n = ctx.level in
  let family ty =
    match Eval.force st ty with
    | Term.VPi (binder, domain, range)
      when binder.visibility = Term.Explicit
           && not (binder.erased || binder.irrelevant) -> (
        match
          Eval.force st (Eval.instantiate st range (Term.VRigid (n, [])))
        with
        | Term.VSort (Term.VUniverse (Term.VFlex (h, args) as level))
          when h >= g.mark && Terms.applies_context st n args ->
            Some (domain, level)
        | _ -> None)
    | _ -> None
  in
  let check (m, name, ty) =
    Term.tick st;
    if String.contains name '.' && not (Term.meta_solved st m) then
      match family ty with
      | None -> ()
      | Some (domain, level) ->
          List.iter
            (fun (o : Session.obligation) ->
              Term.tick st;
              if
                o.obligation_ctx.level = n
                && o.obligation_ctx.bound == ctx.bound
                && not o.obligation_irrelevant
              then
                match o.obligation_meta with
                | Term.VFlex (h, args)
                  when h = m && Terms.applies_context st n args -> (
                    match family o.obligation_type with
                    | Some (other, level')
                      when Unify.convertible st n domain other ->
                        Session.unify e ctx g.token level level'
                    | _ -> ())
                | _ -> ())
            e.obligations
  in
  if
    st.operand_capture = None
    && not (Options.cumulativity e.options || Eval.rewriting_active st)
  then List.iter check g.created

(* In [Σ (carrier A) B] the inferred domain of [B] may already be
   assigned to [carrier A]. Its own implicit level must agree with the
   sort of that projection before the telescope becomes rigid. Read the
   fields from the declared type of the pending instance. Search must
   still supply the receiver and check the original assignment. *)
let projected_levels (e : Session.state) (ctx : Session.ctx)
    (g : Session.generalization) =
  let st = e.core in
  let written h =
    List.exists
      (fun (_, value, _) ->
        Term.tick st;
        match Eval.force st value with
        | Term.VFlex (id, _) -> id = h
        | _ -> false)
      g.instances
  in
  let constrain (meta, name, ty) =
    Term.tick st;
    match Eval.force st ty with
    | Term.VSort (Term.VUniverse level)
      when Term.meta_solved st meta && String.contains name '.' -> (
        match (Eval.force st level, Eval.force st (Term.VFlex (meta, []))) with
        | Term.VFlex (h, []), Term.VFlex (id, spine)
          when h >= g.mark && id >= g.mark
               && not (Term.meta_frozen st h || written h) -> (
            match List.rev spine with
            | Term.EProj _ :: _ as fields -> (
                match Instances.find_instance e id with
                | Some o when o.instance_ctx.level = 0 && o.instance_relevant
                  -> (
                    match
                      Session.spine_type e o.instance_goal o.instance_meta
                        fields
                    with
                    | Some (Term.VSort (Term.VUniverse _) as inferred) ->
                        Session.unify e ctx g.token inferred ty
                    | _ -> ())
                | _ -> ())
            | _ -> ())
        | _ -> ())
    | _ -> ()
  in
  if
    ctx.level = 0
    && e.instance_obligations <> []
    && (not (Options.cumulativity e.options))
    && st.operand_capture = None
    && not (Eval.rewriting_active st)
  then List.iter constrain g.created
