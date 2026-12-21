(* If the result of [f] at a fresh binder agrees with the result
   at an outer variable [x], the inferred codomain is constant.
   Only drop the final argument of an unsolved type family with an
   outer application at [x]. Retry the original equation afterwards. *)
let constant_codomain (e : Session.state) (ctx : Session.ctx)
    (g : Session.generalization) m endpoint =
  let st = e.core in
  let witness (o : Session.obligation) =
    Term.tick st;
    o.obligation_ctx.level = ctx.level
    &&
    match Eval.force st o.obligation_meta with
    | Term.VFlex (h, Term.EApp a :: rest)
      when h = m && Rename.full_context ctx.level (Eval.observed_spine st rest)
      -> (
        match
          ( Eval.force st (Eval.force_operand st a),
            Eval.force st o.obligation_type )
        with
        | Term.VFlex (id, args), Term.VSort (Term.VUniverse _) ->
            id = endpoint
            && Rename.full_context ctx.level (Eval.observed_spine st args)
        | _ -> false)
    | _ -> false
  in
  if
    List.exists
      (fun (_, x, _) ->
        Term.tick st;
        match Eval.force st x with
        | Term.VFlex (id, _) -> id = endpoint
        | _ -> false)
      g.instances
    && List.exists witness e.obligations
  then (
    let rec keep n @ local =
      Term.tick st;
      if n = 0 then exclave_ [ false ] else exclave_ true :: keep (n - 1)
    in
    Unify.narrow st m (ctx.level + 1) (keep ctx.level) (fun x -> x);
    Term.meta_solved st m)
  else false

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
           && Rename.full_context level (Eval.observed_spine st args) ->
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
    && Rename.full_context ctx.level (Eval.observed_spine st args)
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
               && Rename.full_context q.level (Eval.observed_spine st spine) ->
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
  let full args = Rename.full_context ctx.level (Eval.observed_spine st args) in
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
          when h >= g.mark
               && Rename.full_context n (Eval.observed_spine st args) ->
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
                  when h = m
                       && Rename.full_context n (Eval.observed_spine st args)
                  -> (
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

(* In a local signature a split can determine a later field of a record.
   Solve a hidden index such as [A.1] from an earlier projection before
   freezing it. Keep the original equation for conversion. *)
let projected_index (e : Session.state) held pending =
  let st = e.core in
  let retry (q : Term.postponed) =
    Term.tick st;
    if not q.guarded then
      match (Eval.force st q.left, Eval.force st q.right) with
      | Term.VFlex (m, args), (Term.VRigid (_, [ Term.EProj _ ]) as rhs)
      | (Term.VRigid (_, [ Term.EProj _ ]) as rhs), Term.VFlex (m, args)
        when m >= st.signature_mark
             && (not (Term.meta_frozen st m))
             && List.exists
                  (fun (h, _, _) ->
                    Term.tick st;
                    h = m)
                  held -> (
          let depth = st.depth in
          try
            match Rename.refined_solution ~fixed:true st m q.level args rhs with
            | Some { arity; body } -> ignore (Unify.install st m arity body)
            | None -> ()
          with Exit -> st.depth <- depth)
      | _ -> ()
  in
  if
    held <> [] && st.signature_mark > 0
    && st.call_inference = Term.Unique
    && st.operand_capture = None
    && not (Eval.rewriting_active st)
  then List.iter retry pending

(* A postponed equation on a carrier can expose an equation between
   levels when the carrier is solved. In [Σ (carrier A) B], for example,
   the domain of B and A can have separate implicit levels until the
   instance projection reduces. Keep just the directly applied level of
   each constrained carrier available for this retry. *)
let partition (e : Session.state) (ctx : Session.ctx) ~dependency variables =
  match Term.postponed e.core with
  | [] -> ([], variables)
  | pending ->
      let constrained = Session.Ids.create 8 in
      let side level value =
        let term = Eval.quote e.core level value in
        List.iter
          (fun m -> Session.Ids.replace constrained m ())
          (Generalized_dependencies.open_metas e term)
      in
      List.iter
        (fun (eq : Term.postponed) ->
          Term.tick e.core;
          side eq.level eq.left;
          side eq.level eq.right)
        pending;
      let levels = Session.Ids.create 4 in
      let hold_level level =
        match Eval.force e.core level with
        | Term.VFlex (id, args)
          when Rename.full_context ctx.level (Eval.observed_spine e.core args)
          ->
            Session.Ids.replace levels id ()
        | _ -> ()
      in
      List.iter
        (fun (m, _, ty) ->
          Term.tick e.core;
          if Session.Ids.mem constrained m then
            match Eval.force e.core ty with
            | Term.VSort (Term.VUniverse level) -> hold_level level
            | Term.VPi (_, _, body) -> (
                (* A postponed application of [Q : A → Set p] can
                   determine [p] only once [Q] itself is rigid. *)
                let result =
                  Eval.instantiate e.core body (Term.VRigid (ctx.level, []))
                in
                match Eval.force e.core result with
                | Term.VSort (Term.VUniverse level) -> hold_level level
                | _ -> ())
            | _ -> ())
        variables;
      (* A written variable remains rigid even when it names that level. *)
      let held, fixed =
        List.partition
          (fun (m, name, _) ->
            dependency name
            && (Session.Ids.mem constrained m || Session.Ids.mem levels m))
          variables
      in
      projected_index e held pending;
      (held, fixed)

(* When only levels remain, give postponed equations a chance to
   determine them before searching for a generalized instance.
   A candidate cannot choose a level for the enclosing parameter. *)
let wait_for_levels (e : Session.state) mark held =
  held <> []
  && e.constructor_obligations = []
  && List.exists
       (fun goal ->
         Term.tick e.core;
         goal.Session.instance_deferred && goal.instance_relevant
         && Metas.instance_meta goal >= mark)
       e.instance_obligations
  && List.for_all
       (fun (_, _, ty) ->
         Term.tick e.core;
         match ty with Term.VDef (id, []) -> id = Term.level_type | _ -> false)
       held

(* A bound p ⊔ a = a on an inherited level does not determine p.
   Keep the original hole open for the definition. Widening it over
   the generalized family would let its sort depend on the family. *)
let bounded_level st (ctx : Session.ctx) (m, _, ty) =
  let pair i x y =
    match (Eval.force st x, Eval.force st y) with
    | Term.VFlex (h, args), Term.VRigid (j, []) ->
        h = m && i = j
        && Rename.full_context ctx.level (Eval.observed_spine st args)
    | _ -> false
  in
  let bound a b =
    match (a, b) with
    | Term.VLevel (0, [ (x, 0); (y, 0) ]), Term.VRigid (i, [])
      when i < ctx.level ->
        pair i x y || pair i y x
    | _ -> false
  in
  let check (q : Term.postponed) =
    Term.tick st;
    (not q.guarded)
    &&
    let l = Eval.force st q.left and r = Eval.force st q.right in
    bound l r || bound r l
  in
  match Eval.force st ty with
  | Term.VDef (id, []) when id = Term.level_type ->
      List.exists check (Term.postponed st)
  | _ -> false

(* Retry can identify a hidden level with an earlier implicit level.
   Inherit the representative before widening open holes over the
   carrier. Otherwise the carrier's own sort can depend on itself. *)
let remaining (e : Session.state) (ctx : Session.ctx)
    (g : Session.generalization) held =
  let representative ((meta, name, ty) as entry) =
    Term.tick e.core;
    if not (Term.meta_solved e.core meta) then Some entry
    else
      match Eval.force e.core ty with
      | Term.VDef (id, []) when id = Term.level_type -> (
          let value = Session.eval e ctx (Context.meta_term ctx meta) in
          match Eval.force e.core value with
          | Term.VFlex (level, args)
            when level >= g.mark && level < meta
                 && (not (Term.meta_frozen e.core level))
                 && Rename.full_context ctx.level
                      (Eval.observed_spine e.core args) -> (
              (* A level has no further type dependencies. The existing
                 inheritance check also excludes known representatives. *)
              let before = g.created in
              Generalized_dependencies.inherit_dependencies e ctx g name
                [ level ];
              match g.created with
              | item :: tail when tail == before -> Some item
              | _ -> None)
          | _ -> None)
      | _ -> None
  in
  List.partition (bounded_level e.core ctx)
    (List.filter_map representative held)
