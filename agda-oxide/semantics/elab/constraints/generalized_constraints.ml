module Terms = Generalized_terms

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

(* The open metavariables of the postponed equations. *)
let constrained_metas (e : Session.state) pending =
  let constrained = Session.Ids.create 8 in
  let add_side level value =
    List.iter
      (fun meta -> Session.Ids.replace constrained meta ())
      (Terms.open_metas e (Eval.quote e.core level value))
  in
  List.iter
    (fun (equation : Term.postponed) ->
      Term.tick e.core;
      add_side equation.level equation.left;
      add_side equation.level equation.right)
    pending;
  constrained

(* The open level of a carrier's universe, applied to the whole context. A
   postponed application of [Q : A → Set p] can determine [p] only once [Q]
   itself is rigid. *)
let carrier_level (e : Session.state) (ctx : Session.ctx) type_ =
  let core = e.core in
  let level_of = function
    | Term.VSort (Term.VUniverse level) -> (
        match Eval.force core level with
        | Term.VFlex (id, spine) when Terms.applies_context core ctx.level spine
          ->
            Some id
        | _ -> None)
    | _ -> None
  in
  match Eval.force core type_ with
  | Term.VPi (_, _, body) ->
      let variable = Term.VRigid (ctx.level, []) in
      level_of (Eval.force core (Eval.instantiate core body variable))
  | type_ -> level_of type_

(* A postponed equation on a carrier can expose an equation between
   levels when the carrier is solved. In [Σ (carrier A) B], for example,
   the domain of B and A can have separate implicit levels until the
   instance projection reduces. Keep just the directly applied level of
   each constrained carrier available for this retry. *)
let partition (e : Session.state) (ctx : Session.ctx) ~dependency variables =
  match Term.postponed e.core with
  | [] -> ([], variables)
  | pending ->
      let constrained = constrained_metas e pending in
      let levels = Session.Ids.create 4 in
      List.iter
        (fun (meta, _, type_) ->
          Term.tick e.core;
          if Session.Ids.mem constrained meta then
            Option.iter
              (fun level -> Session.Ids.replace levels level ())
              (carrier_level e ctx type_))
        variables;
      (* A written variable remains rigid even when it names that level. *)
      let is_held (meta, name, _) =
        dependency name
        && (Session.Ids.mem constrained meta || Session.Ids.mem levels meta)
      in
      let held, fixed = List.partition is_held variables in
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
        h = m && i = j && Terms.applies_context st ctx.level args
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
                 && Terms.applies_context e.core ctx.level args -> (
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
