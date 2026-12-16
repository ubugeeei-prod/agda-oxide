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
      List.iter
        (fun (m, _, ty) ->
          Term.tick e.core;
          if Session.Ids.mem constrained m then
            match Eval.force e.core ty with
            | Term.VSort (Term.VUniverse level) -> (
                match Eval.force e.core level with
                | Term.VFlex (id, args)
                  when Rename.full_context ctx.level
                         (Eval.observed_spine e.core args) ->
                    Session.Ids.replace levels id ()
                | _ -> ())
            | _ -> ())
        variables;
      (* A written variable remains rigid even when it names that level. *)
      List.partition
        (fun (m, name, _) ->
          dependency name
          && (Session.Ids.mem constrained m || Session.Ids.mem levels m))
        variables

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
  List.filter_map representative held
