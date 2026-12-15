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
