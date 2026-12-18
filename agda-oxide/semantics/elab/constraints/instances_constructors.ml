(* Count only explicit arguments. Constructor parameters are hidden,
   and implicit fields may be supplied or inserted. Every written explicit
   operand and every remaining explicit domain needs a separate field. *)
let written st (obligation : Session.constructor_obligation) =
  match obligation.constructor_operands with
  | Session.Written_constructor { operands; _ } ->
      List.fold_left
        (fun count (operand : Session.constructor_operand) ->
          Term.tick st;
          if operand.constructor_visibility = Term.Explicit then count + 1
          else count)
        0 operands
  | _ -> 0

let reject_incompatible e constructors =
  List.iter
    (fun (meta, (obligation : Session.constructor_obligation)) ->
      Term.tick e.Session.core;
      if Term.meta_solved e.core meta then
        let remaining, result = Metas.constructor_result e obligation in
        match result with
        | Term.VDef (data, _) when data >= 0 -> (
            match (Term.global e.core data).Term.definition with
            (* A rigid primitive or postulate cannot own a data constructor.
               A computed head can still become a datatype. *)
            | Term.Axiom | Term.Primitive (Term.Text_type _) ->
                raise Term.Mismatch
            | Term.Datatype _ ->
                let required = remaining + written e.core obligation in
                let owns id =
                  Term.tick e.core;
                  let info = Session.constructor_of e id in
                  info.Term.datatype = data && info.fields >= required
                in
                let candidates =
                  match obligation.constructor_operands with
                  | Session.Written_constructor { trial_candidates; _ } ->
                      trial_candidates
                  | _ -> obligation.constructor_candidates
                in
                if not (List.exists owns candidates) then raise Term.Mismatch
            | _ -> ())
        (* A type parameter cannot own a constructor. The signature's
           designated frozen metavariables stand for type parameters too. *)
        | Term.VRigid (level, [])
          when level >= 0 && level < obligation.constructor_ctx.level ->
            raise Term.Mismatch
        | Term.VFlex (meta, _) when Instances_candidates.rigid_blocker e meta ->
            raise Term.Mismatch
        | _ -> ())
    constructors
