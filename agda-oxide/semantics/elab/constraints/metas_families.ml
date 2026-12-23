(* A type pruned to the outer context may have been checked under a
   hidden binder as well. Match its universe with the outer assignment
   before both levels become independent generalized arguments. *)
let link_outer_sort (e : Session.state) (ctx : Session.ctx) token meta args
    type_ =
  match Eval.force e.core type_ with
  | Term.VSort (Term.VUniverse _) as sort
    when (not (Options.cumulativity e.options))
         && Rename.full_context ctx.level (Eval.observed_spine e.core args) ->
      List.iter
        (fun (o : Session.obligation) ->
          Term.tick e.core;
          if o.obligation_ctx.level = ctx.level then
            match Eval.force e.core o.obligation_meta with
            | Term.VFlex (h, spine)
              when h = meta
                   && Rename.full_context ctx.level
                        (Eval.observed_spine e.core spine) -> (
                match Eval.force e.core o.obligation_type with
                | Term.VSort (Term.VUniverse _) as outer ->
                    Session.unify e ctx token sort outer
                | _ -> ())
            | _ -> ())
        e.obligations
  | _ -> ()

(* A local map can return a function into a family which is still
   waiting for its argument. The earlier family obligation already
   supplies the codomain sort. Compare both applications under the
   same fresh variable before using the ordinary function sort rule. *)
let family_level e ctx solution level family signature =
  let st = e.Session.core and n = ctx.Context.level in
  match (Eval.force st solution, Eval.force st signature) with
  | Term.VPi (binder, domain, body), Term.VPi (parameter, input, range)
    when binder.visibility = Term.Explicit
         && parameter.visibility = Term.Explicit
         && (not
               (binder.erased || binder.irrelevant || parameter.erased
              || parameter.irrelevant))
         && Unify.convertible st n domain input -> (
      let x = Term.VRigid (n, []) in
      match
        ( Eval.force st (Eval.instantiate st range x),
          Session.type_of e ctx domain )
      with
      | ( Term.VSort (Term.VUniverse _ as codomain),
          Some (Term.VSort (Term.VUniverse _ as domain)) )
        when Unify.convertible st (n + 1)
               (Eval.instantiate st body x)
               (Eval.apply st family x) -> (
          match Unify.pi_sort st n domain codomain with
          | Term.VUniverse known -> Unify.try_equate st n level known
          | _ -> false)
      | _ -> false)
  | _ -> false

(* A family argument of type [A → Set ℓ] can be solved to
   [λ x → ?B Γ x]. The obligation supplies the type of the entire
   family only when the application preserves every slot in order. *)
let eta_family_type (e : Session.state) (ctx : Session.ctx)
    (o : Session.obligation) meta body =
  let st = e.core in
  let n = ctx.level in
  Term.tick st;
  match o.obligation_meta with
  | Term.VFlex (_, args)
    when o.obligation_ctx.bound == ctx.bound
         && (not o.obligation_irrelevant)
         && Rename.full_context n (Eval.observed_spine st args)
         && not (Eval.rewriting_active st) -> (
      match Eval.force st o.obligation_type with
      | Term.VPi (binder, _, result)
        when binder.visibility = Term.Explicit
             && not (binder.erased || binder.irrelevant) -> (
          let x = Term.VRigid (n, []) in
          match Eval.force st (Eval.instantiate st body x) with
          | Term.VFlex (h, spine)
            when h = meta
                 && Rename.full_context (n + 1) (Eval.observed_spine st spine)
            -> (
              match Eval.force st (Eval.instantiate st result x) with
              | Term.VSort (Term.VUniverse _) -> Some (n, o.obligation_type)
              | _ -> None)
          | _ -> None)
      | _ -> None)
  | _ -> None
