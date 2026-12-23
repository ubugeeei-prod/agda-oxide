(* The application of a function to a reflected interval lambda. *)

module Values = Reflection_values

let explicit_lambda (r : Tc_run.t) argument =
  match Values.view r argument with
  | Term.VCon (id, [ info; item ]) when id = r.kit.arg -> (
      let visibility, _ = Values.argument_mode r (Values.operand r info) in
      visibility = Term.Explicit
      &&
      match Values.view r (Values.operand r item) with
      | Term.VCon (id, _) -> id = r.kit.lam
      | _ -> false)
  | _ -> false

(* Unify the result of a function of type [type_] with [expected] when its
   domain and its result apply the same unsolved relation. *)
let settle_relation (r : Tc_run.t) ctx term type_ expected =
  let e = r.e in
  let core = e.core in
  match type_ with
  | Term.VPi (binder, domain, body) -> (
      match Eval.force core domain with
      | Term.VFlex (relation, Term.EApp _ :: Term.EApp _ :: _) -> (
          let result =
            Eval.instantiate core body (Term.VRigid (ctx.Context.level, []))
          in
          let mentions_argument () =
            Session.mentions e
              (Session.bind e ctx "" binder domain)
              ctx.level result
          in
          match Eval.force core result with
          | Term.VFlex (found, _)
            when found = relation && not (mentions_argument ()) ->
              Session.unify e ctx r.token result expected;
              ignore (Instances.resolve_index e term relation)
          | _ -> ())
      | _ -> ())
  | _ -> ()

(* An interval lambda must wait for the relation in a reversal.
   Use the result path to constrain its instance before reading the
   argument as an ordinary function. *)
let prepare_path (r : Tc_run.t) (ctx : Context.t) term type_ expected items =
  let e = r.e in
  match items with
  | [ argument ]
    when Option.is_some (Session.path_type e expected)
         && explicit_lambda r argument ->
      Instances.postponing e @@ fun () ->
      Term.set_origin e.core r.token;
      let term, type_ = Heads.insert_implicit e ctx term type_ in
      settle_relation r ctx term type_ expected;
      (term, type_)
  | _ -> (term, type_)
