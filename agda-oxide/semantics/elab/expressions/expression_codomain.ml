(* In a dependent elimination [F (first X F p)], computing [p] can
   run an entire proof even when [F] only stores its index. Rebuild the
   two checked calls in the original environment and let conversion
   demand their values. *)
let hidden core slot = function
  | Term.Var i -> i = slot
  | Term.App
      (Term.App (Term.App (Term.Meta m, Term.Var 2), Term.Var 1), Term.Var 0) ->
      m < core.Term.scope.completed_metas && Term.meta_solved core m
  | _ -> false

(* Inferring a family from a record can expose nested dependent pairs.
   Bound this scan independently of the size of their normal form and
   charge it to the caller even when the answer is inconclusive. *)
let ignores_projection core body =
  let limit = 4096 in
  let left = ref limit in
  let reads = Term.term_reads left 0 body in
  Term.charge core (limit - !left);
  reads land 1 = 0

let instantiate e ctx uses (closure : Term.closure) value =
  let core = e.Session.core in
  let ordinary () =
    let argument =
      if Term.codomain_needs_argument ?uses core closure then
        Session.argument_value e ctx value
      else Term.VDef (Term.erased, [])
    in
    Eval.instantiate core closure argument
  in
  match (closure.body, closure.env) with
  | ( Term.App (Term.Var 1, Term.Proj (Term.Var 0, _, _)),
      { Term.operand_raw = Term.VFlex (m, []) } :: _ )
    when e.point_split = None
         && core.operand_capture = None
         && core.call_inference = Term.Unique
         && core.faces.path < 0
         && not (Eval.rewriting_active core) -> (
      (* Checking a record can solve the family of its second field.
         For a constant family even computing the first field is unnecessary.
         Keep the checked argument in the application so an eventual
         demand for the second field still computes the record. *)
      match core.metas.(m).solution with
      | Some (Term.VLam (_, family)) when ignores_projection core family.body ->
          Eval.instantiate core family (Term.VDef (Term.erased, []))
      | _ -> ordinary ())
  | ( Term.App
        ( Term.Var 1,
          Term.App (Term.App (Term.App (Term.Def first, x), y), Term.Var 0) ),
      family :: _ :: _ )
    when e.point_split = None && hidden core 2 x && hidden core 1 y -> (
      match Eval.checked_proof Eval.engine core ctx.Context.env first value with
      | Null -> ordinary ()
      | This proof ->
          Term.enter core;
          let env = { Term.operand_raw = proof } :: closure.env in
          let index = Eval.checked_index Eval.engine core env first x y proof in
          let result = Eval.apply core (Eval.force_operand core family) index in
          core.depth <- core.depth - 1;
          result)
  | _ -> ordinary ()
