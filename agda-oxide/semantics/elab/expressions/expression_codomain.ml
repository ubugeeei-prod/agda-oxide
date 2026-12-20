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
