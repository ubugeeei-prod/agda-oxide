(* Under [with r .field], the endpoint [use (f r)] can hide
   [r .field] until the last argument of [f] arrives. Only expose
   one explicit binder of a completed, transparent definition with
   variable arguments. The ordinary abstraction must still replay
   against the original endpoint before any branch is checked. *)
let expose core size needles endpoint =
  match needles with
  | [| Term.Proj (Term.Var receiver, field, projection) |]
    when receiver >= 0 && receiver < size
         && core.Term.operand_capture = None
         && not (Eval.rewriting_active core) ->
      let rec reveals = function
        | Term.App (_, Term.Proj (Term.Var v, index, id))
          when v = receiver + 1 && field = index && id = projection ->
            true
        | Term.App (fn, _) ->
            Term.tick core;
            reveals fn
        | _ -> false
      in
      let rec binder count = function
        | Term.Pi (_, _, body) when count > 0 ->
            Term.tick core;
            binder (count - 1) body
        | Term.Pi (b, _, _)
          when b.visibility = Term.Explicit && not (b.irrelevant || b.erased) ->
            Some b.name
        | _ -> None
      in
      let rec partial count = function
        | Term.App (fn, Term.Var index) when index >= 0 && index < size ->
            Term.tick core;
            partial (count + 1) fn
        | Term.Def id when id >= 0 && id < core.scope.completed_globals -> (
            let global = Term.global core id in
            match global.definition with
            | Term.Function { tree = Some _; builtin = None; _ }
              when not global.sealed ->
                binder count global.type_
            | _ -> None)
        | _ -> None
      in
      let env =
        lazy
          (Term.charge core size;
           Eval.Identity_environment.make size)
      in
      let expose_argument arg =
        match arg with
        | Term.App (_, Term.Var v) when v = receiver -> (
            match partial 0 arg with
            | Some name ->
                let fn = Eval.eval core (Lazy.force env) arg in
                let body = Eval.apply core fn (Term.VRigid (size, [])) in
                let term = Eval.quote core (size + 1) body in
                if reveals term then Term.Lam (Term.explicit name, term)
                else arg
            | None -> arg)
        | _ -> arg
      in
      let head, args = Term.spine_view [] endpoint in
      List.fold_left
        (fun f x ->
          Term.tick core;
          Term.App (f, expose_argument x))
        head args
  | _ -> endpoint

let unsupported e token =
  Session.unsupported e token
    "rewrite or with in a clause that binds an interval variable for a path"

(* Apply later arguments before abstraction. In [f i x with P x]
   the endpoint [P] must become [P x] for the split to refine it. *)
let faces (e : Session.state) (p : Session.problem) ctx token second needles
    quote =
  List.map
    (fun boundary ->
      if not (List.mem boundary.Session.interval_slot second) then
        unsupported e token;
      let prepare endpoint =
        let value = Clauses.apply_endpoint e p ctx boundary endpoint in
        (value, ref (expose e.core ctx.Context.level needles (quote value)))
      in
      (boundary.interval_slot, prepare boundary.at_zero, prepare boundary.at_one))
    p.boundaries
