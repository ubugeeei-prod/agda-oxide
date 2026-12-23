(* Whether [term] applies something to the field [field] of the variable
   [receiver] as one of its arguments. *)
let rec applies_to_field core receiver field projection = function
  | Term.App (_, Term.Proj (Term.Var v, index, id))
    when v = receiver && field = index && id = projection ->
      true
  | Term.App (fn, _) ->
      Term.tick core;
      applies_to_field core receiver field projection fn
  | _ -> false

(* The name of the explicit argument that a type takes after [count]. *)
let rec explicit_binder core count = function
  | Term.Pi (_, _, body) when count > 0 ->
      Term.tick core;
      explicit_binder core (count - 1) body
  | Term.Pi (b, _, _)
    when b.visibility = Term.Explicit && not (b.irrelevant || b.erased) ->
      Some b.name
  | _ -> None

(* The name of the next argument of a completed function applied to variables
   of the context, [count] of them outside the term. *)
let rec awaited_argument core size count = function
  | Term.App (fn, Term.Var index) when index >= 0 && index < size ->
      Term.tick core;
      awaited_argument core size (count + 1) fn
  | Term.Def id when id >= 0 && id < core.Term.scope.completed_globals -> (
      let global = Term.global core id in
      match global.definition with
      | Term.Function { tree = Some _; builtin = None; _ }
        when not global.sealed ->
          explicit_binder core count global.type_
      | _ -> None)
  | _ -> None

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
      let env =
        lazy
          (Term.charge core size;
           Eval.Identity_environment.make size)
      in
      let expose_argument arg =
        match arg with
        | Term.App (_, Term.Var v) when v = receiver -> (
            match awaited_argument core size 0 arg with
            | Some name ->
                let fn = Eval.eval core (Lazy.force env) arg in
                let body = Eval.apply core fn (Term.VRigid (size, [])) in
                let term = Eval.quote core (size + 1) body in
                (* The new binder shifts the receiver by one. *)
                if applies_to_field core (receiver + 1) field projection term
                then Term.Lam (Term.explicit name, term)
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
