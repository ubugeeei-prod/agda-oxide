(* The arguments of a macro: which binders take them, and how each is quoted
   when the elaborator checks it. *)

(* The binders of a macro, the last one first. Expose closed aliases at
   the head of the telescope. In [Name → Tactic] the final hole is inside
   [Tactic]. Keep argument domains as written, since an alias for [Name] or
   [Term] does not request quotation. *)
let rec telescope (e : Session.state) skip reversed = function
  | Term.Def id -> (
      Term.tick e.core;
      match Term.global e.core id with
      | {
       Term.sealed = false;
       definition =
         Term.Function { Term.tree = Some (Term.Body body); builtin = None; _ };
       _;
      } ->
          telescope e skip reversed body
      | _ -> reversed)
  | Term.Pi (_, _, codomain) when skip > 0 ->
      telescope e (skip - 1) reversed codomain
  | Term.Pi (binder, domain, codomain) ->
      telescope e 0 ((binder, domain) :: reversed) codomain
  | _ -> reversed

(* [quoteTerm] of an argument. *)
let quoted_term (r : Tc_run.t) tree ctx expected =
  let e = r.e in
  let term, type_ = Expression.infer_tree e ctx tree in
  if Tc_run.settles e && e.obligations <> [] then
    Metas.settle_pending ~defer:true e;
  let reflected, reflected_type =
    Quotation.quote_term
      ~withhold:(fun () ->
        Session.quote e ctx
          (Tc_run.withhold r ctx (Session.eval e ctx term) (lazy type_)))
      e ctx r.token term type_
  in
  Session.unify e ctx r.token reflected_type expected;
  reflected

(* [quote] of an argument. *)
let quoted_name (r : Tc_run.t) name ctx expected =
  let literal, type_ = Heads.name_literal r.e ctx r.token name in
  Session.unify r.e ctx r.token type_ expected;
  Term.Lit literal

let rec pair_lambda (expr : Parse.expr) =
  match expr.form with
  | Parse.Paren inner -> pair_lambda inner
  | Parse.Lambda
      ({ pattern = Some _; visibility = Explicit; type_ = None; _ } :: _, _) ->
      Some expr
  | _ -> None

(* A macro can determine both ends of a function through checkType
   on its hole. Checking a pair pattern too soon would fix the
   result family using projections of the input. *)
let check_pair_lambda e expr ctx expected =
  if Expression.waits_for_telescope e ctx expected then
    Expression.postpone_lambda e ctx expr expected
  else Expression.check e ctx expr expected

(* The argument for a binder of the macro, quoted as its domain asks. *)
let quoting (r : Tc_run.t) (domain : Term.term) (argument : Operators.argument)
    =
  let e = r.e in
  let checked_by check = { argument with arg_checker = Some check } in
  let is_builtin name =
    match domain with
    | Term.Def found -> Session.builtin e name = Some found
    | _ -> false
  in
  if is_builtin "AGDATERM" then checked_by (quoted_term r argument.arg_tree)
  else
    match argument.arg_tree with
    | Mixfix.Leaf name when is_builtin "QNAME" ->
        checked_by (quoted_name r name)
    | _ when is_builtin "QNAME" ->
        Session.fail e r.token "quote: not a defined name"
    | Mixfix.Leaf atom -> (
        match pair_lambda atom with
        | Some lambda -> checked_by (check_pair_lambda e lambda)
        | None -> argument)
    | _ -> argument

(* Agda's [insertImplicit]: a hidden binder that no argument names is
   skipped; an argument that fits no binder ends the macro's arguments. *)
let rec split (r : Tc_run.t) binders (trees : Parse.expr Mixfix.tree list) taken
    =
  match (binders, trees) with
  | [], _ | _, [] -> (List.rev taken, trees)
  | ((binder : Term.binder), domain) :: rest, tree :: later -> (
      let argument = Operators.argument_of r.e tree in
      let fits =
        argument.arg_visibility = binder.visibility
        &&
        match argument.arg_name with
        | None -> true
        | Some name -> String.equal name binder.name
      in
      if fits then split r rest later (quoting r domain argument :: taken)
      else
        match binder.visibility with
        | Term.Explicit -> (List.rev taken, trees)
        | Term.Implicit | Term.Instance -> split r rest trees taken)

(* Resolve instances for callback projections and constructor arguments.
   Replay only queues started by the macro application. *)
let settle_arguments (e : Session.state) arguments =
  if
    e.instance_obligations <> []
    && Tc_run.settles e
    && not (Eval.rewriting_active e.core)
  then
    if e.constructor_obligations <> [] then Metas.settle_pending ~defer:true e
    else if arguments <> [] then ignore (Metas.settle_instances e)
