(* Applying a macro: quoting its arguments and running it on its goal. *)

module Runs = Hole_runs

(* Only recognize an explicit request to block on the inferred goal.
   Follow the initial binds without executing any other TC operations.
   A tactic that rejects a flexible goal must not see its later solution. *)
let blocks_on_goal (r : Reflection_values.run) ctx tactic hole target =
  let core = r.e.core in
  let operation = Runs.operation r in
  let reflected meta =
    Session.eval r.e ctx
      (Term.App
         ( Term.App (Term.Con r.kit.meta, Term.Lit (Term.Metavariable meta)),
           Term.Con r.kit.nil ))
  in
  let rec blocked fuel computation =
    if fuel = 0 then false
    else
      match operation computation with
      | Some "AGDATCMBIND", [ _; _; _; _; first; _ ] -> blocked (fuel - 1) first
      | Some "AGDATCMBLOCK", [ _; _; blocker ] ->
          Runs.is_blocker r (Reflection_values.view r blocker) target
      | _ -> false
  in
  let h = reflected hole in
  match operation (Eval.apply_tactic core ctx.Context.env tactic h) with
  | Some "AGDATCMWITHNORMALISATION", [ _; _; flag; body ]
    when Reflection_queries.boolean r flag -> (
      match operation body with
      | Some "AGDATCMBIND", [ _; _; _; _; first; next ] -> (
          match operation first with
          | Some "AGDATCMINFERTYPE", [ arg ] when arg == h ->
              blocked 8 (Eval.apply core next (reflected target))
          | _ -> false)
      | _ -> false)
  | _ -> false

(* A metavariable applied to further arguments would need those
   arguments in its reflected spine. Only handle the original hole. *)
let bare_goal (e : Session.state) target spine =
  List.for_all (function Term.EApp _ -> true | _ -> false) spine
  && List.exists
       (fun (o : Session.obligation) ->
         Term.tick e.core;
         match o.obligation_meta with
         | Term.VFlex (m, args) when m = target ->
             List.compare_lengths spine args = 0
         | _ -> false)
       e.obligations

(* Whether solutions are neither being tried nor captured, so that waiting
   constraints can be settled for good. *)
let settles (e : Session.state) =
  e.core.solution_trail = None && e.core.operand_capture = None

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
let quoted_term (r : Reflection_values.run) tree ctx expected =
  let e = r.e in
  let term, type_ = Expression.infer_tree e ctx tree in
  if settles e && e.obligations <> [] then Metas.settle_pending ~defer:true e;
  let reflected, reflected_type =
    Quotation.quote_term
      ~withhold:(fun () ->
        Session.quote e ctx
          (Reflection_values.withhold r ctx (Session.eval e ctx term)
             (lazy type_)))
      e ctx r.token term type_
  in
  Session.unify e ctx r.token reflected_type expected;
  reflected

(* [quote] of an argument. *)
let quoted_name (r : Reflection_values.run) name ctx expected =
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
let quoting (r : Reflection_values.run) (domain : Term.term)
    (argument : Operators.argument) =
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
let rec split (r : Reflection_values.run) binders
    (trees : Parse.expr Mixfix.tree list) taken =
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
    && settles e
    && not (Eval.rewriting_active e.core)
  then
    if e.constructor_obligations <> [] then Metas.settle_pending ~defer:true e
    else if arguments <> [] then ignore (Metas.settle_instances e)

(* An equality endpoint may depend on a postponed family equation or
   project from an instance whose carrier a later operand fixed.
   Resolve those constraints before the macro reflects the goal. *)
let settle_goal (e : Session.state) expected =
  let has_open_operand () = e.operand_goal <> None && e.obligations <> [] in
  if
    (e.instance_obligations <> []
    || Term.postponed e.core <> []
    || has_open_operand ())
    && settles e
    && (not (Eval.rewriting_active e.core))
    && (Option.is_some e.operand_goal
       || Option.is_some (Session.path_type e expected)
       ||
       match Eval.force e.core expected with
       | Term.VDef (id, _) -> Session.builtin e "EQUALITY" = Some id
       | _ -> false)
  then
    if Term.postponed e.core <> [] then Metas.settle_pending ~defer:false e
    else if has_open_operand () then Metas.settle_pending ~defer:true e
    else ignore (Metas.settle_instances e)

(* Run the tactic of a macro without further arguments on its goal. *)
let solve_goal (r : Reflection_values.run) (ctx : Context.t) macro ~bare tactic
    expected =
  let e = r.e and token = r.token in
  settle_goal e expected;
  let meta = Term.meta_count e.core in
  let hole = Metas.typed_meta e ctx token expected in
  let atom = { Parse.first = token; last = token; form = Parse.Ident } in
  let is_written_here () =
    match Session.find_entity e atom with
    | Some (Session.Global { id; _ }) -> id = macro
    | _ -> false
  in
  let waits_for_relation target =
    (not (Term.meta_frozen e.core target || Eval.rewriting_active e.core))
    && (match e.operand_goal with
       | Some (origin, _, _) -> origin = token
       | None -> false)
    && is_written_here ()
    && Reflection_trials.blocks_on_relation r ctx tactic hole expected target
  in
  let waits_for_goal target spine =
    bare_goal e target spine && is_written_here ()
    && blocks_on_goal r ctx tactic meta target
  in
  let postpone operand =
    ignore
      (Expression.postpone_lambda ?operand ~placeholder:(meta, hole) e ctx atom
         expected)
  in
  (match Eval.force e.core expected with
  | Term.VFlex (target, Term.EApp _ :: Term.EApp _ :: _)
    when bare && settles e && waits_for_relation target ->
      postpone e.operand_goal
  | Term.VFlex (target, spine)
    when bare && settles e && waits_for_goal target spine ->
      postpone None
  | _ ->
      (* Explicit macro arguments have already been quoted in their
         original scope. Only remap a closed tactic. *)
      let r =
        if bare then
          { r with kit = { r.kit with order = Quotation.context_order e ctx } }
        else r
      in
      Runs.run_on_hole r ctx
        (Eval.apply_tactic e.core ctx.env tactic)
        hole expected);
  (hole, expected)

(* A function type of new types for [arguments]. *)
let rec function_type (e : Session.state) token ctx = function
  | [] -> Session.fresh_meta e ctx
  | (argument : Operators.argument) :: later ->
      let binder =
        { (Term.explicit "x") with visibility = argument.arg_visibility }
      in
      let domain =
        Metas.typed_meta e ctx token
          (Term.VSort (Sizes.open_sort e (Metas.fresh_universe_level e ctx)))
      in
      let inner = Session.bind e ctx "x" binder (Session.eval e ctx domain) in
      Term.Pi (binder, domain, function_type e token inner later)

(* Agda's [unquote v a b]: the hole is a function of new types, the
   arguments are checked against them, and then the tactic runs. *)
let apply_result (r : Reflection_values.run) (ctx : Context.t) tactic rest
    expected =
  let e = r.e and token = r.token in
  let rest = List.map (Operators.argument_of e) rest in
  let hole_type = Session.eval e ctx (function_type e token ctx rest) in
  let hole = Metas.typed_meta e ctx token hole_type in
  let applied, type_ =
    Expression.apply_arguments e ctx token hole hole_type rest
  in
  (* As Agda checks the application against the type, before the
     tactic runs. *)
  Option.iter (Session.unify e ctx token type_) expected;
  Runs.run_on_hole r ctx
    (Eval.apply_tactic e.core ctx.env tactic)
    hole hole_type;
  (applied, type_)

(* Agda's application of a macro: [m a₁ … aₙ] is [unquote (m a₁' … aₖ')]
   applied to [aₖ₊₁ … aₙ], where [a₁ … aₖ] are the arguments that fill the
   macro's telescope without its last argument, the hole. An argument whose
   domain is written [Term] is [quoteTerm aᵢ], one whose domain is [Name] is
   [quote aᵢ], and others are as written. [expected] is the type of the
   result when no arguments are left. *)
let macro (e : Session.state) (ctx : Context.t) token entity trees expected =
  let r = Runs.start e ctx token in
  let id, prefix =
    match entity with
    | Session.Global { id; prefix; _ } -> (id, min prefix ctx.level)
    | _ -> raise (Term.Internal "a macro is a global")
  in
  let arguments, rest =
    match telescope e prefix [] (Term.global e.core id).type_ with
    | _hole :: parameters -> split r (List.rev parameters) trees []
    | [] -> ([], trees)
  in
  let head, head_type =
    match Heads.head_of_entity e ctx token entity with
    | Head_term (term, type_) -> (term, type_)
    | _ -> raise (Term.Internal "a macro is a global")
  in
  let fresh = e.constructor_obligations = [] && e.instance_obligations = [] in
  let tactic =
    Heads.check_application ~check:Expression.check_argument
      ~apply:Expression.apply_arguments e ctx token head head_type arguments
      (Session.eval e ctx (Quotation.tactic_type e token))
  in
  let tactic =
    Reflection_holes.inferred_argument e ctx token arguments tactic
  in
  if fresh then settle_arguments e arguments;
  match (expected, rest) with
  | Some expected, [] -> solve_goal r ctx id ~bare:(trees = []) tactic expected
  | _ -> apply_result r ctx tactic rest expected
