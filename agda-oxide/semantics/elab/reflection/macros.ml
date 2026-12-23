(* Applying a macro: quoting its arguments and running it on its goal. *)

module Runs = Hole_runs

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
let apply_result (r : Tc_run.t) (ctx : Context.t) tactic rest expected =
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
    match
      Quoted_operands.telescope e prefix [] (Term.global e.core id).type_
    with
    | _hole :: parameters ->
        Quoted_operands.split r (List.rev parameters) trees []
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
    Inferred_arguments.inferred_argument e ctx token arguments tactic
  in
  if fresh then Quoted_operands.settle_arguments e arguments;
  match (expected, rest) with
  | Some expected, [] ->
      Awaited_goals.solve r ctx id ~bare:(trees = []) tactic expected
  | _ -> apply_result r ctx tactic rest expected
