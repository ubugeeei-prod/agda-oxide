(* The expression rules call each other through one immutable set of
   functions. It carries no session or per-expression state. *)
type checker = {
  check : Session.state -> Session.ctx -> Parse.expr -> Term.value -> Term.term
  @@ portable;
  infer :
    ?defer_constructor:bool ->
    Session.state ->
    Session.ctx ->
    Parse.expr ->
    Term.term * Term.value
  @@ portable;
  check_tree :
    ?as_operand:bool ->
    Session.state ->
    Session.ctx ->
    Parse.expr Mixfix.tree ->
    Term.value ->
    Term.term
  @@ portable;
  infer_tree :
    ?defer_constructor:bool ->
    Session.state ->
    Session.ctx ->
    Parse.expr Mixfix.tree ->
    Term.term * Term.value
  @@ portable;
  check_argument :
    Session.state ->
    Session.ctx ->
    Operators.argument ->
    Term.value ->
    Term.term
  @@ portable;
  apply_arguments :
    Session.state ->
    Session.ctx ->
    int ->
    Term.term ->
    Term.value ->
    Operators.argument list ->
    Term.term * Term.value
  @@ portable;
  check_record_member :
    Session.state ->
    Session.ctx ->
    int ->
    Session.entity ->
    Term.value ->
    Term.term
  @@ portable;
}

(* The parser shares the annotation across all names in one typed group.
   Its free names are resolved before any member of the group is bound. *)
let share_annotation annotation value = function
  | { Operators.annotation = Some next; _ } :: _ when annotation == next ->
      Some (annotation, value)
  | _ -> None

(* A term a metaprogram generated, checked by the checker it registered. *)
let generated e key ctx expected =
  match Session.Generated.find_opt key e.Session.generated with
  | Some (Session.Generated_term check) -> check ctx expected
  | Some (Session.Generated_pattern _) | None ->
      raise (Term.Internal "a generated term outside its declaration")

(* A function can act on either a point or a path. The instances
   can agree on the next binder even when overlap resolution would
   discard the path action before seeing the argument. *)
let local_function_action (e : Session.state) ctx term argument =
  argument.Operators.arg_visibility = Term.Explicit
  && argument.arg_name = None
  && e.instance_obligations <> []
  && Options.cubical e.options <> `None
  &&
  match term with
  | Term.App (_, Term.Var index) -> (
      Term.charge e.core (index + 1);
      match Eval.force e.core (List.nth ctx.Context.types index) with
      | Term.VPi ({ visibility = Term.Explicit; _ }, _, _) -> true
      | _ -> false)
  | Term.App (_, subject) ->
      (* Look past inferred parameters on projections and constructors. *)
      let rec known = function
        | Term.App (fn, _) ->
            Term.tick e.core;
            known fn
        | Term.Con _ -> true
        | Term.Def id when id >= 0 ->
            Option.is_some (Session.projection_site e id)
        | _ -> false
      in
      known subject
  | _ -> false

(* A reversed path can supply the function acted on here. Once
   instance search has selected the reversal, a postponed equation
   can determine the path family and hence the next action binder. *)
let retry_path_action (e : Session.state) term blocker =
  let rec path_head remaining = function
    | Term.Def id when remaining = 0 -> Session.builtin e "PATHAPPLY" = Some id
    | Term.App (fn, _) when remaining > 0 -> path_head (remaining - 1) fn
    | _ -> false
  in
  e.instance_obligations <> []
  && Options.cubical e.options <> `None
  && Term.postponed e.core <> []
  &&
  match term with
  | Term.App (_, subject) when path_head 6 subject ->
      let solved = Term.solved_count e.core in
      Metas.retry_equations e;
      Term.solved_count e.core <> solved
      && (Term.meta_solved e.core blocker
         || Instances.resolve_index e term blocker)
  | _ -> false

(* An equality proof can fix overloaded constructors in a transport
   motive. Only retry before a family argument [P x] in [P x → Q y].
   In an equality chain the next proof can still constrain the endpoints. *)
let retry_operands (e : Session.state) solved domain (closure : Term.closure) =
  if e.constructor_obligations <> [] && Term.solved_count e.core <> solved then
    match closure.body with
    | Term.Pi
        (_, Term.App (Term.Var _, Term.Var _), Term.App (Term.Var _, Term.Var _))
      when match Eval.force e.core domain with
           | Term.VDef (id, _) -> Session.builtin e "EQUALITY" = Some id
           | _ -> false ->
        ignore (Metas.settle_constructors e)
    | _ -> ()
