include Head_plan
module Operands = Head_operands
module Elimination = Head_elimination

(* One application of [head] to its written arguments. *)
type application = {
  state : Session.state;
  ctx : Context.t;
  token : int;
  head : Term.term;
  written : Operators.argument list;
  expected : Term.value;
  check :
    Session.state -> Context.t -> Operators.argument -> Term.value -> Term.term;
  apply :
    Session.state ->
    Context.t ->
    int ->
    Term.term ->
    Term.value ->
    Operators.argument list ->
    Term.term * Term.value;
  indexed : bool;  (** Every operand waits for the result. *)
  chain : bool;  (** See [is_chain]. *)
}

let check application argument domain =
  application.check application.state application.ctx argument domain

(* Check the operand where only flat variables can be used. *)
let check_flat application ~flat argument domain =
  let binder = { (Term.explicit "") with flat } in
  let ctx = Context.argument_scope binder application.ctx in
  check { application with ctx } argument domain

let apply application term type_ arguments =
  application.apply application.state application.ctx application.token term
    type_ arguments

(* In a right-associated chain [X ⟨ p ⟩ Y ⟨ q ⟩ rest], the next
   application supplies the intermediate type Y explicitly. Check that
   suffix before inferring Y from a dependent pair inside p. *)
let is_chain (e : Session.state) head (arguments : Operators.argument list) =
  match (head, arguments) with
  | ( Term.Def id,
      [ _; _; { arg_tree = Mixfix.Operator (name, _, [ _; _; _ ]); _ } ] ) ->
      String.equal (Term.short_name (Term.global e.core id).Term.name) name
  | _ -> false

let is_ready = function Ready _ -> true | _ -> false

let resolve application operand =
  let { state = e; ctx; head; written; _ } = application in
  match operand with
  | Ready argument -> argument
  | Erased_instance { token; binder; domain; evidence } ->
      ignore (Instances.resolve_binder ~meta:evidence e ctx token binder domain);
      Term.App (Term.Def Term.erased, evidence)
  | Waiting (argument, domain, Flat) ->
      check_flat application ~flat:true argument domain
  | Waiting (argument, domain, Irrelevant { erased; flat }) ->
      e.erasing <- e.erasing + 1;
      let proof =
        Session.erased_position e erased (fun () ->
            check_flat application ~flat argument domain)
      in
      e.erasing <- e.erasing - 1;
      Term.App (Term.Def Term.erased, proof)
  | Waiting (argument, domain, ((Unrestricted | Erased) as usage)) ->
      Session.erased_position e (usage = Erased) (fun () ->
          match (head, written) with
          | Term.Var _, [ only ] when only == argument ->
              Head_macros.check_operand application.check e ctx head argument
                domain
          | _ -> check application argument domain)
  | Constrained { argument; domain; placeholder; erased; flat } -> (
      let term =
        Session.erased_position e erased (fun () ->
            check_flat application ~flat argument domain)
      in
      let token = Operators.tree_token e argument.arg_tree in
      Term.set_origin e.core token;
      match
        Unify.equate e.core ctx.level placeholder (Session.eval e ctx term)
      with
      | () -> term
      | exception Term.Mismatch ->
          Session.fail e token "constructor conflicts with the expected result")

(* A delayed proof can inspect its domain once the preceding operands
   are available and both endpoints have been constrained. *)
let resolve_delayed application term = function
  | Waiting (argument, domain, Unrestricted) ->
      Head_macros.check_operand application.check application.state
        application.ctx term argument domain
  | operand -> resolve application operand

let rec mark_delayed application ~constrained (operands @ local) =
  match operands with
  | End -> ()
  | Prepared entry ->
      let { state = e; ctx; expected; indexed; _ } = application in
      entry.delayed <-
        indexed
        || Operands.waits e ctx expected entry.operand
        || (constrained && Operands.singleton_lambda e ctx entry.operand);
      let constrained =
        match entry.operand with Constrained _ -> true | _ -> constrained
      in
      mark_delayed application ~constrained entry.rest

let rec check_eager application (operands @ local) =
  match operands with
  | End -> ()
  | Prepared entry ->
      if not entry.delayed then
        entry.checked <- This (resolve application entry.operand);
      check_eager application entry.rest

let prepare application operands = exclave_
  let prepared = prepare_operands operands End in
  mark_delayed application ~constrained:false prepared;
  check_eager application prepared;
  prepared

let rec finish application term (operands @ local) =
  match operands with
  | End -> term
  | Prepared entry ->
      let argument =
        match entry.checked with
        | This term -> term
        | Null -> resolve_delayed application term entry.operand
      in
      finish application (Term.App (term, argument)) entry.rest

(* Only a bare step needs help inferring the intermediate universe.
   A written application can determine it from its own arguments. *)
let implicit_step { state = e; ctx; _ } (argument : Operators.argument) =
  match argument with
  | {
   arg_tree = Mixfix.Leaf ({ form = Parse.Ident; _ } as atom);
   arg_binders = [];
   arg_checker = None;
   _;
  } -> (
      match Operands.operand_entity e ctx atom with
      | Some (Session.Global { id; _ }) -> (
          match (Term.global e.core id).Term.type_ with
          | Term.Pi ({ Term.visibility = Term.Implicit; _ }, _, _) -> true
          | _ -> false)
      | _ -> false)
  | _ -> false

(* The expected result [F a b] names the two unresolved domains. *)
let last_supplies_domains { state = e; ctx; expected; _ } ~source ~first ~second
    a b =
  let supplied input field =
    match Eval.force e.core input with
    | Term.VFlex _ ->
        Unify.convertible e.core ctx.level input
          (Eval.force_operand e.core field)
    | _ -> false
  in
  match Eval.force e.core expected with
  | Term.VDef (target, _) when target = source ->
      supplied first a && supplied second b
  | _ -> false

(* Apply [term] to operands that the planner recorded latest first. *)
let rec build application term operands =
  match operands with
  (* In [map f g x], let x supply the two unresolved domains before
     a partial function specializes either domain from the goal. *)
  | (Waiting
       (_, Term.VDef (source, Term.EApp b :: Term.EApp a :: _), Unrestricted) as
     last)
    :: (Waiting
          ( _,
            Term.VPi ({ visibility = Term.Explicit; _ }, second_domain, _),
            Unrestricted ) as second)
    :: (Waiting
          ( _,
            Term.VPi ({ visibility = Term.Explicit; _ }, first_domain, _),
            Unrestricted ) as first)
    :: earlier
    when last_supplies_domains application ~source ~first:first_domain
           ~second:second_domain a b
         && List.for_all is_ready earlier ->
      let term = build application term earlier in
      let last = resolve application last in
      let first = resolve application first in
      let second = resolve application second in
      Term.App (Term.App (Term.App (term, first), second), last)
  | [] -> term
  | (Waiting (_, _, Unrestricted) as tail)
    :: (Waiting (argument, _, Unrestricted) as step)
    :: earlier
    when application.chain
         && (earlier = []
            || implicit_step application argument
               && List.for_all is_ready earlier) ->
      (* The implicit intermediate and final types may follow the
         explicit first type. Apply only already prepared arguments
         before checking the suffix, then retain the written order. *)
      let term = build application term earlier in
      let suffix = resolve application tail in
      Term.App (Term.App (term, resolve application step), suffix)
  | [ operand ] ->
      (* Classification may force a type even without another operand. *)
      let { state = e; ctx; expected; _ } = application in
      ignore (Operands.waits e ctx expected operand);
      Term.App (term, resolve application operand)
  | operands ->
      let prepared = prepare application operands in
      finish application term prepared [@nontail]

(* Apply the remaining arguments as written, then check the result. *)
let in_order application term operands type_ arguments =
  let { state = e; ctx; token; expected; _ } = application in
  let term, type_ =
    apply application (build application term operands) type_ arguments
  in
  Elimination.check_implicit e ctx token term type_ expected

(* Compare a flexible result between the ready and delayed operands. *)
let result_between application term operands type_ =
  let { state = e; ctx; token; expected; _ } = application in
  Head_targets.projection_target e ctx operands type_ expected;
  let prepared = prepare application operands in
  let hole = Term.Def Term.erased in
  let applied = Elimination.check_implicit e ctx token hole type_ expected in
  (* The comparison can give a blocked family its head. Retry its earlier
     equations before checking the operand that needs the family. *)
  if Term.postponed e.core <> [] && Operands.has_delayed_clauses prepared then
    Metas.finish_declaration ~defer:true e (Term.meta_count e.core);
  let rec hidden term arguments =
    if term == hole then arguments
    else
      match term with
      | Term.App (fn, argument) -> hidden fn (argument :: arguments)
      | _ -> raise (Term.Internal "implicit arguments")
  in
  List.fold_left
    (fun term argument -> Term.App (term, argument))
    (finish application term prepared)
    (hidden applied [])
