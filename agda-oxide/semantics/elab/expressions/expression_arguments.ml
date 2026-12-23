let complete_empty_implicit, empty_implicit_operand =
  Expression_context.(complete_empty_implicit, empty_implicit_operand)

(* An argument in which a notation binds names is a function of them. *)
let check_written_argument (rules : Expression_context.checker) e ctx
    (argument : Operators.argument) expected =
  let module Binders = Expression_binders in
  match argument.Operators.arg_binders with
  | [] ->
      let first_meta = Term.meta_count e.Session.core in
      let checked =
        Binders.check_operand rules e ctx argument.arg_tree expected
      in
      (match
         empty_implicit_operand e ctx argument expected ~first_meta checked
       with
      | None -> ()
      | Some proof -> complete_empty_implicit e proof);
      checked
  | first :: _ as binders ->
      (* A syntax binder stands for an ordinary lambda, including a path
         lambda with both endpoint checks. Its body is already parsed. *)
      let names =
        List.map
          (fun (atom : Parse.expr) ->
            let spelling, pattern =
              match atom.form with
              | Parse.As (name, pattern) ->
                  (Operators.binder_spelling e name, Some pattern)
              | Parse.Paren inner -> ("_", Some inner)
              | Parse.Underscore -> ("_", None)
              | _ -> (Operators.binder_spelling e atom.first, None)
            in
            ( atom.first,
              spelling,
              Term.Explicit,
              None,
              false,
              None,
              pattern,
              None ))
          binders
      in
      let continuation ctx expected =
        rules.check_tree ~as_operand:true e ctx argument.arg_tree expected
      in
      Binders.check_lambda rules ~continuation e ctx first.first names first
        expected

let check_argument rules e ctx (argument : Operators.argument) expected =
  match argument.Operators.arg_checker with
  | Some checker -> checker ctx expected
  | None -> check_written_argument rules e ctx argument expected

(* The record [term] as the argument of its projection [field]. *)
let record_operand e (field : Parse.expr) ~visibility ~term ~type_ =
  {
    Operators.arg_visibility = visibility;
    arg_name = None;
    arg_tree = Mixfix.Leaf field;
    arg_binders = [];
    arg_checker =
      Some
        (fun ctx expected ->
          Session.unify e ctx field.first type_ expected;
          term);
  }

let select_postfix_projection (rules : Expression_context.checker) e ctx
    (field : Parse.expr) candidates term type_ =
  let record = Heads.principal_record e ctx field.first type_ in
  let chosen = Heads.projection_for_record e field.first candidates record in
  Session.warn_entity_use e field.first chosen;
  Session.note_entity e field.last chosen;
  match chosen with
  | Session.Global { id; _ } when Session.Ids.mem e.Session.session.fields id ->
      Heads.postfix_projection e ctx field.first term type_ id
  | chosen -> (
      match Heads.head_of_entity ~last:field.last e ctx field.first chosen with
      | Heads.Head_term (projection, projection_type) -> (
          match
            Heads.instance_projection ~check:rules.check_argument e ctx
              field.first chosen projection_type term type_ []
          with
          | Some projected -> projected
          | None ->
              let record =
                record_operand e field ~term ~type_ ~visibility:Term.Explicit
              in
              rules.apply_arguments e ctx field.first projection projection_type
                [ record ])
      | _ -> raise (Term.Internal "an overloaded projection names a definition")
      )

let postpone_projection ?expected e ctx (field : Parse.expr) candidates receiver
    receiver_type =
  Term.set_origin e.Session.core field.first;
  let type_ =
    match expected with
    | Some type_ -> type_
    | None -> Session.eval e ctx (Session.fresh_meta e ctx)
  in
  let constructor_meta = Term.meta_count e.core in
  let term = Metas.typed_meta e ctx field.first type_ in
  e.constructor_obligations <-
    {
      Session.constructor_ctx = ctx;
      constructor_meta;
      constructor_placeholder = Session.eval e ctx term;
      constructor_type = type_;
      constructor_token = field.first;
      constructor_candidates = [];
      constructor_operands =
        Session.Postponed_projection
          {
            projection_receiver = receiver;
            projection_receiver_type = receiver_type;
            projection_candidates = candidates;
            projection_last = field.last;
            projection_checked = Option.is_some expected;
            projection_erasing = e.erasing;
            projection_compile_time = e.compile_time;
          };
    }
    :: e.constructor_obligations;
  (term, type_)

(* What stays fixed while one head is applied to its arguments. *)
type application = {
  rules : Expression_context.checker;
  state : Session.state;
  ctx : Session.ctx;
  token : int;
  uses : Term.telescope_uses option;
      (** Which codomains of the head's type mention their argument. *)
}

(* An irrelevant instance to resolve after the operands that its type may
   depend on. *)
type pending_instance = {
  instance_token : int;
  binder : Term.binder;
  domain : Term.value;
  evidence : Term.term;
}

type applied = {
  term : Term.term;
  type_ : Term.value;
  pending : pending_instance list;  (** The latest first. *)
}

let resolve_pending { state = e; ctx; _ } pending =
  List.iter
    (fun { instance_token; binder; domain; evidence } ->
      ignore
        (Instances.resolve_binder ~meta:evidence e ctx instance_token binder
           domain))
    (List.rev pending)

let accepts (binder : Term.binder) (argument : Operators.argument) =
  binder.visibility = argument.arg_visibility
  &&
  match argument.arg_name with
  | None -> true
  | Some name -> String.equal name binder.name

let not_a_function e ctx token type_ =
  Session.fail e token
    (Printf.sprintf "%s is not a function type, but it is applied"
       (Session.show e ctx type_))

(* Insert the binder that the application omits before its next argument. *)
let insert_omitted { state = e; ctx; token; _ } applied ~argument_token
    (binder : Term.binder) domain closure =
  let extend argument =
    let result =
      Eval.instantiate e.core closure (Session.eval e ctx argument)
    in
    { applied with term = Term.App (applied.term, argument); type_ = result }
  in
  match binder.visibility with
  | Term.Implicit ->
      Term.set_origin e.core token;
      extend
        (if binder.irrelevant then
           Metas.irrelevant_meta e ctx token ~erased:binder.erased domain
         else Metas.omitted_meta e ctx token binder closure domain)
  | Term.Instance when binder.irrelevant ->
      (* The value is erased, but its type can depend on operands that
         come later. Require evidence after checking those operands. *)
      let evidence = Instances.irrelevant_evidence e ctx argument_token in
      let instance =
        { instance_token = argument_token; binder; domain; evidence }
      in
      let erased = Term.App (Term.Def Term.erased, evidence) in
      { (extend erased) with pending = instance :: applied.pending }
  | Term.Instance ->
      let term, type_ =
        Heads.insert_instance e ctx argument_token applied.term binder domain
          closure
      in
      { applied with term; type_ }
  | Term.Explicit -> Session.fail e argument_token "unexpected hidden argument"

(* Keep checked evidence with the erased argument so conversion
   can use it to fill an irrelevant underscore. *)
let apply_irrelevant { rules; state = e; ctx; uses; _ } applied argument
    (binder : Term.binder) domain (closure : Term.closure) =
  e.erasing <- e.erasing + 1;
  let proof =
    Session.erased_position e binder.erased (fun () ->
        check_argument rules e ctx argument domain)
  in
  e.erasing <- e.erasing - 1;
  let erased = Term.App (Term.Def Term.erased, proof) in
  let value =
    if Term.uses_argument uses closure.body then Session.eval e ctx erased
    else Term.VDef (Term.erased, [])
  in
  {
    applied with
    term = Term.App (applied.term, erased);
    type_ = Eval.instantiate e.core closure value;
  }

(* Whether solving other constraints first gives a flexible type its head. *)
let settles_head { state = e; _ } applied (argument : Operators.argument) meta
    spine =
  let explicit = argument.arg_visibility = Term.Explicit in
  let cubical = Options.cubical e.options <> `None in
  let delays_type (obligation : Session.constructor_obligation) =
    Term.tick e.core;
    obligation.constructor_meta = meta
    &&
    match obligation.constructor_operands with
    | Session.Postponed_lambda _ -> true
    | _ -> false
  in
  (* Later operands may have fixed the domain of a delayed motive.
     Its result can be a path, so inspect the checked motive before
     committing to a Pi for the next argument. *)
  explicit && cubical
  && List.exists delays_type e.constructor_obligations
  && Metas.settle_constructors e
  && Term.meta_solved e.core meta
  (* An earlier equation can determine that the result at a
     point is itself a path. Retry it before refining to a Pi. *)
  || explicit && cubical
     && (match Term.spine_view [] applied.term with
        | Term.Def id, _ -> Session.builtin e "PATHAPPLY" = Some id
        | _ -> false)
     && Term.postponed e.core <> []
     &&
     (Metas.retry_equations e;
      Term.meta_solved e.core meta)
  (* The action of a do bind can determine the hidden telescope of
     its result only after the monad instances agree. Lookup needs
     the actual binder names. Retry only after solving the head. *)
  || (not explicit) && argument.arg_name <> None
     && (match applied.term with Term.Var _ -> true | _ -> false)
     && Term.postponed e.core <> []
     &&
     (Metas.settle_pending ~defer:true e;
      Term.meta_solved e.core meta)
  (* Inspect a projected carrier before refining it to a Pi.
     A path here accepts an interval argument instead. *)
  || Instances.resolve_projection e meta spine
  (* An overloaded composition can return a path. Resolve a pending
     instance that takes the result family as a class argument
     before imposing a function type for the next application. *)
  || explicit && argument.arg_name = None && cubical
     && (match spine with Term.EApp _ :: _ -> true | _ -> false)
     && Instances.resolve_index e applied.term meta

let unblocks_head { state = e; ctx; _ } { term; type_; _ }
    (argument : Operators.argument) blocker =
  blocker >= 0
  && (Instances.resolve_blocker e blocker
     || Instances.resolve_index
          ~prefer_common:
            (Expression_context.local_function_action e ctx term argument)
          e term blocker
     || argument.arg_visibility = Term.Explicit
        && argument.arg_name = None
        && (Expression_context.retry_path_action e term blocker
           || Expression_subject.retry_action e term blocker
           || Metas.function_clause e ctx blocker type_))

(* For [λ f → f {x}], keep the written visibility in the guarded
   equation. Another constraint must still determine the type of
   [f]. Named arguments need the actual telescope for lookup. *)
let can_refine applied (argument : Operators.argument) =
  match argument.arg_visibility with
  | Term.Explicit -> true
  | Term.Implicit -> (
      argument.arg_name = None && argument.arg_binders = []
      && argument.arg_checker = None
      && match applied.term with Term.Var _ -> true | _ -> false)
  | Term.Instance -> false

(* A provisional function type for a flexible head. A proof argument
   determines the relevance of this Pi before the guarded equation meets
   its actual type. *)
let refine_to_function { state = e; ctx; _ } (argument : Operators.argument)
    token flexible =
  let irrelevant =
    Options.prop e.options
    && argument.arg_checker = None
    && argument.arg_binders = []
    &&
    match argument.arg_tree with
    | Mixfix.Leaf { Parse.form = Parse.Ident; first; last } when first = last ->
        let index = Context.lookup ctx (Session.text e first) in
        index >= 0 && Session.proposition e ctx (List.nth ctx.types index)
    | _ -> false
  in
  let binder =
    {
      (Term.explicit "_") with
      Term.visibility = argument.arg_visibility;
      irrelevant;
    }
  in
  match Metas.refine_to_function ~guard:true e ctx token binder flexible with
  | Some type_ -> type_
  | None -> not_a_function e ctx token flexible

(* [p r] for [p : PathP A x y] is [p @ r : A r]. *)
let apply_path { rules; state = e; ctx; token; _ } applied argument
    (level, family, x, y) =
  let point =
    check_argument rules e ctx argument (Session.interval_type e token)
  in
  (* The four inferred parameters are part of the path signature.
     Keep calls available to lossy inference at both endpoints. *)
  let quoted value = Eval.quote_signature e.core ctx.level value in
  let term =
    Session.path_application e
      (Operators.tree_token e argument.arg_tree)
      (quoted level, quoted family, quoted x, quoted y)
      applied.term point
  in
  let type_ = Eval.apply e.core family (Session.eval e ctx point) in
  { applied with term; type_ }

let rec apply_arguments rules e ctx token term type_ arguments =
  let uses = Term.telescope_uses type_ arguments in
  apply_rest
    { rules; state = e; ctx; token; uses }
    { term; type_; pending = [] }
    arguments

and apply_rest application applied arguments =
  match arguments with
  | [] ->
      resolve_pending application applied.pending;
      (applied.term, applied.type_)
  | argument :: rest -> (
      match apply_projection application applied argument with
      | Some applied -> apply_rest application applied rest
      | None -> apply_argument application applied argument rest)

(* [r .π] is the projection [π] of [r]. *)
and apply_projection { rules; state = e; ctx; _ } applied
    (argument : Operators.argument) =
  let receiver () = Heads.insert_implicit e ctx applied.term applied.type_ in
  let projected (term, type_) = Some { applied with term; type_ } in
  match argument with
  | {
   arg_visibility = Term.Explicit;
   arg_tree = Mixfix.Leaf { form = Parse.Dot field; _ };
   _;
  } -> (
      match
        ( Session.overloaded_field e ctx field,
          Session.field_of e ctx field,
          Session.copied_field e ctx field )
      with
      | Some candidates, _, _ -> (
          (* The type of [r] chooses an overloaded [π]. *)
          let term, type_ = receiver () in
          match type_ with
          | Term.VFlex _ when Heads.plain_projections ~postfix:true e candidates
            ->
              projected (postpone_projection e ctx field candidates term type_)
          | _ ->
              projected
                (select_postfix_projection rules e ctx field candidates term
                   type_))
      | None, Some (projection, entity), _ ->
          let term, type_ = receiver () in
          Session.note_global e field.last projection;
          Heads.check_alias_use ~last:field.last e field.first entity;
          Session.warn_named_use e field.first projection;
          projected
            (Heads.postfix_projection e ctx field.first term type_ projection)
      | None, None, Some (id, prefix) ->
          (* Supply the record with the visibility of the copied
             projection. In particular, [open R {{...}}] makes it [π {{r}}]. *)
          let term, type_ = receiver () in
          let projection, projection_type = rules.infer e ctx field in
          let record =
            record_operand e field ~term ~type_
              ~visibility:(Session.copied_field_visibility e id prefix)
          in
          projected
            (apply_arguments rules e ctx field.first projection projection_type
               [ record ])
      | None, None, None -> None)
  | _ -> None

and apply_argument application applied argument rest =
  let { state = e; ctx; _ } = application in
  let argument_token = Operators.tree_token e argument.Operators.arg_tree in
  let retry applied = apply_rest application applied (argument :: rest) in
  match Eval.force e.core applied.type_ with
  | Term.VPi (binder, domain, closure) when not (accepts binder argument) ->
      retry
        (insert_omitted application applied ~argument_token binder domain
           closure)
  | Term.VPi (binder, domain, closure) when binder.irrelevant ->
      apply_rest application
        (apply_irrelevant application applied argument binder domain closure)
        rest
  | Term.VPi (binder, domain, closure) ->
      apply_operand application applied argument rest binder domain closure
  | Term.VFlex (meta, spine)
    when settles_head application applied argument meta spine ->
      retry applied
  | Term.VFlex _ as flexible when can_refine applied argument ->
      let type_ =
        refine_to_function application argument argument_token flexible
      in
      retry { applied with type_ }
  | other -> (
      let path =
        if argument.arg_visibility = Term.Explicit && argument.arg_name = None
        then Session.path_type e other
        else None
      in
      match (path, other) with
      | Some path, _ ->
          apply_rest application
            (apply_path application applied argument path)
            rest
      | None, Term.VBlocked (_, _, blocker)
        when unblocks_head application applied argument blocker ->
          retry applied
      | None, _ -> not_a_function e ctx argument_token other)

and apply_operand application applied argument rest binder domain closure =
  let { rules; state = e; ctx; uses; _ } = application in
  let first_meta = Term.meta_count e.core in
  let solved = Term.solved_count e.core in
  let value =
    Session.erased_position e binder.Term.erased (fun () ->
        Heads.check_operand rules.check_argument e ctx applied.term argument
          domain)
  in
  let empty_implicit =
    empty_implicit_operand e ctx argument domain ~first_meta value
  in
  if rest <> [] then Expression_context.retry_operands e solved domain closure;
  (* Check the operand first. Its inferred family may now ignore
     the value, even when the written codomain mentions it. *)
  let term = Heads.prefix_field e (Term.App (applied.term, value)) in
  let type_ = Expression_codomain.instantiate e ctx uses closure value in
  let applied = { applied with term; type_ } in
  match (empty_implicit, rest) with
  | None, _ | Some _, [] -> apply_rest application applied rest
  | Some proof, _ :: _ ->
      (* A following operand can determine the environment of this
         proof. Keep the pending check within this application. *)
      let depth = Term.depth e.core in
      Term.enter e.core;
      Fun.protect
        ~finally:(fun () -> Term.restore_depth e.core depth)
        (fun () ->
          let checked = apply_rest application applied rest in
          Metas.retry_equations e;
          complete_empty_implicit e proof;
          checked)
