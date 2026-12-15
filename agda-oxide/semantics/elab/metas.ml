include Metas_checks
include Metas_solutions

(* Within a nested definition, a metavariable that stands in for one born
   before [first] belongs to the enclosing declaration, which checks it. *)
let unsolved e first limit =
  for meta = first to limit - 1 do
    if
      not
        (Core.meta_solved e.Session.core meta
        || Core.meta_frozen e.core meta
        || (match e.cumulative_mutual with
           | Some start ->
               Core.meta_birth e.core meta >= start
               && Core.default_level_arity e.core meta >= 0
           | None -> false)
        || (e.nesting > 0 && Core.meta_birth e.core meta < first))
    then unsolved_argument e (Core.meta_origin e.core meta)
  done

let settle_constructors e =
  match e.Session.constructor_obligations with
  | [] -> false
  | pending ->
      let progressed = ref false in
      e.constructor_obligations <- [];
      let waiting =
        List.filter
          (fun obligation ->
            let resolved = e.hooks.resolve_constructor e obligation in
            if resolved then progressed := true;
            not resolved)
          pending
      in
      e.constructor_obligations <- e.constructor_obligations @ waiting;
      !progressed

(* Oldest first, so that an instance found earlier can inform a later one. *)
let settle_instances e =
  match e.Session.instance_obligations with
  | [] -> false
  | pending ->
      let progressed = ref false in
      e.instance_obligations <- [];
      let waiting =
        List.filter
          (fun obligation ->
            let solved = e.hooks.resolve_instance e ~final:false obligation in
            if solved then progressed := true;
            not solved)
          (List.rev pending)
      in
      e.instance_obligations <- e.instance_obligations @ List.rev waiting;
      !progressed

let instance_meta (obligation : Session.instance_obligation) =
  match obligation.Session.instance_meta with
  | Core.VFlex (meta, _) -> meta
  | _ -> raise (Core.Internal "instance obligation without a metavariable")

(* Report the first instance due now that its search still cannot settle. *)
let finish_instances e due =
  let pending = List.rev e.Session.instance_obligations in
  List.iter
    (fun obligation ->
      if due (instance_meta obligation) then
        if e.hooks.resolve_instance e ~final:true obligation then
          e.instance_obligations <-
            List.filter
              (fun other -> other != obligation)
              e.instance_obligations)
    pending

let ambiguous_constructor e obligation =
  match obligation.Session.constructor_operands with
  | Session.Postponed_lambda _
    when match Core.force e.Session.core obligation.constructor_type with
         | Core.VFlex _ -> true
         | _ -> false ->
      (* No use fixed even that the lambda is a function. Agda leaves its
         check postponed and reports the constraint. *)
      Session.fail e obligation.constructor_token "unsolved constraint"
  | Session.Postponed_lambda _ ->
      (* Nothing settled its type: check it as it stands, which reports
         what it cannot match on. *)
      e.constructor_obligations <-
        List.filter (fun other -> other != obligation) e.constructor_obligations;
      e.hooks.force_lambda e obligation
  | Session.Postponed_record _ ->
      Session.fail e obligation.constructor_token
        "ambiguous record expression: the fields match multiple records"
  | Session.Postponed_projection _ ->
      let token = obligation.constructor_token in
      Session.fail e token
        (Printf.sprintf
           "cannot resolve the overloaded projection %s: the type of its \
            principal argument is not yet known"
           (Session.text e token))
  | Session.Bare_constructor _ | Session.Written_constructor _ ->
      Session.fail e obligation.constructor_token
        "ambiguous constructor: the expected type is not yet known"

(* When checking a saved variable type, the constructor tokens only belong
   to that source. Settle its choices before returning to the caller's file. *)
let rec finish_constructor_scope e =
  match e.Session.constructor_obligations with
  | [] -> ()
  | obligation :: _ ->
      settle e;
      if settle_constructors e then finish_constructor_scope e
      else (
        ambiguous_constructor e obligation;
        finish_constructor_scope e)

let retry_equations e =
  match Core.retry e.Session.core with
  | Some equation ->
      let names = Context.generic_names equation.Core.level in
      Session.fail e equation.origin
        (Printf.sprintf "%s !=< %s"
           (Session.render_term e names
              (Core.quote e.core equation.level equation.left))
           (Session.render_term e names
              (Core.quote e.core equation.level equation.right)))
  | None -> ()

let settle_pending ~defer e =
  (* A postponed equation that is solved now may solve a metavariable whose
     type holds an obligation, and settling an obligation may let another
     equation through: both are repeated until neither changes anything. *)
  let rec settle_and_retry () =
    settle e;
    let solved = Core.solved_count e.Session.core in
    let resolved = settle_constructors e in
    let found = settle_instances e in
    retry_equations e;
    if
      resolved || found
      || Core.solved_count e.core <> solved
      || (not defer)
         && Core.postponed e.core <> []
         && Core.try_stuck_family
              ~projection:(Session.Ids.find_opt e.session.fields)
              e.core
    then settle_and_retry ()
  in
  settle_and_retry ()

(* Cumulativity leaves the universe of an implicit argument underconstrained.
   Default only level metas whose remaining constraints permit zero. A level
   that still occurs in the type of an open term meta must wait for that
   term, which can supply a higher lower bound. *)
let default_levels e first due =
  let core = e.Session.core in
  let can_default id =
    due (Core.meta_birth core id)
    && Core.level_can_default core id
    && not
         (List.exists
            (fun obligation ->
              Core.tick core;
              match Core.force core obligation.Session.obligation_meta with
              | Core.VFlex _ ->
                  Core.readback_has_meta core obligation.obligation_ctx.level
                    (( = ) id) obligation.obligation_type
              | _ -> false)
            e.obligations)
  in
  for id = first to Core.meta_count core - 1 do
    Core.tick core;
    let arity = Core.default_level_arity core id in
    if arity >= 0 && can_default id then Core.default_level core id arity
  done;
  List.iter
    (fun obligation ->
      match
        ( Core.force core obligation.Session.obligation_type,
          Core.force core obligation.obligation_meta )
      with
      | Core.VDef (level, []), Core.VFlex (id, spine)
        when level = Core.level_type && can_default id
             && List.for_all (function Core.EApp _ -> true | _ -> false) spine
        ->
          Core.default_level core id (List.length spine)
      | _ -> ())
    e.obligations

(* Finish a declaration: settle type obligations, retry postponed equations,
   and require every metavariable created since [mark] to be solved. With
   [defer], unsolved ones are left for the definition that follows a
   signature; the caller must check them then. *)
let finish_declaration ?wait_for ?(defer = false) ?(also = []) e mark =
  let settle_and_retry () = settle_pending ~defer e in
  settle_and_retry ();
  (if
     Options.cumulativity e.Session.options
     && Option.is_none e.cumulative_mutual
   then
     let first =
       List.fold_left (fun first (other, _) -> min first other) mark also
     in
     let due meta =
       meta >= mark
       || List.exists (fun (first, limit) -> meta >= first && meta < limit) also
     in
     let rec default () =
       let solved = Core.solved_count e.core in
       default_levels e first due;
       if Core.solved_count e.core <> solved then (
         settle_and_retry ();
         default ())
     in
     default ());
  if not defer then (
    (* Size metavariables are solved once the declaration is checked;
       outside a local block, those left unconstrained become ∞. *)
    if !(e.Session.size_constraints) <> [] || Sizes.active e then (
      Sizes.solve
        ~due:(fun meta -> meta >= mark)
        e
        ~default:(e.nesting = 0 && e.deferred = []);
      settle_and_retry ());
    (* A pattern lambda in quoteTerm can finish while the surrounding
       signature still relies on its unresolved type obligations. *)
    let complete =
      e.nesting = 0 && e.deferred = [] && e.quoted_patterns = None
    in
    let due meta =
      complete || meta >= mark
      || List.exists (fun (first, limit) -> meta >= first && meta < limit) also
    in
    if e.instance_obligations <> [] then (
      finish_instances e due;
      settle_and_retry ());
    (* Ranges left open by an earlier signature are due now as well. *)
    let due_obligation obligation =
      let meta = obligation.Session.constructor_meta in
      meta >= mark
      || List.exists (fun (first, limit) -> meta >= first && meta < limit) also
    in
    (* A postponed lambda is checked as it stands, and what it solves can
       settle the rest. *)
    let rec force_lambdas () =
      match
        List.find_opt
          (fun obligation ->
            due_obligation obligation
            &&
            match obligation.Session.constructor_operands with
            | Session.Postponed_lambda _ -> true
            | Session.Postponed_record _ | Session.Postponed_projection _
            | Session.Bare_constructor _ | Session.Written_constructor _ ->
                false)
          (List.rev e.constructor_obligations)
      with
      | Some obligation ->
          ambiguous_constructor e obligation;
          settle_and_retry ();
          force_lambdas ()
      | None -> ()
    in
    force_lambdas ();
    List.iter
      (fun obligation ->
        if due_obligation obligation then ambiguous_constructor e obligation)
      e.constructor_obligations;
    List.iter (fun (first, limit) -> unsolved e first limit) also;
    unsolved e mark (Core.meta_count e.core);
    Sizes.retry_domain_checks e ~complete:(complete && e.pending = []);
    if complete then (
      (* A solution awaiting its quantity check may have a blocked head
         whose clauses are still to come. Keep such checks until the group
         can no longer learn anything from a following declaration. *)
      e.obligations <- List.filter needs_erasure_check e.obligations;
      if e.pending = [] then (
        List.iter (finish_solution_erasure e) (List.rev e.obligations);
        e.obligations <- []);
      (match !(e.size_constraints) with
      | c :: _ -> Sizes.cannot_solve e c "unsolved"
      | [] -> ());
      match Core.postponed e.core with
      | equation :: _ as pending ->
          let rec blocked = function
            (* Lossy unification retains the original call around the
               blocked value. Only the same pending definition can wait. *)
            | Core.VCall (_, _, value) when Option.is_some wait_for ->
                Core.tick e.core;
                blocked value
            | Core.VBlocked (_, _, blocker) -> (
                match wait_for with
                | Some id -> blocker = Core.undefined id
                | None -> false)
            | _ -> false
          in
          let waits (eq : Core.postponed) =
            Core.tick e.core;
            ((not eq.Core.guarded) && (blocked eq.left || blocked eq.right))
            || Option.is_some e.cumulative_mutual
               && Core.is_level_equation e.core eq
          in
          if not (List.for_all waits pending) then
            Session.fail e equation.Core.origin "unsolved constraint"
      | [] -> ()))

(* Refine a type that is still a metavariable to a function type. The new
   domain and codomain live in that metavariable's own scope, so the solution
   never mentions a variable the metavariable cannot see. Returns the
   function type to use, or [None] when the type is no metavariable. A
   metavariable applied to a non-pattern spine, as [_B v (suc n)], cannot be
   solved yet: the equation waits, and the application goes on at the new
   function type, as Agda postpones it until the type is known. With
   [guard], as for an application, the equation waits even over a pattern:
   Agda postpones an application whose function type is a metavariable
   until something else determines that type, and refines the type of a
   lambda at once. *)
let refine_to_function ?(guard = false) e ctx token binder type_ =
  let core = e.Session.core in
  match Core.force core type_ with
  | Core.VFlex (_, spine)
    when List.for_all
           (function Core.EApp _ -> true | Core.EProj _ -> false)
           spine ->
      let arguments level =
        List.rev_map
          (function
            | Core.EApp value ->
                let value = Core.force_operand e.Session.core value in
                Core.quote core level value
            | Core.EProj _ ->
                raise (Core.Internal "projection in a metavariable spine"))
          spine
      in
      let apply meta level =
        List.fold_left
          (fun fn argument -> Core.App (fn, argument))
          (Core.Meta meta) (arguments level)
      in
      (* Over a spine of distinct variables the new metavariables take the
         same spine. Over another spine they could never be solved from it,
         so they range over the context instead. *)
      let pattern =
        let rec distinct seen = function
          | [] -> true
          | Core.EApp value :: rest -> (
              let value = Core.force_operand e.Session.core value in
              match Core.force core value with
              | Core.VRigid (level, []) when not (List.mem level seen) ->
                  distinct (level :: seen) rest
              | _ -> false)
          | Core.EProj _ :: _ -> false
        in
        distinct [] spine
      in
      let domain, codomain =
        if pattern then
          ( Core.eval core ctx.Context.env
              (apply (Core.fresh_meta core) ctx.level),
            Core.App (apply (Core.fresh_meta core) (ctx.level + 1), Core.Var 0)
          )
        else
          let domain = Core.eval core ctx.env (Session.fresh_meta e ctx) in
          (domain, Session.fresh_meta e (Session.bind e ctx "" binder domain))
      in
      let function_type =
        Core.VPi (binder, domain, { Core.env = ctx.env; Core.body = codomain })
      in
      if guard then (
        Core.set_origin core token;
        Core.postpone_guarded core ctx.level type_ function_type)
      else Session.unify e ctx token type_ function_type;
      Some
        (match Core.force core type_ with
        | Core.VPi _ as solved -> solved
        | _ -> function_type)
  | _ -> None
