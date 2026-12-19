include Metas_checks
include Metas_solutions

(* In an editor check, an equation about an open goal, such as the
   boundary [g i0 = y] of a goal [g] under a path lambda, can never be
   solved: the goal's metavariable is frozen. It waits instead of stopping
   the check, so later goals are reached. Such a check is never reported
   as a check of the source. *)
let waits_on_goal (e : Session.state) (equation : Term.postponed) =
  match e.Session.hooks.interact with
  | None -> false
  | Some interaction ->
      let frozen value =
        match Eval.force e.core value with
        | Term.VFlex (meta, _) -> Term.meta_frozen e.core meta
        | _ -> false
        | exception (Term.Internal _ | Term.Resource_exhausted _) -> false
      in
      let waits = frozen equation.Term.left || frozen equation.right in
      if waits then interaction.waiting equation;
      waits

(* Within a nested definition, a metavariable that stands in for one born
   before [first] belongs to the enclosing declaration, which checks it. *)
let unsolved e first limit =
  for meta = first to limit - 1 do
    if
      not
        (Term.meta_solved e.Session.core meta
        || Term.meta_frozen e.core meta
        || (match e.cumulative_mutual with
           | Some start ->
               Term.meta_birth e.core meta >= start
               && Unify.default_level_arity e.core meta >= 0
           | None -> false)
        || (e.nesting > 0 && Term.meta_birth e.core meta < first))
    then unsolved_argument e (Term.meta_origin e.core meta)
  done

(* A definition in a completed group cannot acquire a reference to a
   subsequently created meta. A surrounding module can still be waiting
   for its own parameters. Inspect a bounded prefix and keep the older
   boundary on any uncertainty. *)
let remember_completed_group (e : Session.state) =
  let st = e.core in
  let rec settled fuel = function
    | [] -> true
    | (owner, first, limit) :: rest ->
        owner < 0 && fuel > 0
        && limit - first < fuel
        && parameters (fuel - 1) first limit rest
  and parameters fuel i limit rest =
    if i = limit then settled fuel rest
    else (
      Term.tick st;
      (Term.meta_solved st i || Term.meta_frozen st i)
      && parameters (fuel - 1) (i + 1) limit rest)
  in
  if
    st.faces.path >= 0
    && e.positivity_start = Term.global_count st
    && e.group = [] && e.pending = [] && e.headers = [] && e.nesting = 0
    && e.positivity_hold = 0 && e.cumulative_mutual = None
    && e.quoted_patterns = None && st.solution_trail = None && st.postponed = []
    && settled 32 e.deferred
  then (
    st.scope.completed_globals <- Term.global_count st;
    st.scope.completed_metas <- Term.meta_count st)

(* For a partially applied constructor the discriminating meta belongs
   to the result. Open each domain with a fresh rigid variable so a trial
   can inspect that result without committing a constructor choice. *)
let constructor_result e (obligation : Session.constructor_obligation) =
  let rec target level explicit type_ =
    match Eval.force e.Session.core type_ with
    | Term.VPi (binder, _, closure) ->
        Term.tick e.core;
        target (level + 1)
          (if binder.visibility = Term.Explicit then explicit + 1 else explicit)
          (Eval.instantiate e.core closure (Term.VRigid (level, [])))
    | head -> (explicit, head)
  in
  target obligation.constructor_ctx.level 0 obligation.constructor_type

let constructor_target e obligation = snd (constructor_result e obligation)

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

let retry_equations e =
  match Unify.retry e.Session.core with
  | Some equation ->
      let names = Context.generic_names equation.Term.level in
      Session.fail e equation.origin
        (Printf.sprintf "%s !=< %s"
           (Session.render_term e names
              (Eval.quote e.core equation.level equation.left))
           (Session.render_term e names
              (Eval.quote e.core equation.level equation.right)))
  | None -> ()

(* Expanding a record can expose the carrier of a path as a fresh meta.
   An earlier equation on the projection can now determine that carrier.
   Retry it before comparing the endpoints, which need the carrier for eta. *)
let expand_projected e ctx left right =
  let expanded = Metas_solutions.expand_projected e ctx left right in
  (if expanded && Term.postponed e.core <> [] && e.core.faces.path >= 0 then
     match Eval.force e.core right with
     | Term.VDef (id, _) when id = e.core.faces.path -> retry_equations e
     | _ -> ());
  expanded

(* Oldest first, so that an instance found earlier can inform a later one. *)
let settle_instance_pass e =
  match e.Session.instance_obligations with
  | [] -> false
  | pending ->
      let progressed = ref false in
      e.instance_obligations <- [];
      let waiting =
        List.filter
          (fun obligation ->
            let solved = e.hooks.resolve_instance e ~final:false obligation in
            if solved then (
              progressed := true;
              (* After generalization, an earlier notation can expose
                 the record that owns the next goal's two projections.
                 Retry those equations before testing its candidates.
                 The newest goal already ends the pass. *)
              if
                obligation != List.hd pending
                && obligation.instance_deferred
                && Term.postponed e.core <> []
                && Options.cubical e.options <> `None
              then retry_equations e);
            not solved)
          (List.rev pending)
      in
      e.instance_obligations <- e.instance_obligations @ List.rev waiting;
      !progressed

let instance_meta (obligation : Session.instance_obligation) =
  match obligation.instance_meta with
  | Term.VFlex (meta, _) -> meta
  | _ -> raise (Term.Internal "instance obligation without a metavariable")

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
    when match Eval.force e.Session.core obligation.constructor_type with
         | Term.VFlex _ -> true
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
  | Session.Postponed_record { record_base = Some _; _ } ->
      Session.fail e obligation.constructor_token
        "unsolved constraint: the type of the record to update is unknown"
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

(* A projection can request the dual of an unknown relation before a
   second instance determines the relation as an ordinary path. Replay
   the pending type equations before specializing the dependent path
   family in the next pass. Declaration settlement already retries after
   every pass, including the last one. *)
let settle_instances e =
  let progressed = settle_instance_pass e in
  if
    progressed
    && e.Session.instance_obligations <> []
    && Term.postponed e.core <> []
    && Options.cubical e.options <> `None
  then retry_equations e;
  progressed

(* Before expanding two calls to the same endpoint function, give pending
   instances a chance to make their arguments agree. Otherwise comparing
   a numeral with its computed value can unfold the entire result tree.
   Inspect the two outer spines only. Subtyping still checks both ends. *)
let settle_path_instances (e : Session.state) inferred expected =
  let st = e.core in
  let same_call a b =
    match (a.Term.operand_raw, b.Term.operand_raw) with
    | Term.VCall (i, _, _), Term.VCall (j, _, _) -> i = j
    | _ -> false
  in
  match inferred with
  | Term.VDef (id, [ Term.EApp y; Term.EApp x; Term.EApp _; Term.EApp _ ])
    when id >= 0 && id = st.faces.path
         && e.instance_obligations <> []
         && st.call_inference = Term.Lossy
         && st.solution_trail = None && st.operand_capture = None
         && not (Eval.rewriting_active st) -> (
      match Eval.force st expected with
      | Term.VDef
          (other, [ Term.EApp y'; Term.EApp x'; Term.EApp _; Term.EApp _ ])
        when id = other && (same_call x x' || same_call y y') ->
          ignore (settle_instances e)
      | _ -> ())
  | _ -> ()

let settle_pending ~defer e =
  (* A postponed equation that is solved now may solve a metavariable whose
     type holds an obligation, and settling an obligation may let another
     equation through: both are repeated until neither changes anything. *)
  let rec settle_and_retry () =
    settle e;
    let solved = Term.solved_count e.Session.core in
    let resolved = settle_constructors e in
    let found = settle_instance_pass e in
    retry_equations e;
    if
      resolved || found
      || Term.solved_count e.core <> solved
      || (not defer)
         && Term.postponed e.core <> []
         && Unify.try_stuck_family
              ~projection:(Session.Ids.find_opt e.session.fields)
              e.core
    then settle_and_retry ()
  in
  settle_and_retry ()

(* A join is not injective. Only after ordinary inference is exhausted
   may lossy mode try pairing the operands of two level maxima in order.
   In particular the two levels of a Sigma can each be the whole maximum.
   Roll back both assignments if either one blocks, and check the original
   equation without solving before keeping the pair. *)
let try_level_pair core first (eq : Term.postponed) =
  Term.tick core;
  let available id =
    Term.meta_birth core id >= first
    && not (Term.meta_frozen core id || Term.meta_solved core id)
  in
  let pair holes variables =
    match (holes, variables) with
    | ( Term.VLevel
          (0, [ ((Term.VFlex (m, _) as x), 0); ((Term.VFlex (n, _) as y), 0) ]),
        Term.VLevel
          ( 0,
            [ ((Term.VRigid (_, []) as a), 0); ((Term.VRigid (_, []) as b), 0) ]
          ) )
      when m <> n && available m && available n ->
        Unify.trial ~commit:true core (fun () ->
            Unify.resume core eq (fun () ->
                Unify.equate core eq.level x a;
                Unify.equate core eq.level y b;
                if
                  not
                    (Term.meta_solved core m && Term.meta_solved core n
                    && Unify.convertible core eq.level eq.left eq.right)
                then raise Term.Mismatch))
        = Unify.Fits
    | _ -> false
  in
  (not eq.guarded) && (pair eq.left eq.right || pair eq.right eq.left)

(* Cumulativity leaves the universe of an implicit argument underconstrained.
   Default only level metas whose remaining constraints permit zero. A level
   that still occurs in the type of an open term meta must wait for that
   term, which can supply a higher lower bound. *)
let default_levels e first due =
  let core = e.Session.core in
  let can_default id =
    due (Term.meta_birth core id)
    && Unify.level_can_default core id
    && not
         (List.exists
            (fun obligation ->
              Term.tick core;
              match Eval.force core obligation.Session.obligation_meta with
              | Term.VFlex _ ->
                  Eval.readback_has_meta core obligation.obligation_ctx.level
                    (( = ) id) obligation.obligation_type
              | _ -> false)
            e.obligations)
  in
  for id = first to Term.meta_count core - 1 do
    Term.tick core;
    let arity = Unify.default_level_arity core id in
    if arity >= 0 && can_default id then Unify.default_level core id arity
  done;
  List.iter
    (fun obligation ->
      match
        ( Eval.force core obligation.Session.obligation_type,
          Eval.force core obligation.obligation_meta )
      with
      | Term.VDef (level, []), Term.VFlex (id, spine)
        when level = Term.level_type && can_default id
             && List.for_all (function Term.EApp _ -> true | _ -> false) spine
        ->
          Unify.default_level core id (List.length spine)
      | _ -> ())
    e.obligations

(* Finish a declaration: settle type obligations, retry postponed equations,
   and require every metavariable created since [mark] to be solved. With
   [defer], unsolved ones are left for the definition that follows a
   signature; the caller must check them then. *)
let finish_declaration ?wait_for ?(defer = false) ?(also = []) ?(owner = -1)
    (e : Session.state) mark =
  let settle_and_retry () = settle_pending ~defer e in
  let in_range meta =
    meta >= mark
    || List.exists (fun (first, limit) -> meta >= first && meta < limit) also
  in
  settle_and_retry ();
  (if Options.cumulativity e.options && Option.is_none e.cumulative_mutual then
     let first =
       List.fold_left (fun first (other, _) -> min first other) mark also
     in
     let rec default () =
       let solved = Term.solved_count e.core in
       default_levels e first in_range;
       if Term.solved_count e.core <> solved then (
         settle_and_retry ();
         default ())
     in
     default ());
  if not defer then (
    (* Size metavariables are solved once the declaration is checked;
       outside a local block, those left unconstrained become ∞. *)
    if !(e.size_constraints) <> [] || Sizes.active e then (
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
    let due meta = complete || in_range meta in
    let finish_search () =
      if e.instance_obligations <> [] then (
        finish_instances e due;
        settle_and_retry ())
    in
    (* A signature's final search can use generalizable variables after
       ordinary search has held them back. *)
    let generalizing = Option.is_some e.generalizing in
    if generalizing then finish_search ();
    (* Ranges left open by an earlier signature are due now as well. *)
    let due_obligation o = in_range o.Session.constructor_meta in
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
    (* Forcing a nested lambda can expose a pending motive. The enclosing
       body checks its range. A prior signature must still finish here. *)
    if owner >= 0 && e.nesting > 0 && also = [] && pending_motive e owner then
      ()
    else (
      (* The body of a postponed lambda can fix the class parameters of an
       earlier instance argument. Report unresolved goals after its check. *)
      if not generalizing then finish_search ();
      List.iter
        (fun obligation ->
          if due_obligation obligation then ambiguous_constructor e obligation)
        e.constructor_obligations;
      if
        complete
        && Term.postponed e.core <> []
        && e.core.call_inference = Term.Lossy
        && e.core.operand_capture = None
        && not (Eval.rewriting_active e.core)
      then
        while
          List.exists (try_level_pair e.core mark) (Term.postponed e.core)
        do
          settle_and_retry ()
        done;
      List.iter (fun (first, limit) -> unsolved e first limit) also;
      unsolved e mark (Term.meta_count e.core);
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
        match Term.postponed e.core with
        | equation :: _ as pending ->
            let rec blocked = function
              (* Lossy unification retains the original call around the
               blocked value. Only the same pending definition can wait. *)
              | Term.VCall (_, _, value) when Option.is_some wait_for ->
                  Term.tick e.core;
                  blocked value
              | Term.VBlocked (_, _, blocker) -> (
                  match wait_for with
                  | Some id -> blocker = Term.undefined id
                  | None -> false)
              | _ -> false
            in
            let waits (eq : Term.postponed) =
              Term.tick e.core;
              ((not eq.Term.guarded) && (blocked eq.left || blocked eq.right))
              || Option.is_some e.cumulative_mutual
                 && Unify.is_level_equation e.core eq
            in
            if
              not
                (List.for_all
                   (fun eq -> waits eq || waits_on_goal e eq)
                   pending)
            then Session.fail e equation.Term.origin "unsolved constraint"
        | [] -> ())))

(* In a local map [λ f x → f x] both the target of the second lambda
   and the type of [f] can project hidden records. Expand only the typed
   record that owns this projection. The field metas keep their
   obligations, so the enclosing use must still determine the record. *)
let expand_projected_type (e : Session.state) meta field projection =
  let rec find remaining = function
    | [] -> false
    | _ when remaining = 0 -> false
    | obligation :: rest -> (
        Term.tick e.core;
        match obligation.Session.obligation_meta with
        | Term.VFlex (owner, _) when owner = meta -> (
            match Eval.force e.core obligation.obligation_type with
            | Term.VDef (data, _)
              when Session.Ids.find_opt e.session.fields projection
                   = Some (data, field) ->
                expand_eta e meta obligation;
                Term.meta_solved e.core meta
            | _ -> false)
        | _ -> find (remaining - 1) rest)
  in
  (not (Term.meta_frozen e.core meta)) && find 32 e.obligations

(* A path endpoint can mention the same projection of a hidden record
   below many binders. Waiting for the first failed comparison can
   enqueue an equation at every occurrence. Use matching projections
   only to request typed eta expansion. Ordinary conversion still has
   to determine every field and check both endpoints. *)
let prepare_path_endpoints (e : Session.state) ~first token inferred expected =
  let st = e.core in
  match (inferred, expected, e.obligations) with
  | ( Term.VDef (id, [ Term.EApp y; Term.EApp x; Term.EApp _; Term.EApp _ ]),
      Term.VDef (other, [ Term.EApp y'; Term.EApp x'; Term.EApp _; Term.EApp _ ]),
      obligation :: _ )
    when id >= 0 && id = st.faces.path && other = id
         && first < Term.meta_count st
         && obligation.obligation_token = token
         && st.call_inference = Term.Unique
         && st.solution_trail = None && st.operand_capture = None
         && not (Eval.rewriting_active st) ->
      (* Only inspect existing operands. Give each endpoint its own
         budget so a shared tree on one side cannot starve the other. *)
      let remaining = ref 0 and attempts = ref 0 in
      let rec visit depth a b =
        if !remaining > 0 && !attempts > 0 then (
          decr remaining;
          Term.tick st;
          if a != b then
            match (a, b) with
            | ( Term.VFlex (meta, Term.EProj (i, projection) :: _),
                Term.VRigid (_, [ Term.EProj (j, p) ]) )
              when i = j && projection = p && meta >= first
                   && Term.meta_origin st meta = token
                   && not (Term.meta_solved st meta) ->
                decr attempts;
                ignore (expand_projected_type e meta i projection)
            | Term.VDef (i, xs), Term.VDef (j, ys)
            | Term.VRigid (i, xs), Term.VRigid (j, ys)
              when depth > 0 && i = j ->
                spine (depth - 1) xs ys
            | Term.VCon (i, xs), Term.VCon (j, ys) when depth > 0 && i = j ->
                fields (depth - 1) xs ys
            | _ -> ())
      and spine depth xs ys =
        if !remaining > 0 && !attempts > 0 then
          match (xs, ys) with
          | Term.EApp a :: xs, Term.EApp b :: ys ->
              visit depth a.operand_raw b.operand_raw;
              spine depth xs ys
          | Term.EProj (i, p) :: xs, Term.EProj (j, q) :: ys when i = j && p = q
            ->
              decr remaining;
              Term.tick st;
              spine depth xs ys
          | _ -> ()
      and fields depth xs ys =
        if !remaining > 0 && !attempts > 0 then
          match (xs, ys) with
          | a :: xs, b :: ys ->
              visit depth a.Term.operand_raw b.Term.operand_raw;
              fields depth xs ys
          | _ -> ()
      in
      let prepare a b =
        remaining := 64;
        attempts := 4;
        visit 5 a.Term.operand_raw b.Term.operand_raw
      in
      prepare x x';
      prepare y y'
  | _ -> ()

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
let refine_to_function ?(guard = false) (e : Session.state) ctx token binder
    type_ =
  let core = e.core in
  let head =
    match Eval.force core type_ with
    | Term.VFlex (meta, Term.EProj (field, projection) :: _)
      when e.defer_local_types && (not e.shadowing)
           && Options.cubical e.options = `None
           && binder.Term.visibility = Term.Explicit
           && expand_projected_type e meta field projection ->
        Eval.force core type_
    | other -> other
  in
  match head with
  | Term.VFlex (_, spine)
    when List.for_all
           (function Term.EApp _ -> true | Term.EProj _ -> false)
           spine ->
      let arguments level =
        List.rev_map
          (function
            | Term.EApp value ->
                let value = Eval.force_operand e.core value in
                Eval.quote core level value
            | Term.EProj _ ->
                raise (Term.Internal "projection in a metavariable spine"))
          spine
      in
      let apply meta level =
        List.fold_left
          (fun fn argument -> Term.App (fn, argument))
          (Term.Meta meta) (arguments level)
      in
      (* Over a spine of distinct variables the new metavariables take the
         same spine. Over another spine they could never be solved from it,
         so they range over the context instead. *)
      let pattern =
        let rec distinct seen = function
          | [] -> true
          | Term.EApp value :: rest -> (
              let value = Eval.force_operand e.core value in
              match Eval.force core value with
              | Term.VRigid (level, []) when not (List.mem level seen) ->
                  distinct (level :: seen) rest
              | _ -> false)
          | Term.EProj _ :: _ -> false
        in
        distinct [] spine
      in
      let domain, codomain =
        if pattern then
          ( Eval.eval core ctx.Context.env
              (apply (Term.fresh_meta core) ctx.level),
            Term.App (apply (Term.fresh_meta core) (ctx.level + 1), Term.Var 0)
          )
        else
          let domain = Eval.eval core ctx.env (Session.fresh_meta e ctx) in
          (domain, Session.fresh_meta e (Session.bind e ctx "" binder domain))
      in
      let function_type =
        Term.VPi (binder, domain, { Term.env = ctx.env; Term.body = codomain })
      in
      if guard then (
        Term.set_origin core token;
        Unify.postpone_guarded core ctx.level type_ function_type)
      else Session.unify e ctx token type_ function_type;
      Some
        (match Eval.force core type_ with
        | Term.VPi _ as solved -> solved
        | _ -> function_type)
  | _ -> None
