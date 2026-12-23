module Values = Reflection_values
module Terms = Reflected_terms
module Declarations = Reflection_declarations
module Queries = Reflection_queries
module Trials = Reflection_trials

(* Check new solutions and lambdas whose domains they settled. Agda
   checks both at once, inside [catchTC]; agx defers them. The obligations
   from before the computation, [earlier] and [constructors], are left for
   later. *)
let settle_new (r : Values.run) earlier constructors =
  let e = r.e in
  (* New obligations are put in front of the earlier ones. *)
  let rec fresh earlier = function
    | obligations when obligations == earlier -> []
    | obligation :: rest -> obligation :: fresh earlier rest
    | [] -> []
  in
  e.Session.obligations <- fresh earlier e.obligations;
  Fun.protect
    ~finally:(fun () -> e.obligations <- e.obligations @ earlier)
    (fun () -> Metas.settle e);
  e.constructor_obligations <- fresh constructors e.constructor_obligations;
  Fun.protect
    ~finally:(fun () ->
      e.constructor_obligations <- e.constructor_obligations @ constructors)
    (fun () -> ignore (Metas.settle_constructors e))

(* Retry only the instance goals introduced by this branch. A delayed
   instance mismatch must not turn into a successful fallback. *)
let settle_branch_instances (r : Values.run) first earlier =
  let e = r.e in
  let rec collect acc = function
    | (goal : Session.instance_obligation) :: rest
      when goal.instance_token = r.token
           && goal.instance_path == e.path
           && Metas.instance_meta goal >= first ->
        Term.tick e.core;
        collect (goal :: acc) rest
    | tail when tail == earlier ->
        e.instance_obligations <- [];
        Fun.protect ~finally:(fun () ->
            e.instance_obligations <- e.instance_obligations @ earlier)
        @@ fun () ->
        let attempt = Instances.attempt ~record_from:first in
        List.iter
          (fun goal ->
            if not (Instances.run_obligation attempt e ~final:false goal) then
              e.instance_obligations <- goal :: e.instance_obligations)
          acc
    | _ -> ()
  in
  let unresolved () =
    Session.unsupported e r.token
      "catchTC of a computation that leaves constraints"
  in
  try
    collect [] e.instance_obligations;
    match Unify.retry e.core with None -> () | Some _ -> unresolved ()
  with
  | Term.Mismatch -> unresolved ()
  | Session.Error d when Declarations.recoverable d -> unresolved ()

(* The equations that a branch put in front of those from [before]. *)
let added_equations (r : Values.run) ~before =
  let core = r.e.core in
  let rec collect added pending =
    if pending == before then List.rev added
    else
      match pending with
      | [] ->
          Session.unsupported r.e r.token
            "catchTC across a changed constraint queue"
      | equation :: rest ->
          Term.tick core;
          collect (equation :: added) rest
  in
  collect [] core.postponed

let is_level_bound (e : Session.state) (equation : Term.postponed) =
  Term.tick e.core;
  (not equation.guarded)
  &&
  match (Eval.force e.core equation.left, Eval.force e.core equation.right) with
  | Term.VLevel _, (Term.VFlex _ | Term.VRigid _ | Term.VLevel _)
  | (Term.VFlex _ | Term.VRigid _), Term.VLevel _ ->
      true
  | _ -> false

(* An extension leaves strict mode active under the binder. Its
   own obligations must also settle before noConstraints returns. *)
let check_strict (r : Values.run) operation =
  match operation with
  | Some
      ( "AGDATCMUNIFY" | "AGDATCMCATCHERROR" | "AGDATCMTYPEERROR"
      | "AGDATCMRETURN" | "AGDATCMBIND" | "AGDATCMEXTENDCONTEXT" ) ->
      ()
  | _ when r.strict ->
      Session.unsupported r.e r.token
        "noConstraints outside unification and error handling"
  | _ -> ()

(* The context that a telescope of names and argument types describes. *)
let telescope_context (r : Values.run) telescope =
  let e = r.e in
  let extend ctx entry =
    match Values.view r entry with
    | Term.VCon (_, [ text; argument ]) ->
        let text = Eval.force_operand e.core text in
        let argument = Eval.force_operand e.core argument in
        let (binder : Term.binder), domain =
          Queries.context_entry r ctx text argument
        in
        Session.bind e ctx binder.name binder domain
    | value -> Values.non_canonical r ~value "telescope"
  in
  List.fold_left extend r.origin (List.rev (Values.items r telescope))

let rec run r ctx computation continuations =
  evaluate None r ctx computation continuations

and evaluate publish (r : Values.run) ctx computation continuations =
  let e = r.e in
  Term.tick e.Session.core;
  (* An instance can decide which TC operation to perform. Resolve only
     that blocker and only outside trials, where the instance term is
     retained for termination checking. *)
  let reduced =
    if Option.is_none e.core.solution_trail then
      Heads.force_indexed_type e computation
    else Eval.force e.core computation
  in
  match reduced with
  | Term.VDef (id, spine) -> (
      let operation = List.assoc_opt id r.operations in
      Declarations.check_operation r operation;
      check_strict r operation;
      let arguments = Values.arguments r spine in
      match operation with
      | None -> Values.non_canonical r "type checking computation"
      | Some operation -> (
          match (operation, arguments, publish) with
          (* The signature stays private until the trial succeeds. *)
          | "AGDATCMDECLAREDEF", [ argument; type_ ], Some slot ->
              slot :=
                Declarations.prepare_definition r ~postulate:false argument
                  type_;
              proceed r ctx (Term.VCon (r.unit, [])) continuations
          | _ ->
              perform r ctx ~computation ~id operation arguments continuations))
  | value -> Values.non_canonical r ~value "type checking computation"

(* The operations that run a computation or need the continuation. The others
   only give a value. *)
and perform (r : Values.run) ctx ~computation ~id operation arguments
    continuations =
  match (operation, arguments) with
  | "AGDATCMRETURN", [ _; _; value ] ->
      let result =
        match Eval.captured_operand r.e.core computation with
        | Some operand -> Declarations.With_operand (value, operand)
        | None -> Declarations.Evaluated value
      in
      proceed_result r ctx result continuations
  | "AGDATCMBIND", [ _; _; _; _; first; next ] ->
      run r ctx first (Declarations.Then (next, continuations))
  | "AGDATCMCATCHERROR", [ _; _; first; handler ] ->
      proceed_result r ctx (catch r ctx first handler) continuations
  | "AGDATCMRUNSPECULATIVE", [ _; _; task ] ->
      proceed r ctx (speculative r ctx task) continuations
  | "AGDATCMNOCONSTRAINTS", [ _; _; task ] ->
      proceed_result r ctx (unconstrained r ctx task) continuations
  | "AGDATCMEXTENDCONTEXT", [ _; _; text; argument; task ] ->
      proceed r ctx (extended r ctx text argument task) continuations
  | "AGDATCMINCONTEXT", [ _; _; telescope; task ] ->
      let inner = telescope_context r telescope in
      proceed_result r ctx (run r inner task Declarations.Done) continuations
  | "AGDATCMWITHNORMALISATION", [ _; _; flag; task ] ->
      proceed_result r ctx (normalising r ctx flag task) continuations
  | "AGDATCMWITHREDUCEDEFS", [ _; _; options; task ] -> (
      match Reflection_definitions.reduce r ctx options task with
      | Projected result -> proceed r ctx result continuations
      | Exclude excluded when excluded = r.excluded ->
          run r ctx task continuations
      | Exclude excluded ->
          proceed_result r ctx (excluding r ctx excluded task) continuations)
  | "AGDATCMUNQUOTETERM", [ _; type_; term ] ->
      proceed_result r ctx
        (Tc_operations.unquote_term r ctx type_ term)
        continuations
  | "AGDATCMDEFINEFUN", [ name; clauses ] ->
      Declarations.define_function r name (Values.items r clauses) continuations;
      proceed r ctx (Term.VCon (r.unit, [])) continuations
  | _ -> (
      match Tc_operations.perform r ctx ~computation operation arguments with
      | Some value -> proceed r ctx value continuations
      | None ->
          Session.unsupported r.e r.token
            ("the TC operation "
            ^ Values.short_name (Term.global r.e.core id).Term.name))

and extended (r : Values.run) ctx text argument task =
  let e = r.e in
  let (binder : Term.binder), domain =
    Trials.context_entry r ctx text argument
  in
  let inner = Session.bind e ctx binder.name binder domain in
  (* Agda normalises the result before checking for an escape. *)
  let value =
    Declarations.returned_value (run r inner task Declarations.Done)
  in
  if Queries.mentions_level e value ctx.level then
    raise
      (Values.Failed
         ("Local variable '" ^ binder.name
        ^ "' escaping in result of extendContext"));
  value

and normalising (r : Values.run) ctx flag task =
  let previous = !(r.normalising) in
  r.normalising := Queries.boolean r flag;
  Fun.protect
    ~finally:(fun () -> r.normalising := previous)
    (fun () -> run r ctx task Declarations.Done)

and excluding (r : Values.run) ctx excluded task =
  let core = r.e.core in
  let depth = Term.depth core in
  Term.enter core;
  Fun.protect
    ~finally:(fun () -> Term.restore_depth core depth)
    (fun () -> run { r with excluded } ctx task Declarations.Done)

(* The second component selects the state for the continuation.
   Unwinding the nested trail also undoes committed inner actions. *)
and speculative (r : Values.run) ctx computation =
  let core = r.e.core in
  let first = Term.meta_count core in
  let within, restore = Values.checkpoint r in
  let exception Discard of Term.value in
  match
    Unify.undo_on_error core (fun () ->
        within @@ fun () ->
        let result =
          Declarations.returned_value
            (settled "runSpeculative"
               { r with speculating = true }
               ctx computation)
        in
        match Values.view r result with
        | Term.VCon (id, [ item; flag ]) when id = Declarations.sigma_pair r ->
            if Queries.boolean r (Eval.force_operand core flag) then
              Eval.force_operand core item
            else
              let value =
                Trials.discarded_value r first ctx item.Term.operand_raw
              in
              raise (Discard value)
        | value -> Values.non_canonical r ~value "runSpeculative result")
  with
  | value -> value
  | exception Discard value ->
      restore ();
      value
  | exception Trials.Telescope term ->
      restore ();
      r.withheld := true;
      Session.eval r.e ctx term
  | exception Term.Mismatch ->
      restore ();
      raise (Values.Failed "runSpeculative: incompatible equations")
  | exception error ->
      restore ();
      raise error

(* As in Agda's [reallyNoConstraints], solve the new problem before
   resuming the surrounding action. Keep its equations separate, and
   check that even non-blocking obligations have been discharged. *)
and unconstrained (r : Values.run) ctx computation =
  settled "noConstraints" { r with strict = true } ctx computation

and settled operation (r : Values.run) ctx computation =
  let e = r.e in
  let core = e.Session.core in
  let unsupported () =
    Session.unsupported e r.token (operation ^ " with pending obligations")
  in
  let outer = core.postponed and first = Term.meta_count core in
  let obligations = e.obligations
  and constructors = e.constructor_obligations
  and instances = e.instance_obligations
  and sizes = !(e.size_constraints)
  and domains = !(e.size_domain_checks) in
  core.postponed <- [];
  Fun.protect
    ~finally:(fun () -> core.postponed <- outer)
    (fun () ->
      let result = run r ctx computation Declarations.Done in
      let discard =
        Trials.discarded_holes r first operation result obligations
      in
      settle_new r obligations constructors;
      if Option.is_some (Unify.retry core) || core.postponed <> [] then
        unsupported ();
      if
        e.obligations != obligations
        || e.constructor_obligations != constructors
        || e.instance_obligations != instances
        || !(e.size_constraints) != sizes
        || !(e.size_domain_checks) != domains
      then unsupported ();
      for i = first to Term.meta_count core - 1 do
        Term.tick core;
        if not (discard i || Term.meta_solved core i) then unsupported ()
      done;
      result)

and proceed (r : Values.run) ctx value = function
  | Declarations.Done | Declarations.Final_local _ ->
      Declarations.Evaluated value
  | Declarations.Then (next, rest) ->
      run r ctx (Eval.apply r.e.core next value) rest

and proceed_result (r : Values.run) ctx result continuations =
  match (result, continuations) with
  | Declarations.Evaluated value, _ -> proceed r ctx value continuations
  | Declarations.With_operand (value, operand), Declarations.Then (next, rest)
    ->
      run r ctx (Eval.apply_with_operand r.e.core next value operand) rest
  | Declarations.With_operand _, (Declarations.Done | Declarations.Final_local _)
    ->
      result

(* [catchTC first handler]: the effects of a failed [first] are undone, as
   Agda restores its state. Unguarded level equations can follow the
   computation. Other unresolved constraints still prevent a commit. *)
and catch (r : Values.run) ctx first handler =
  let e = r.e in
  Terms.settle_tactic_instances r;
  let result = ref None in
  (* Only a direct first operation has no remaining continuation in the
     trial. Stage its signature until settlement succeeds. Nested actions
     and speculative computations cannot publish a declaration. *)
  let publish =
    if
      !(r.catching) = 0
      && (not (r.speculating || r.strict))
      && r.excluded = Values.No_exclusions
      && e.core.solution_trail = None
    then Some (ref (fun () -> ()))
    else None
  in
  let pending = ref [] in
  (* Nested alternatives can wake their parents' equations. Keep unrelated
     equations from the enclosing declaration outside the outermost trial. *)
  let outer = e.Session.core.postponed in
  let saved = if !(r.catching) = 0 then [] else outer in
  let obligations = e.obligations
  and constructor_obligations = e.constructor_obligations in
  let previous_instances = e.instance_obligations in
  let mark = Term.meta_count e.core in
  let within, restore = Values.checkpoint r in
  match
    Unify.trial ~commit:true r.e.core (fun () ->
        e.core.postponed <- saved;
        within @@ fun () ->
        try
          result :=
            Some
              (evaluate publish (Values.caught r) ctx first Declarations.Done);
          settle_new r obligations constructor_obligations;
          e.core.postponed <- added_equations r ~before:saved;
          match Unify.retry e.core with
          | Some _ -> raise Term.Mismatch
          | None ->
              if
                r.owns_trials && e.core.postponed <> []
                && e.instance_obligations != previous_instances
              then settle_branch_instances r mark previous_instances;
              (* A bound such as [a = a ⊔ b] can be settled by a later
                 [unify]. Preserve the exact queue tail required by the
                 trial, then return the bounds to its caller on success. *)
              if List.for_all (is_level_bound e) e.core.postponed then (
                pending := e.core.postponed;
                e.core.postponed <- outer)
        with
        | Values.Failed _ -> raise Term.Mismatch
        | Session.Error diagnostic when Declarations.recoverable diagnostic ->
            raise Term.Mismatch)
  with
  | Unify.Fits ->
      e.core.postponed <- !pending @ e.core.postponed;
      Option.iter (fun commit -> !commit ()) publish;
      Option.get !result
  | Unify.Different ->
      restore ();
      run r ctx handler Declarations.Done
  | Unify.Waits ->
      restore ();
      Session.unsupported r.e r.token
        "catchTC of a computation that leaves constraints"
  | exception error ->
      restore ();
      raise error
