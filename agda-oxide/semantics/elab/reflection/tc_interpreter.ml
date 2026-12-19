module Values = Reflection_values
module Terms = Reflected_terms
module Declarations = Reflection_declarations
module Queries = Reflection_queries
module ReflectedData = Reflection_datatypes

let rec run (r : Values.run) ctx computation continuations =
  let e = r.e in
  Term.tick e.Session.core;
  (* An instance can decide which TC operation to perform. Resolve only
     that blocker and only outside trials, where the instance term is
     retained for termination checking. *)
  let operation =
    if Option.is_none e.core.solution_trail then
      Heads.force_indexed_type e computation
    else Eval.force e.core computation
  in
  match operation with
  | Term.VDef (id, spine) -> (
      let operation = List.assoc_opt id r.operations in
      Declarations.check_operation r operation;
      (if r.strict then
         match operation with
         | Some
             ( "AGDATCMUNIFY" | "AGDATCMCATCHERROR" | "AGDATCMTYPEERROR"
             | "AGDATCMRETURN" | "AGDATCMBIND" ) ->
             ()
         | _ ->
             Session.unsupported e r.token
               "noConstraints outside unification and error handling");
      match (operation, Values.arguments r spine) with
      | Some "AGDATCMRETURN", [ _; _; value ] -> (
          match Eval.captured_operand e.core computation with
          | Some operand ->
              proceed_result r ctx
                (Declarations.With_operand (value, operand))
                continuations
          | None -> proceed r ctx value continuations)
      | Some "AGDATCMBIND", [ _; _; _; _; first; next ] ->
          run r ctx first (Declarations.Then (next, continuations))
      | Some "AGDATCMRUNSPECULATIVE", [ _; _; computation ] ->
          proceed r ctx (speculative r ctx computation) continuations
      | Some "AGDATCMNOCONSTRAINTS", [ _; _; computation ] ->
          proceed_result r ctx (unconstrained r ctx computation) continuations
      | Some "AGDATCMUNIFY", [ left; right ] ->
          unify r ctx left right;
          if !(r.catching) > 0 then Declarations.wake_branch e;
          proceed r ctx (Term.VCon (r.unit, [])) continuations
      | Some "AGDATCMTYPEERROR", [ _; _; parts ] ->
          raise (Values.Failed (Declarations.message r ctx parts))
      | Some "AGDATCMFORMATERRORPARTS", [ parts ] ->
          proceed r ctx (Declarations.format_parts r ctx parts) continuations
      | Some "AGDATCMCATCHERROR", [ _; _; first; handler ] ->
          proceed_result r ctx (catch r ctx first handler) continuations
      | Some "AGDATCMGETCONTEXT", [] ->
          proceed r ctx (Session.eval e ctx (context r ctx)) continuations
      | Some "AGDATCMINFERTYPE", [ term ] ->
          let checked, type_ = Queries.inferred r ctx term in
          Declarations.check_hole r checked;
          (* Rechecking an opaque argument can yield an independent type.
             Only its normal form is requested here. *)
          let normalising = !(r.normalising) && Queries.can_reflect r type_ in
          let sort = lazy (Queries.sort_of r ctx type_) in
          let result =
            match Values.view r term with
            | Term.VCon (id, _) when id = r.kit.def && not normalising -> (
                match Queries.inferred_signature r ctx checked sort with
                | Some source -> Session.eval e ctx source
                | None -> Values.withhold r ctx type_ sort)
            | Term.VCon (id, _) when id = r.kit.meta && not normalising -> (
                (* [inferred] has checked that this is a hole from this run. *)
                match Queries.clause_type r ctx checked type_ sort with
                | Some source -> Session.eval e ctx source
                | None -> Values.withhold ~inferred_hole:true r ctx type_ sort)
            | Term.VCon (id, [ index; spine ])
              when id = r.kit.var && (not normalising) && r.clause = None
                   && r.inserted = []
                   &&
                   match Values.view r (Eval.force_operand e.core spine) with
                   | Term.VCon (nil, []) -> nil = r.kit.nil
                   | _ -> false -> (
                let domain =
                  let position =
                    Values.natural r (Eval.force_operand e.core index)
                  in
                  Option.bind (Values.variable r ctx position) (fun index ->
                      let cell = Context.drop index ctx.env in
                      List.assq_opt cell e.parameter_domains)
                in
                let reflect operand =
                  Quotation.reflect_operand ~domain:true
                    ~withhold:(fun v ty ->
                      Session.quote e ctx (Values.withhold r ctx v (lazy ty)))
                    e ctx r.kit r.token operand sort
                in
                let reflected =
                  match domain with
                  | Some operand -> reflect operand
                  | None -> Queries.clause_type r ctx checked type_ sort
                in
                match reflected with
                | Some term -> Session.eval e ctx term
                | None -> Values.withhold r ctx type_ sort)
            | _ -> Queries.quote_value r ctx ~normalising type_ sort
          in
          proceed r ctx result continuations
      | Some "AGDATCMCHECKTYPE", [ term; type_ ]
        when match (Values.view r term, Values.view r type_) with
             | Term.VCon (t, []), Term.VCon (ty, []) ->
                 t = r.kit.unknown && ty = r.kit.unknown
             | _ -> false ->
          (* The descriptor can live in Setω. Infer its type from use,
             and check the solution against that type like a tactic hole. *)
          let domain = Session.eval e ctx (Session.fresh_meta e ctx) in
          let hole = Metas.typed_meta e ctx r.token domain in
          proceed r ctx
            (Declarations.reflect_hole r ctx hole domain)
            continuations
      | Some "AGDATCMCHECKTYPE", [ term; type_ ] ->
          let normalising = !(r.normalising) && Queries.can_reflect r term in
          let type_ = Session.eval e ctx (fst (Terms.type_of r ctx type_)) in
          let term = Terms.unreflect r ctx term type_ in
          proceed r ctx
            (Queries.quote_value r ctx ~normalising (Session.eval e ctx term)
               (lazy type_))
            continuations
      | Some (("AGDATCMNORMALISE" | "AGDATCMREDUCE") as operation), [ term ]
        -> (
          let type_ = Session.eval e ctx (Session.fresh_meta e ctx) in
          (* Both operations infer the reflected expression. Leave
             trailing hidden binders available to the reducer. *)
          let source = term in
          let term = Terms.unreflect ~infer:true r ctx term type_ in
          match Declarations.restricted_head r ctx source term type_ with
          | Some head -> proceed r ctx head continuations
          | None ->
              let value = Session.eval e ctx term in
              let normalising =
                operation = "AGDATCMNORMALISE" && Queries.can_reflect r value
              in
              let result =
                match
                  if operation = "AGDATCMREDUCE" then
                    let checked =
                      if Queries.can_reflect r source then Some term else None
                    in
                    Declarations.reduced_head r ctx checked value (lazy type_)
                  else None
                with
                | Some head -> head
                | None ->
                    Queries.quote_value r ctx ~normalising value (lazy type_)
              in
              proceed r ctx result continuations)
      | Some "AGDATCMQUOTEOMEGATERM", [ type_; value ]
      | Some "AGDATCMQUOTETERM", [ _; type_; value ] ->
          let reflected =
            if Queries.mentions_stand_in r value then
              (* A lambda can close over a withheld value that its solved
                 metavariables discard. Require a fully representable normal
                 form before retaining it. Only expose it on request. *)
              let normal =
                match value with
                | Term.VLam _ ->
                    Quotation.reflect_normal_form e ctx r.kit value (lazy type_)
                | _ -> None
              in
              let reject () =
                Session.unsupported e r.token
                  "quoteTC of a value that holds a withheld term"
              in
              match normal with
              | Some term when !(r.normalising) -> Session.eval e ctx term
              | Some _ -> Values.withhold r ctx value (lazy type_)
              | None -> (
                  match Eval.force e.core value with
                  | Term.VFlex (_, spine)
                    when (not !(r.normalising))
                         && List.exists
                              (function Term.EProj _ -> true | _ -> false)
                              spine ->
                      (* A pending instance projection can carry a function
                         argument that discards a withheld input. Read back
                         the spine, then check it again before retaining it.
                         Keep the unresolved application opaque. *)
                      let term = Eval.quote e.core ctx.level value in
                      if Quotation.contains_stand_in e.core term then reject ();
                      let reduced = Session.eval e ctx term in
                      if Queries.mentions_stand_in r reduced then reject ()
                      else Values.withhold r ctx reduced (lazy type_)
                  | _ -> reject ())
            else if !(r.normalising) then
              Queries.quote_value r ctx ~normalising:true value (lazy type_)
            else
              match
                Option.bind (Eval.captured_operand e.core computation)
                  (fun operand ->
                    Quotation.reflect_operand
                      ~withhold:(fun v ty ->
                        Session.quote e ctx (Values.withhold r ctx v (lazy ty)))
                      e ctx r.kit r.token operand
                      (lazy type_))
              with
              | Some term -> Session.eval e ctx term
              | None -> Values.withhold r ctx value (lazy type_)
          in
          proceed r ctx reflected continuations
      | Some "AGDATCMUNQUOTETERM", [ _; type_; term ] ->
          let has_syntax = Queries.can_reflect r term in
          let body = Terms.unreflect r ctx term type_ in
          let value = Session.eval e ctx body in
          if has_syntax then
            proceed_result r ctx
              (Declarations.With_operand
                 (value, { Term.env = ctx.Context.env; Term.body }))
              continuations
          else proceed r ctx value continuations
      | Some "AGDATCMGETTYPE", [ name_value ] ->
          let id = Declarations.type_query_name r name_value in
          proceed r ctx (Queries.get_type r ctx id) continuations
      | Some "AGDATCMGETDEFINITION", [ name_value ] ->
          proceed r ctx
            (Queries.definition r ctx (Values.name r name_value))
            continuations
      | Some "AGDATCMEXTENDCONTEXT", [ _; _; text; argument; computation ] ->
          let (binder : Term.binder), domain =
            Queries.context_entry r ctx text argument
          in
          let inner = Session.bind e ctx binder.Term.name binder domain in
          (* Agda normalises the result before checking for an escape. *)
          let value =
            Declarations.returned_value
              (run r inner computation Declarations.Done)
          in
          if Queries.mentions_level e value ctx.level then
            raise
              (Values.Failed
                 ("Local variable '" ^ (binder : Term.binder).name
                ^ "' escaping in result of extendContext"));
          proceed r ctx value continuations
      | Some "AGDATCMINCONTEXT", [ _; _; telescope; computation ] ->
          let inner =
            List.fold_left
              (fun inner entry ->
                match Values.view r entry with
                | Term.VCon (_, [ text; argument ]) ->
                    let text = Eval.force_operand r.e.Session.core text in
                    let argument =
                      Eval.force_operand r.e.Session.core argument
                    in
                    let (binder : Term.binder), domain =
                      Queries.context_entry r inner text argument
                    in
                    Session.bind e inner binder.Term.name binder domain
                | value -> Values.non_canonical r ~value "telescope")
              r.origin
              (List.rev (Values.items r telescope))
          in
          proceed_result r ctx
            (run r inner computation Declarations.Done)
            continuations
      | Some "AGDATCMWITHREDUCEDEFS", [ _; _; options; computation ] ->
          let excluded = Declarations.exclusions r options in
          if excluded = r.excluded then run r ctx computation continuations
          else
            let depth = Term.depth e.core in
            Term.enter e.core;
            let result =
              Fun.protect
                ~finally:(fun () -> Term.restore_depth e.core depth)
                (fun () ->
                  run { r with excluded } ctx computation Declarations.Done)
            in
            proceed_result r ctx result continuations
      | Some "AGDATCMASKREDUCEDEFS", [] ->
          let names = Declarations.excluded_names r ctx in
          proceed r ctx
            (Term.VCon
               ( Declarations.sigma_pair r,
                 [
                   { Term.operand_raw = names };
                   { Term.operand_raw = Queries.bool_value r false };
                 ] ))
            continuations
      | Some "AGDATCMWITHNORMALISATION", [ _; _; flag; computation ] ->
          let previous = !(r.normalising) in
          r.normalising := Queries.boolean r flag;
          let value =
            Fun.protect
              ~finally:(fun () -> r.normalising := previous)
              (fun () -> run r ctx computation Declarations.Done)
          in
          proceed_result r ctx value continuations
      | Some "AGDATCMASKNORMALISATION", [] ->
          proceed r ctx (Queries.bool_value r !(r.normalising)) continuations
      | Some "AGDATCMISMACRO", [ name_value ] ->
          proceed r ctx
            (Queries.bool_value r
               (Session.Ids.mem e.session.macros (Values.name r name_value)))
            continuations
      (* Agda's [NeedOptionAllowExec], which [catchTC] catches. agx refuses
         the option itself: the checker would run a program while it checks,
         and agx keeps process I/O out of it. *)
      | Some "AGDATCMEXEC", [ _; _; _ ] ->
          raise
            (Values.Failed
               "Option --allow-exec needed to call external commands from \
                macros")
      | Some "AGDATCMCOMMIT", [] ->
          (* Agda's checkpoint is read when resuming a blocked computation.
             Blocking is still refused here. On a completed run the current
             solutions stay live and catchTC keeps its own rollback point. *)
          if Lazy.is_val r.generation && (Lazy.force r.generation).dirty then
            raise Values.Commit_after_definition;
          proceed r ctx (Term.VCon (r.unit, [])) continuations
      | Some "AGDATCMDEBUGPRINT", [ key; level; parts ] ->
          Declarations.debug_print r ctx key level parts;
          proceed r ctx (Term.VCon (r.unit, [])) continuations
      | Some "AGDATCMFRESHNAME", [ text ] ->
          let generation = Declarations.generating r "freshName" in
          let id = Declarations.reserve e (Values.text_of r text) in
          Hashtbl.replace generation.reserved id None;
          proceed r ctx (Term.VLit (Term.Name (Term.Defined_name id)))
            continuations
      | Some "AGDATCMDECLAREDEF", [ argument; type_ ] ->
          Declarations.declare_definition r ~postulate:false argument type_;
          proceed r ctx (Term.VCon (r.unit, [])) continuations
      | Some "AGDATCMDECLAREPOSTULATE", [ argument; type_ ] ->
          Declarations.declare_definition r ~postulate:true argument type_;
          proceed r ctx (Term.VCon (r.unit, [])) continuations
      | Some "AGDATCMDECLAREDATA", [ name_value; parameters; type_ ] ->
          ReflectedData.declare r name_value parameters type_;
          proceed r ctx (Term.VCon (r.unit, [])) continuations
      | Some "AGDATCMDEFINEDATA", [ name_value; constructors ] ->
          ReflectedData.define r name_value (Values.items r constructors);
          proceed r ctx (Term.VCon (r.unit, [])) continuations
      | Some "AGDATCMDEFINEFUN", [ name_value; clauses ] ->
          Declarations.define_function r name_value (Values.items r clauses)
            continuations;
          proceed r ctx (Term.VCon (r.unit, [])) continuations
      | Some _, _ ->
          Session.unsupported e r.token
            ("the TC operation "
            ^ Values.short_name (Term.global e.core id).Term.name)
      | None, _ -> Values.non_canonical r "type checking computation")
  | value -> Values.non_canonical r ~value "type checking computation"

(* The second component selects the state for the continuation.
   Unwinding the nested trail also undoes committed inner actions. *)
and speculative (r : Values.run) ctx computation =
  let core = r.e.core in
  let within, restore = Values.checkpoint r in
  let exception Discard of Term.value in
  match
    Unify.undo_on_error core (fun () ->
        within @@ fun () ->
        let result =
          Declarations.returned_value
            (settled "runSpeculative" r ctx computation)
        in
        match Values.view r result with
        | Term.VCon (id, [ item; flag ]) when id = Declarations.sigma_pair r ->
            if Queries.boolean r (Eval.force_operand core flag) then
              Eval.force_operand core item
            else (
              Values.require_data r item.Term.operand_raw;
              raise (Discard item.operand_raw))
        | value -> Values.non_canonical r ~value "runSpeculative result")
  with
  | value -> value
  | exception Discard value ->
      restore ();
      value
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
        if not (Term.meta_solved core i) then unsupported ()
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

(* Agda's [getContext]: the variables of the context, innermost first. A
   slot that a clause defines to a value is not a variable. The names and
   argument information are Agda's. A request for normal forms can use
   the evaluated type in the prefix before its binder. Otherwise keep
   the type opaque, since evaluation can have erased its written head. *)
and context (r : Values.run) ctx =
  let e = r.e in
  let pair = Declarations.sigma_pair r in
  let rec entries slot binders telescope env =
    match (binders, telescope, env) with
    | ( (binder : Term.binder) :: binders,
        (type_ : Term.term Lazy.t) :: telescope,
        value :: env ) -> (
        let value = Eval.force_operand r.e.Session.core value in
        Term.tick e.core;
        let rest () = entries (slot - 1) binders telescope env in
        match value with
        | Term.VRigid (found, []) when found = slot ->
            let name = if binder.Term.name = "" then "_" else binder.name in
            let type_ = Lazy.force type_ in
            let inner = Context.truncate ctx slot in
            let sort = lazy (Queries.reflected_sort r inner type_) in
            let value = Session.eval e inner type_ in
            (* A later split may replace a preceding variable by a term
               mentioning a newer slot. Never quote it in the short prefix. *)
            let escapes = ref false in
            Context.iter_free_levels ctx.level
              (fun i -> if i >= slot then escapes := true)
              (Eval.quote e.core ctx.level value);
            let domain =
              if !escapes then
                Eval.quote e.core ctx.level (Values.withheld_value r)
              else
                let normalising =
                  r.excluded = Values.No_exclusions
                  && !(r.normalising)
                  && Queries.can_reflect r value
                in
                Eval.quote e.core ctx.level
                  (Queries.quote_value r inner ~normalising value sort)
            in
            Quotation.construct pair
              [ Term.Lit (Term.text name); Quotation.arg r.kit binder domain ]
            :: rest ()
        | _ -> rest ())
    | _ -> []
  in
  Quotation.list r.kit
    (entries (ctx.level - 1) ctx.binders ctx.telescope ctx.env)

(* Agda's [tcUnify] checks the two sides at a common type. A projected
   lambda needs the record type before its clauses can be planned. Use
   the type supplied by the hole on the right in that case. *)
and unify (r : Values.run) ctx left right =
  let e = r.e in
  let type_ = Session.eval e ctx (Session.fresh_meta e ctx) in
  let left, right =
    match Eval.force e.Session.core left with
    | Term.VCon (id, _)
      when id = Lazy.force r.pattern_lambda
           &&
           match Eval.force e.core right with
           | Term.VCon (tag, _) -> tag = r.kit.meta
           | _ -> false ->
        let right = Terms.unreflect r ctx right type_ in
        (Terms.unreflect r ctx left type_, right)
    | _ ->
        let left = Terms.unreflect r ctx left type_ in
        (left, Terms.unreflect r ctx right type_)
  in
  Declarations.check_hole r left;
  (try
     Unify.equate e.core ctx.Context.level (Session.eval e ctx left)
       (Session.eval e ctx right)
   with Term.Mismatch ->
     raise
       (Values.Failed
          (Session.show e ctx (Session.eval e ctx left)
          ^ " != "
          ^ Session.show e ctx (Session.eval e ctx right))));
  remember r ctx left right;
  remember r ctx right left

(* Keep the term that [unify] gave a hole, for [quoteTerm]. *)
and remember (r : Values.run) ctx hole term =
  match Term.spine_view [] hole with
  | Term.Meta meta, _ -> (
      match Session.Generated.find_opt meta !(r.holes) with
      | Some (written, _, _) when written == hole ->
          r.e.unquoted <-
            (meta, (hole, term, ctx.Context.level))
            :: List.remove_assoc meta r.e.unquoted
      | _ -> ())
  | _ -> ()

(* Check what the computation left that can be checked now: the types of
   the solutions it found and the lambdas whose domains they settled. Agda
   checks both at once, inside [catchTC]; agx defers them. The obligations
   from before the computation, [earlier] and [constructors], are left for
   later. *)
and settle_new (r : Values.run) earlier constructors =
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
and settle_branch_instances (r : Values.run) first earlier =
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

(* [catchTC first handler]: the effects of a failed [first] are undone, as
   Agda restores its state. Unguarded level equations can follow the
   computation. Other unresolved constraints still prevent a commit. *)
and catch (r : Values.run) ctx first handler =
  let e = r.e in
  Terms.settle_tactic_instances r;
  let result = ref None in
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
          result := Some (run r ctx first Declarations.Done);
          settle_new r obligations constructor_obligations;
          (* Retry only the equations introduced by this branch. *)
          let rec recent acc pending =
            if pending == saved then List.rev acc
            else
              match pending with
              | [] ->
                  Session.unsupported e r.token
                    "catchTC across a changed constraint queue"
              | eq :: rest ->
                  Term.tick e.core;
                  recent (eq :: acc) rest
          in
          e.core.postponed <- recent [] e.core.postponed;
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
              let level_bound (p : Term.postponed) =
                Term.tick e.core;
                (not p.Term.guarded)
                &&
                match (Eval.force e.core p.left, Eval.force e.core p.right) with
                | Term.VLevel _, (Term.VFlex _ | Term.VRigid _ | Term.VLevel _)
                | (Term.VFlex _ | Term.VRigid _), Term.VLevel _ ->
                    true
                | _ -> false
              in
              if List.for_all level_bound e.core.postponed then (
                pending := e.core.postponed;
                e.core.postponed <- outer)
        with
        | Values.Failed _ -> raise Term.Mismatch
        | Session.Error diagnostic when Declarations.recoverable diagnostic ->
            raise Term.Mismatch)
  with
  | Unify.Fits ->
      e.core.postponed <- !pending @ e.core.postponed;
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
