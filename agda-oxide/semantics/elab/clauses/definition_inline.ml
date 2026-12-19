(* The generated projection is not part of the owner's termination
   group. Only reuse calls to completed definitions outside that group.
   Keep the original field syntax so a named call stays a named call. *)
let completed (e : Session.state) owner id =
  let outside pending =
    not
      (List.exists
         (fun (other, _) ->
           Term.tick e.core;
           id = other)
         pending)
  in
  id >= 0 && id < owner && outside e.group && outside e.pending
  && Option.is_none (Session.projection_site e id)
  &&
  match Term.global e.core id with
  | {
   sealed = false;
   definition =
     ( Term.Function { tree = Some _; builtin = None; _ }
     | Term.Datatype { defined = true; _ } );
   _;
  } ->
      true
  | _ -> false

(* Inferred levels can be closed. In a polymorphic method the
   inferred arguments can also select variables of the field lambda.
   Check that each solution consumes exactly its context arguments. *)
let parameter core term =
  let rec body arity remaining = function
    | Term.Lam (_, inner) when remaining > 0 ->
        Term.tick core;
        body arity (remaining - 1) inner
    | Term.Var slot -> remaining = 0 && slot >= 0 && slot < arity
    | Term.Def id -> remaining = 0 && id = Term.level_zero
    | _ -> false
  in
  let rec head count = function
    | Term.App (fn, Term.Var _) ->
        Term.tick core;
        head (count + 1) fn
    | Term.Meta m -> (
        match core.Term.metas.(m).solution with
        | Some (Term.VLevel (_, [])) -> count = 0
        | Some (Term.VLam (_, cl)) when count > 0 ->
            body count (count - 1) cl.body
        | _ -> false)
    | Term.Var _ | Term.Lit _ -> count = 0
    | _ -> false
  in
  head 0 term

let field e owner term =
  let rec call = function
    | Term.App (fn, arg) ->
        Term.tick e.Session.core;
        parameter e.core arg && call fn
    | Term.Def id -> completed e owner id
    | _ -> false
  in
  let rec method_body = function
    | Term.Lam (_, body) ->
        Term.tick e.core;
        method_body body
    | term -> call term
  in
  parameter e.core term || method_body term

(* A checked call can wait on a premise that instance search later
   solves. Inspect the same lambda body as for a direct solution. *)
let unmarked_lambda core unmarked = function
  | Term.VLam (_, closure) -> unmarked closure.body
  | Term.VBlocked (_, _, m) as value when m >= 0 && Term.meta_solved core m -> (
      match Eval.force core value with
      | Term.VLam (_, closure) -> unmarked closure.body
      | _ -> false)
  | _ -> false

(* Instance insertion in a macro can leave a solved alias or a method
   projected from one. Inspect the result under fresh rigid arguments
   only for those heads. A fixed ordinary data constructor cannot turn
   into an inline record constructor when the arguments are supplied.
   A projection from a sealed global also stays neutral under substitution.
   A rigid split can also leave a field of known function type. *)
let ordinary_result (e : Session.state) solution =
  let core = e.core in
  let rec receiver fuel = function
    | Term.App (fn, _) when fuel > 0 ->
        Term.tick core;
        receiver (fuel - 1) fn
    | Term.Meta _ -> true
    | _ -> false
  in
  let rec projected fuel term =
    if fuel = 0 then false
    else
      match term with
      | Term.Lam (_, body) | Term.App (body, _) ->
          Term.tick core;
          projected (fuel - 1) body
      | Term.Proj (term, _, _) -> receiver (fuel - 1) term
      | _ -> false
  in
  let function_result id spine =
    let global = Term.global core id in
    match global.definition with
    | Term.Function { tree = Some _; builtin = None; _ } -> (
        match
          Session.spine_type e global.type_value
            (Term.VDef (id, []))
            (List.rev spine)
        with
        | Some ty -> (
            match Eval.force core ty with Term.VPi _ -> true | _ -> false)
        | None -> false)
    | _ -> false
  in
  let rec result level value =
    match Eval.force core value with
    | Term.VLam (_, closure) when level < 32 ->
        Term.tick core;
        result (level + 1)
          (Eval.instantiate core closure (Term.VRigid (level, [])))
    | Term.VFlex (m, (Term.EProj _ as field) :: args) -> (
        (* An instance can still be open when the macro returns its
           method. Only a function type rules out a constructor here. *)
        match Instances.find_instance e m with
        | Some goal
          when goal.instance_ctx.level = level
               && Unify.convertible core level goal.instance_meta
                    (Term.VFlex (m, args)) -> (
            match
              Session.spine_type e goal.instance_goal goal.instance_meta
                [ field ]
            with
            | Some ty -> (
                match Eval.force core ty with Term.VPi _ -> true | _ -> false)
            | None -> false)
        | _ -> false)
    | Term.VCon (id, _) ->
        let data = (Session.constructor_of e id).Term.datatype in
        not (Term.datatype_info core data).record
    | Term.VBlocked (id, Term.EProj _ :: _, blocker)
      when id >= 0 && blocker = Term.undefined id ->
        (Term.global core id).sealed
    | Term.VDef (id, Term.EProj _ :: _) when id >= 0 ->
        (Term.global core id).sealed
    | Term.VBlocked (id, (Term.EProj _ :: args as spine), blocker)
      when id >= 0 && blocker = Term.rigid
           && Term.rewrite_rules_for core id = []
           && List.compare_length_with spine 32 <= 0
           && List.for_all (function Term.EApp _ -> true | _ -> false) args ->
        (* The instance can split on a rigid variable. A final function
           projection still cannot be an inline record constructor. *)
        function_result id spine
    | Term.VDef (id, spine)
      when id >= 0
           && Term.rewrite_rules_for core id = []
           && List.compare_length_with spine 32 <= 0
           && List.for_all (function Term.EApp _ -> true | _ -> false) spine ->
        (* Reaching a Bind without another argument leaves a named
           application. A blocked split is a VBlocked instead. Require
           a remaining function domain before keeping the application. *)
        function_result id spine
    | _ -> false
  in
  match solution with
  | Term.VFlex (id, _) when Term.meta_solved core id -> result 0 solution
  | Term.VLam (_, closure) when projected 32 closure.body -> result 0 solution
  | _ -> false
