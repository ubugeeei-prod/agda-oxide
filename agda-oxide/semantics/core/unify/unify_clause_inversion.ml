module ClauseHeads = Unify_clause_heads
module Spines = Unify_spines
module Trials = Unify_trials

(* The variables below [level], as the arguments of a metavariable. *)
let context level =
  let rec go variable spine =
    if variable = level then spine
    else
      go (variable + 1)
        (Term.EApp { Term.operand_raw = Term.VRigid (variable, []) } :: spine)
  in
  go 0 []

(* The value of a pattern whose variables stand for [variables]. Upstream
   makes the pattern variables metavariables over the whole context and prunes
   them when the solution of a blocking metavariable cannot see it. Giving a
   variable the arguments [scope] of the metavariable it is first compared
   with is the result of that pruning. *)
let rec pattern_value st variables scope = function
  | ClauseHeads.Any number -> (
      match variables.(number) with
      | Some value -> value
      | None ->
          let value = Term.VFlex (Term.fresh_meta st, scope) in
          variables.(number) <- Some value;
          value)
  | ClauseHeads.Literal literal -> Term.VLit literal
  | ClauseHeads.Constructor (constructor, patterns) ->
      Term.VCon
        ( constructor,
          List.rev_map
            (fun pattern ->
              { Term.operand_raw = pattern_value st variables scope pattern })
            patterns )
  | ClauseHeads.Dot (term, bounds) ->
      Eval.eval st (List.map (bound_value st variables scope) bounds) term

and bound_value st variables scope = function
  | ClauseHeads.Pattern pattern ->
      { Term.operand_raw = pattern_value st variables scope pattern }
  | ClauseHeads.Let (term, bounds) ->
      {
        Term.operand_raw =
          Eval.eval st (List.map (bound_value st variables scope) bounds) term;
      }
  | ClauseHeads.Unused -> { Term.operand_raw = Term.VLit (Term.Nat 0) }

(* Equate the arguments of a call with the patterns of its clause. *)
let equate_patterns (engine : Spines.engine) st level arguments
    (clause : ClauseHeads.clause) =
  let context = context level in
  let variables = Array.make clause.variables None in
  let compare ~dots position pattern =
    let argument = List.nth arguments position in
    match pattern with
    | ClauseHeads.Any number when not dots -> (
        (* A variable stands for its argument unless a pattern has already
           used it. *)
        match variables.(number) with
        | None -> variables.(number) <- Some argument
        | Some value -> engine.unify st Spines.Solve level argument value)
    | (ClauseHeads.Constructor _ | ClauseHeads.Literal _) when not dots ->
        let scope =
          match Eval.force st argument with
          | Term.VFlex (_, scope) -> scope
          | _ -> context
        in
        engine.unify st Spines.Solve level argument
          (pattern_value st variables scope pattern)
    | ClauseHeads.Dot _ when dots ->
        engine.unify st Spines.Solve level argument
          (pattern_value st variables context pattern)
    | ClauseHeads.Any _ | ClauseHeads.Constructor _ | ClauseHeads.Literal _
    | ClauseHeads.Dot _ ->
        ()
  in
  (* Dot patterns come last, once the variables they use stand for
     parts of the arguments. *)
  List.iteri (compare ~dots:false) clause.patterns;
  List.iteri (compare ~dots:true) clause.patterns

(* The type left of the telescope [type_] after [arguments]. [check] sees each
   argument, its position and its domain. *)
let rec along st check position type_ = function
  | [] -> type_
  | argument :: rest -> (
      match Eval.force st type_ with
      | Term.VPi (_, domain, closure) ->
          check position argument domain;
          along st check (position + 1)
            (Eval.instantiate st closure argument)
            rest
      | _ -> type_)

(* The first [count] arguments of a spine in order. *)
let rec first_arguments st count = function
  | Term.EApp argument :: rest when count > 0 ->
      let argument = Eval.force_operand st argument in
      argument :: first_arguments st (count - 1) rest
  | _ -> []

(* Compare the type of a constructor application with [type_], and the types
   of its fields with their domains. *)
let rec equate_constructor_type (engine : Spines.engine) st level value type_ =
  match (Eval.force st value, Eval.force st type_) with
  | Term.VCon (constructor, fields), (Term.VDef (data, spine) as expected)
    when (Term.constructor_info st constructor).Term.datatype = data -> (
      let parameters =
        first_arguments st (Term.datatype_info st data).Term.parameters
          (List.rev spine)
      in
      let applied =
        along st
          (fun _ _ _ -> ())
          0 (Term.global st constructor).Term.type_value parameters
      in
      let result =
        along st
          (fun _ -> equate_constructor_type engine st level)
          0 applied
          (Eval.rev_values st fields [])
      in
      let depth = st.Term.depth in
      try engine.unify st Spines.Solve level result expected
      with Term.Mismatch -> st.depth <- depth)
  | _ -> ()

(* Upstream compares the arguments with the patterns at the function's
   type. A constructor's implicit field that its datatype's indices fix,
   as [n] in [suc {n} zero : Fin 2], is a dot pattern there; here it is
   solved by comparing the constructor's type with the argument's. *)
let equate_constructor_types engine st level id arguments
    (clause : ClauseHeads.clause) =
  ignore
    (along st
       (fun position argument domain ->
         match List.nth_opt clause.patterns position with
         | Some (ClauseHeads.Constructor _) ->
             equate_constructor_type engine st level argument domain
         | _ -> ())
       0 (Term.global st id).Term.type_value arguments)

(* Upstream [invertFunction]: equate the blocked arguments with the clause's
   patterns, with fresh metavariables for its variables, and compare the
   unfolded call with [other]. If the call does not unfold, the assignments
   are undone and the equation waits. A mismatch fails the equation, as no
   other clause could produce the head of [other]. *)
let invert_clause (engine : Spines.engine) st level id spine blocker arguments
    clause other =
  let start = Trials.Start.mark st in
  match
    equate_patterns engine st level arguments clause;
    equate_constructor_types engine st level id arguments clause;
    Eval.force st (Term.VBlocked (id, spine, blocker))
  with
  | Term.VBlocked (again, _, _) when again = id ->
      Trials.Start.roll_back st start;
      false
  | reduced ->
      Trials.Start.commit st start;
      engine.unify st Spines.Solve level reduced other;
      true
  | exception error ->
      Trials.Start.roll_back st start;
      raise error
