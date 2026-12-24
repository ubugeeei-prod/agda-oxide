module Abstractions = Eval_abstractions
module FreshArguments = Eval_fresh_arguments
module Operands = Eval_operands
module Repeats = Eval_repeats

type rewrite_match = Repeats.outcome =
  | Matched
  | Unmatched
  | Waiting of int
  | Undecided

let same_value, match_literal = Repeats.(same_value, match_literal)

(* The arguments of a spine without projections, outermost first. *)
let rec applications st arguments = function
  | [] -> Some arguments
  | Term.EApp argument :: rest ->
      applications st (Operands.force_operand st argument :: arguments) rest
  | Term.EProj _ :: _ -> None

(* No rule applies. One that may apply once a metavariable is solved
   makes the application wait for it. *)
let blocked_application stuck blocker =
  if blocker = Term.rigid then stuck
  else
    match stuck with
    | Term.VDef (id, spine) -> Term.VBlocked (id, spine, blocker)
    | Term.VBlocked (id, spine, existing)
      when existing = Term.rigid
           (* An abstract function has no clauses here, but a rule can
              still apply once its argument is solved. *)
           || (existing = Term.undefined id && blocker >= 0) ->
        Term.VBlocked (id, spine, blocker)
    | _ -> stuck

(* The right-hand side of a matched rule, applied to the arguments that its
   patterns did not consume. *)
let contract (engine : Operands.engine) st (rule : Term.rewrite_rule) bound
    surplus =
  Term.tick st;
  (* Arguments are evaluated eagerly, so a rule whose right-hand
     side applies its own head can recurse without bound where
     Agda's lazy reduction stops; the depth bound catches it. *)
  Term.enter st;
  let env =
    Array.fold_left
      (fun env value -> { Term.operand_raw = value } :: env)
      [] bound
  in
  let value = engine.apply_all st (engine.eval st env rule.rhs) surplus in
  let value =
    if st.Term.rewriting.constructor_heads then engine.force st value else value
  in
  st.depth <- st.depth - 1;
  value

(* Agda's [match] of a non-linear pattern against a term: the term is
   reduced as far as the pattern needs. A value of a record type with eta
   is compared by its fields. The levels of the enclosing pattern lambdas
   are [locals], innermost first. *)
let rec match_rewrite (engine : Operands.engine) st locals bound pattern value =
  match pattern with
  | Term.Rewrite_lambda body ->
      Term.tick st;
      Term.enter st;
      let fresh = max_int - st.depth in
      let applied = engine.apply st value (Term.VRigid (fresh, [])) in
      let outcome =
        match_rewrite engine st (fresh :: locals) bound body applied
      in
      st.depth <- st.depth - 1;
      outcome
  | Term.Rewrite_local (index, patterns) -> (
      Term.tick st;
      let local = List.nth locals index in
      match engine.force st value with
      | Term.VRigid (level, spine) when level = local ->
          match_all engine st locals bound patterns (applications st [] spine)
      | Term.VFlex (meta, _) -> Waiting meta
      | Term.VBlocked (_, _, blocker) when blocker <> Term.rigid ->
          Waiting blocker
      | _ -> Unmatched)
  | Term.Rewrite_abstraction (level, indices) -> (
      let arguments = List.map (List.nth locals) indices in
      match Abstractions.over engine st ~locals ~arguments value with
      | This solution ->
          bound.(level) <- solution;
          Matched
      | Null -> Undecided)
  | Term.Rewrite_variable level ->
      bound.(level) <- value;
      Matched
  | Term.Rewrite_repeat (level, first_order) ->
      same_value engine st first_order bound.(level) value
  | Term.Rewrite_opaque_repeat (level, carrier) ->
      (* A later rule could expose a function or eta record. *)
      same_value engine st
        (Term.rewrite_rules_for st carrier = [])
        bound.(level) value
  | Term.Rewrite_projection (level, fields) ->
      let expected =
        List.fold_left
          (fun record (field, projection) ->
            Term.tick st;
            engine.project st record field projection)
          bound.(level) fields
      in
      same_value engine st false expected value
  | Term.Rewrite_literal literal -> match_literal engine st literal value
  | Term.Rewrite_closed_record term -> (
      Term.tick st;
      Term.enter st;
      let expected = engine.eval st [] term in
      let result = same_value engine st false expected value in
      st.depth <- st.depth - 1;
      match result with Matched -> Matched | _ -> Undecided)
  | Term.Rewrite_function (head, patterns) -> (
      (* An opaque function agrees with itself on a fresh argument.
         A lambda or another stuck function could agree after eta expansion.
         In that case do not fall through to an overlapping rule. *)
      match engine.force st value with
      | Term.VFlex (meta, _) -> Waiting meta
      | Term.VBlocked (_, _, blocker) when blocker <> Term.rigid ->
          Waiting blocker
      | Term.VDef (id, _) as forced
        when id = head && Term.rewrite_rules_for st head = [] ->
          match_rewrite engine st locals bound
            (Term.Rewrite_application (head, patterns))
            forced
      | Term.VLam (_, body) when Term.rewrite_rules_for st head = [] ->
          compare_function engine st locals bound head patterns body
      | _ -> Undecided)
  | Term.Rewrite_application (head, patterns) ->
      Term.tick st;
      Term.enter st;
      let outcome =
        match engine.force st value with
        | (Term.VDef (other, spine) | Term.VBlocked (other, spine, _))
          when other = head ->
            match_all engine st locals bound patterns (applications st [] spine)
        | Term.VCon (constructor, fields) when constructor = head ->
            match_all engine st locals bound patterns
              (Some (Operands.rev_values st fields []))
        | Term.VLit ((Term.Nat _ | Term.Wide_nat _) as number)
          when head = st.Term.nat_zero && st.nat_zero >= 0 ->
            if Term.natural_zero number then
              match_all engine st locals bound patterns (Some [])
            else Unmatched
        | Term.VLit ((Term.Nat _ | Term.Wide_nat _) as number)
          when head = st.nat_suc && st.nat_suc >= 0 ->
            if not (Term.natural_zero number) then
              match_all engine st locals bound patterns
                (Some [ Term.VLit (Term.natural_pred number) ])
            else Unmatched
        | forced -> (
            match st.globals.(head).Term.definition with
            | Term.Constructor { Term.datatype; _ }
              when Term.eta_record st datatype ->
                let info = Term.datatype_info st datatype in
                let fields =
                  Array.to_list
                    (Array.mapi
                       (fun field projection ->
                         if Term.irrelevant_field info field then
                           Term.VDef (Term.erased, [])
                         else engine.project st forced field projection)
                       info.Term.projections)
                in
                match_all engine st locals bound patterns (Some fields)
            | _ -> (
                match forced with
                | Term.VFlex (meta, _) -> Waiting meta
                | Term.VBlocked (_, _, blocker) when blocker <> Term.rigid ->
                    Waiting blocker
                | _ -> Unmatched))
      in
      st.depth <- st.depth - 1;
      outcome

(* Compare a captured function with a lambda on one fresh argument. *)
and compare_function (engine : Operands.engine) st locals bound head patterns
    body =
  Term.enter st;
  let outcome =
    match FreshArguments.final_binder engine st bound head patterns with
    | Null -> Undecided
    | This (binder, domain) ->
        let fresh = Term.VRigid (max_int - st.depth, []) in
        let value = engine.force st (engine.instantiate st body fresh) in
        compare_body engine st locals bound head patterns binder domain fresh
          value
  in
  st.depth <- st.depth - 1;
  outcome

and compare_body engine st locals bound head patterns (binder : Term.binder)
    domain fresh value =
  match value with
  | Term.VLit _ -> Unmatched
  | Term.VDef (id, _) when id >= 0 && id <> head && id <> Term.erased ->
      Unmatched
  | Term.VBlocked (id, [ Term.EApp arg ], blocker)
    when blocker = Term.rigid && id >= 0 && id <> head
         && Term.rewrite_rules_for st id = [] ->
      if FreshArguments.stuck_call st id arg then Unmatched else Undecided
  | Term.VDef (id, Term.EApp arg :: captured)
    when id = head && (not binder.irrelevant)
         && List.compare_lengths captured patterns = 0 ->
      compare_own_call engine st locals bound head patterns domain fresh arg
        captured
  | Term.VFlex (meta, _) -> Waiting meta
  | Term.VBlocked (_, _, blocker) when blocker <> Term.rigid -> Waiting blocker
  | _ -> Undecided

(* The lambda calls the same function. Its last argument must be the fresh
   one. *)
and compare_own_call (engine : Operands.engine) st locals bound head patterns
    domain fresh arg captured =
  match engine.force st domain with
  | Term.VDef (data, _) when data >= 0 -> (
      match st.Term.globals.(data).definition with
      | Term.Datatype { defined = true; projections = [||]; _ }
        when Term.eta_record st data ->
          (* An empty eta record makes the final argument unique. The
             preceding arguments must still match the captured values. *)
          match_rewrite engine st locals bound
            (Term.Rewrite_application (head, patterns))
            (Term.VDef (head, captured))
      | Term.Datatype { defined = true; record = true; eta = true; _ }
        when FreshArguments.constructs_data engine st data arg ->
          Unmatched
      | Term.Datatype _ when not (Term.eta_record st data) -> (
          match
            same_value engine st true fresh (Operands.force_operand st arg)
          with
          | Unmatched -> Unmatched
          | Waiting meta -> Waiting meta
          | _ -> Undecided)
      | _ -> Undecided)
  | _ -> Undecided

and match_all (engine : Operands.engine) st locals bound patterns = function
  | None -> Unmatched
  | Some arguments ->
      let rec go patterns arguments =
        match (patterns, arguments) with
        | [], [] -> Matched
        | pattern :: patterns, argument :: arguments -> (
            match match_rewrite engine st locals bound pattern argument with
            | Matched -> go patterns arguments
            | outcome -> outcome)
        | _ -> Unmatched
      in
      go patterns arguments

let repeats st pattern =
  Term.tick st;
  match pattern with
  | Term.Rewrite_repeat _ | Term.Rewrite_opaque_repeat _ -> true
  | _ -> false

(* After an inconclusive index, a continuation can still refute the match or
   wait on a definition being checked. Keep that blocker for the next
   rule. A match cannot discharge the earlier comparison. *)
let rec match_continuation (engine : Operands.engine) st bound patterns
    arguments =
  Term.tick st;
  match (patterns, arguments) with
  | Term.Rewrite_variable i :: patterns, argument :: arguments ->
      bound.(i) <- argument;
      match_continuation engine st bound patterns arguments
  | [ (Term.Rewrite_function (_, captures) as fn) ], argument :: _
    when List.for_all (repeats st) captures
         &&
         match engine.force st argument with Term.VLam _ -> true | _ -> false
    -> (
      match match_rewrite engine st [] bound fn argument with
      | Unmatched -> Unmatched
      | Waiting blocker when Term.is_undefined blocker -> Waiting blocker
      | _ -> Undecided)
  | _ -> Undecided

(* Match a rule's patterns in order. Return the arguments they leave over. *)
let rec match_patterns engine st bound patterns arguments =
  match (patterns, arguments) with
  | pattern :: patterns, argument :: arguments -> (
      match match_rewrite engine st [] bound pattern argument with
      | Matched -> match_patterns engine st bound patterns arguments
      | Undecided -> (
          match pattern with
          | Term.Rewrite_application (_, indices)
            when List.for_all (repeats st) indices ->
              #(match_continuation engine st bound patterns arguments, arguments)
          | _ -> #(Undecided, arguments))
      | outcome -> #(outcome, arguments))
  | _, arguments -> #(Matched, arguments)

(* Try the rules of the head newest first on [count] arguments. The first
   rule that waits decides what the application is [blocker] on. *)
let rec try_rewrite engine st arguments count stuck blocker = function
  | [] -> blocked_application stuck blocker
  | (rule : Term.rewrite_rule) :: rest -> (
      if count < rule.arity then
        try_rewrite engine st arguments count stuck blocker rest
      else
        let bound = Array.make rule.variables (Term.VDef (Term.erased, [])) in
        let #(outcome, surplus) =
          match_patterns engine st bound rule.patterns arguments
        in
        match outcome with
        | Matched -> contract engine st rule bound surplus
        | Unmatched -> try_rewrite engine st arguments count stuck blocker rest
        | Undecided -> blocked_application stuck blocker
        | Waiting waiting ->
            try_rewrite engine st arguments count stuck
              (if blocker = Term.rigid then waiting else blocker)
              rest)
