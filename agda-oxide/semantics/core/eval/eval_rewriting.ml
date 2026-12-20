module Operands = Eval_operands

(* The outcome of matching a rewrite rule: it applies, it cannot apply, it
   may apply once the blocker is resolved, or agx cannot decide whether two
   occurrences of a variable are convertible, which leaves the application
   stuck without trying the remaining rules. *)
type rewrite_match = Matched | Unmatched | Waiting of int | Undecided

(* An application that its definition leaves stuck, which rewrite rules for
   its head may still reduce, as in Agda's [rewrite]: when a rule matches,
   its right-hand side replaces the arguments it consumes. *)
let rec has_endpoint zero one = function
  | [] -> false
  | Term.VDef (head, []) :: _ when head = zero || head = one -> true
  | _ :: rest -> has_endpoint zero one rest

(* A syntactic Pi consumes an ordinary argument, even if that argument is
   an interval endpoint. Do not instantiate a dependent field type merely
   to rediscover this. Its earlier projections can evaluate the record
   again, including this same partially applied field. *)
let rec may_select zero one type_ arguments =
  match (type_, arguments) with
  | Term.Pi (_, _, body), _ :: rest -> may_select zero one body rest
  | _ -> has_endpoint zero one arguments

let[@inline] rec stuck_run (engine : Operands.engine) st id arguments stuck =
  let faces = st.Term.faces in
  match
    if
      faces.path >= 0 && id >= 0
      && has_endpoint faces.endpoints.zero faces.endpoints.one arguments
    then path_endpoint engine st id arguments
    else Null
  with
  | This value -> value
  | Null ->
      if Operands.rewriting_active st then rewrite engine st id arguments stuck
      else stuck

(* Upstream's [reduceIApply]. A clause binds a path coordinate beyond the
   arguments of a path type. At [i0] or [i1] the call is that endpoint of
   the type, applied to the remaining arguments, whatever argument its
   clauses wait for. The clauses were checked against both endpoints. A
   coordinate substituted after the call was opened at an interior point
   otherwise stays stuck on a later argument. Only arguments that already
   are endpoints are considered, so other stuck calls do not read the type. *)
and[@inline never] path_endpoint (engine : Operands.engine) st id arguments =
  let faces = st.Term.faces in
  let names = faces.endpoints in
  let rec walk type_ = function
    | [] -> Null
    | argument :: rest -> (
        match engine.force st type_ with
        | Term.VPi (_, _, closure) ->
            walk (engine.instantiate st closure argument) rest
        | Term.VDef
            (path, [ Term.EApp y; Term.EApp x; Term.EApp family; Term.EApp _ ])
          when path = faces.path -> (
            match argument with
            | Term.VDef (head, []) when head = names.zero ->
                This (engine.apply_all st (Operands.force_operand st x) rest)
            | Term.VDef (head, []) when head = names.one ->
                This (engine.apply_all st (Operands.force_operand st y) rest)
            | _ ->
                walk
                  (engine.apply st (Operands.force_operand st family) argument)
                  rest)
        | _ -> Null)
  in
  let global = Term.global st id in
  match global.Term.definition with
  | Term.Function { Term.tree = Some tree; _ }
    when may_select names.zero names.one global.type_ arguments
         && (not st.scope.reading_endpoint)
         && not (by_copatterns tree) -> (
      (* Evaluating the type can meet other stuck calls at endpoints,
         including calls of this definition. Those stay stuck. *)
      Term.tick st;
      st.scope.reading_endpoint <- true;
      match walk global.Term.type_value arguments with
      | result ->
          st.scope.reading_endpoint <- false;
          result
      | exception error ->
          st.scope.reading_endpoint <- false;
          raise error)
  | _ -> Null

(* A call of a definition by copatterns waits for a projection. Checking
   the boundary of its path fields runs that projection, so the call must
   not answer with the endpoint that the check expects. *)
and by_copatterns = function
  | Term.Copattern _ -> true
  | Term.Bind rest | Term.Bound (_, rest) -> by_copatterns rest
  | Term.Split { branches; _ } ->
      Iarray.exists
        (function Some (_, tree) -> by_copatterns tree | None -> false)
        branches
  | Term.Split_literal { cases; fallback; _ } ->
      by_copatterns fallback
      || Iarray.exists (fun (_, tree) -> by_copatterns tree) cases
  | Term.Body _ | Term.Unreachable -> false

and rewrite (engine : Operands.engine) st id arguments stuck =
  match Term.rewrite_rules_for st id with
  | [] -> stuck
  | rules ->
      try_rewrite engine st arguments (List.length arguments) stuck Term.rigid
        rules

and try_rewrite (engine : Operands.engine) st arguments count stuck blocker =
  function
  | [] -> (
      if
        (* No rule applies. One that may apply once a metavariable is solved
         makes the application wait for it. *)
        blocker = Term.rigid
      then stuck
      else
        match stuck with
        | Term.VDef (id, spine) -> Term.VBlocked (id, spine, blocker)
        | Term.VBlocked (id, spine, existing) when existing = Term.rigid ->
            Term.VBlocked (id, spine, blocker)
        | _ -> stuck)
  | rule :: rest -> (
      if count < rule.Term.arity then
        try_rewrite engine st arguments count stuck blocker rest
      else
        let bound = Array.make rule.variables (Term.VDef (Term.erased, [])) in
        (* A continuation can refute an inconclusive index or wait on a
           definition still being checked. Keep that blocker for the next
           rule. A match cannot discharge the earlier comparison. *)
        let repeat pattern =
          Term.tick st;
          match pattern with
          | Term.Rewrite_repeat _ | Term.Rewrite_opaque_repeat _ -> true
          | _ -> false
        in
        let rec continuation patterns arguments =
          Term.tick st;
          match (patterns, arguments) with
          | Term.Rewrite_variable i :: ps, argument :: args ->
              bound.(i) <- argument;
              continuation ps args
          | [ (Term.Rewrite_function (_, captures) as fn) ], argument :: _
            when List.for_all repeat captures
                 &&
                 match engine.force st argument with
                 | Term.VLam _ -> true
                 | _ -> false -> (
              match match_rewrite engine st bound fn argument with
              | Unmatched -> Unmatched
              | Waiting blocker when Term.is_undefined blocker ->
                  Waiting blocker
              | _ -> Undecided)
          | _ -> Undecided
        in
        let rec consume patterns arguments =
          match (patterns, arguments) with
          | pattern :: patterns, argument :: arguments -> (
              match match_rewrite engine st bound pattern argument with
              | Matched -> consume patterns arguments
              | Undecided -> (
                  match pattern with
                  | Term.Rewrite_application (_, indices)
                    when List.for_all repeat indices ->
                      (continuation patterns arguments, arguments)
                  | _ -> (Undecided, arguments))
              | outcome -> (outcome, arguments))
          | _, arguments -> (Matched, arguments)
        in
        match consume rule.patterns arguments with
        | Matched, remaining ->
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

            let value =
              engine.apply_all st (engine.eval st env rule.rhs) remaining
            in
            let value =
              if st.Term.rewriting.constructor_heads then engine.force st value
              else value
            in
            st.depth <- st.depth - 1;
            value
        | Unmatched, _ ->
            try_rewrite engine st arguments count stuck blocker rest
        | Undecided, _ -> try_rewrite engine st arguments count stuck blocker []
        | Waiting waiting, _ ->
            try_rewrite engine st arguments count stuck
              (if blocker = Term.rigid then waiting else blocker)
              rest)

(* Agda's [match] of a non-linear pattern against a term: the term is
   reduced as far as the pattern needs. A value of a record type with eta
   is compared by its fields. *)
and match_rewrite (engine : Operands.engine) st bound pattern value =
  match pattern with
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
  | Term.Rewrite_projection (level, field, projection) ->
      Term.tick st;
      let expected = engine.project st bound.(level) field projection in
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
          match_rewrite engine st bound
            (Term.Rewrite_application (head, patterns))
            forced
      | Term.VLam (_, body) when Term.rewrite_rules_for st head = [] ->
          compare_function engine st bound head patterns body
      | _ -> Undecided)
  | Term.Rewrite_application (head, patterns) ->
      Term.tick st;
      Term.enter st;
      let outcome =
        match engine.force st value with
        | (Term.VDef (other, spine) | Term.VBlocked (other, spine, _))
          when other = head ->
            let rec applied arguments = function
              | [] -> Some arguments
              | Term.EApp argument :: rest ->
                  let argument = Operands.force_operand st argument in
                  applied (argument :: arguments) rest
              | Term.EProj _ :: _ -> None
            in
            match_all engine st bound patterns (applied [] spine)
        | Term.VCon (constructor, fields) when constructor = head ->
            match_all engine st bound patterns
              (Some (Operands.rev_values st fields []))
        | Term.VLit ((Term.Nat _ | Term.Wide_nat _) as number)
          when head = st.Term.nat_zero && st.nat_zero >= 0 ->
            if Term.natural_zero number then
              match_all engine st bound patterns (Some [])
            else Unmatched
        | Term.VLit ((Term.Nat _ | Term.Wide_nat _) as number)
          when head = st.nat_suc && st.nat_suc >= 0 ->
            if not (Term.natural_zero number) then
              match_all engine st bound patterns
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
                match_all engine st bound patterns (Some fields)
            | _ -> (
                match forced with
                | Term.VFlex (meta, _) -> Waiting meta
                | Term.VBlocked (_, _, blocker) when blocker <> Term.rigid ->
                    Waiting blocker
                | _ -> Unmatched))
      in
      st.depth <- st.depth - 1;
      outcome

(* Open only nondependent results. A small structural check limits the
   work spent establishing independence. *)
and compare_function (engine : Operands.engine) st bound head patterns body =
  (* A fresh argument stays neutral under relevant record projections.
     A constructor at a non-record data field cannot be that projection.
     Restrict the observation to defined Set types and plain heads. *)
  (* A relation can expose its final sort only after unfolding its
     type synonym. Open each parameter on a distinct local. *)
  let rec in_set fuel type_ =
    match engine.force st type_ with
    | Term.VPi (_, _, closure) when fuel > 0 ->
        Term.tick st;
        Term.enter st;
        let local = Term.VRigid (max_int - st.depth, []) in
        let result = in_set (fuel - 1) (engine.instantiate st closure local) in
        st.depth <- st.depth - 1;
        result
    | Term.VSort (Term.VUniverse _) -> true
    | _ -> false
  in
  let constructed record arg =
    let remaining = ref 16 in
    let rec visit outer value =
      match engine.force st value with
      | Term.VCon (id, fields) when Term.rewrite_rules_for st id = [] ->
          let ctor = Term.constructor_info st id in
          let data = ctor.datatype in
          let info = Term.datatype_info st data in
          ((not outer) || data = record)
          && info.defined && ctor.fields <= !remaining
          && List.compare_length_with fields ctor.fields = 0
          && in_set 16 (Term.global st data).type_value
          && ((not info.record)
             || info.eta
                && Array.length info.projections = ctor.fields
                && inspect info (ctor.fields - 1) fields)
      | _ -> false
    and inspect (info : Term.datatype) field = function
      | [] -> false
      | _ when !remaining = 0 -> false
      | arg :: rest ->
          Term.tick st;
          decr remaining;
          (not (Term.irrelevant_field info field))
          && Term.rewrite_rules_for st info.projections.(field) = []
          && visit false (Operands.force_operand st arg)
          || inspect info (field - 1) rest
    in
    visit true (Operands.force_operand st arg)
  in
  let rec closed fuel = function
    | _ when fuel = 0 -> false
    | Term.Var index -> index > 0
    | Term.Def _ | Term.Con _ | Term.Lit _ -> true
    | Term.App (f, x) ->
        Term.tick st;
        closed (fuel - 1) f && closed (fuel - 1) x
    | _ -> false
  in
  let open_body closure =
    engine.force st
      (engine.instantiate st closure (Term.VDef (Term.erased, [])))
  in
  let rec result type_ patterns =
    Term.tick st;
    match (engine.force st type_, patterns) with
    | ( Term.VPi (_, _, c),
        (Term.Rewrite_repeat (i, _) | Term.Rewrite_opaque_repeat (i, _)) :: rest
      ) ->
        result (engine.instantiate st c bound.(i)) rest
    | Term.VPi (binder, domain, c), [] when closed 8 c.body -> (
        match open_body c with
        | Term.VDef (id, _) when id >= 0 -> (
            match st.globals.(id).definition with
            | Term.Datatype _ when not (Term.eta_record st id) ->
                compare_body binder domain
            | Term.Axiom -> compare_body binder domain
            | _ -> Undecided)
        | _ -> Undecided)
    | _ -> Undecided
  and compare_body (binder : Term.binder) domain =
    let fresh = Term.VRigid (max_int - st.depth, []) in
    match engine.force st (engine.instantiate st body fresh) with
    | Term.VLit _ -> Unmatched
    | Term.VDef (id, _) when id >= 0 && id <> head && id <> Term.erased ->
        Unmatched
    | Term.VBlocked (id, [ Term.EApp arg ], blocker)
      when blocker = Term.rigid && id >= 0 && id <> head
           && Term.rewrite_rules_for st id = [] -> (
        (* A split stuck on a local cannot expose the postulate. *)
        let local_arg = function
          | Term.EApp x -> (
              Term.tick st;
              match Operands.force_operand st x with
              | Term.VRigid (_, []) -> true
              | _ -> false)
          | Term.EProj _ -> false
        in
        (* Follow the first split under plain binders. Its slot counts
           from the start, even if more arguments follow in the spine. *)
        let rec rigid fuel value =
          Term.tick st;
          match value with
          | Term.VRigid (_, []) -> true
          | Term.VBlocked (op, args, k)
            when k = Term.rigid && fuel > 0 && op >= 0
                 && Term.rewrite_rules_for st op = []
                 && List.compare_length_with args 16 <= 0
                 && List.for_all
                      (function Term.EApp _ -> true | _ -> false)
                      args -> (
              let arity = List.length args in
              let rec split count = function
                | Term.Bind tree when count < 16 ->
                    Term.tick st;
                    split (count + 1) tree
                | Term.Split { slot; data; _ }
                  when slot >= 0 && slot < count
                       && (not (Term.eta_record st data))
                       && count <= arity -> (
                    match List.nth args (arity - 1 - slot) with
                    | Term.EApp cell ->
                        rigid (fuel - 1) (Operands.force_operand st cell)
                    | Term.EProj _ -> false)
                | _ -> false
              in
              match st.globals.(op).definition with
              | Term.Function
                  {
                    tree = Some tree;
                    builtin = None | Some (Term.Nat_times | Term.Nat_plus);
                    _;
                  } ->
                  split 0 tree
              | _ -> false)
          | _ -> false
        in
        match (st.globals.(id).definition, Operands.force_operand st arg) with
        | Term.Function { tree = Some _; builtin = None; _ }, Term.VRigid (_, [])
          ->
            Unmatched
        | ( Term.Function { tree = Some _; builtin = None; _ },
            Term.VBlocked (op, (_ :: _ as args), k) )
          when k = Term.rigid && op >= 0
               && Term.rewrite_rules_for st op = []
               && (List.for_all local_arg args
                  || rigid 4 (Operands.force_operand st arg)) ->
            Unmatched
        | _ -> Undecided)
    | Term.VDef (id, Term.EApp arg :: captured)
      when id = head && (not binder.irrelevant)
           && List.compare_lengths captured patterns = 0 -> (
        (* An empty eta record makes the final argument unique. The
           preceding arguments must still match the captured values. *)
        match engine.force st domain with
        | Term.VDef (data, _) when data >= 0 -> (
            match st.globals.(data).definition with
            | Term.Datatype { defined = true; projections = [||]; _ }
              when Term.eta_record st data ->
                match_rewrite engine st bound
                  (Term.Rewrite_application (head, patterns))
                  (Term.VDef (id, captured))
            | Term.Datatype { defined = true; record = true; eta = true; _ }
              when constructed data arg ->
                Unmatched
            | Term.Datatype _ when not (Term.eta_record st data) -> (
                match
                  same_value engine st true fresh
                    (Operands.force_operand st arg)
                with
                | Unmatched -> Unmatched
                | Waiting meta -> Waiting meta
                | _ -> Undecided)
            | _ -> Undecided)
        | _ -> Undecided)
    | Term.VFlex (meta, _) -> Waiting meta
    | Term.VBlocked (_, _, blocker) when blocker <> Term.rigid ->
        Waiting blocker
    | _ -> Undecided
  in
  Term.enter st;
  let outcome = result st.globals.(head).type_value patterns in
  st.depth <- st.depth - 1;
  outcome

and match_all (engine : Operands.engine) st bound patterns = function
  | None -> Unmatched
  | Some arguments ->
      let rec go patterns arguments =
        match (patterns, arguments) with
        | [], [] -> Matched
        | pattern :: patterns, argument :: arguments -> (
            match match_rewrite engine st bound pattern argument with
            | Matched -> go patterns arguments
            | outcome -> outcome)
        | _ -> Unmatched
      in
      go patterns arguments

(* Agda compares a repeated pattern variable with its first binding by
   typed conversion. Without types, agx decides the cases that do not
   depend on them: identical values are convertible, and distinct
   constructors or literals are not. At a datatype without eta
   ([first_order]), distinct variables, constructors, and postulates
   without rules are not convertible either, nor are their applications
   to arguments that are not. A lambda or a stuck function could be
   convertible with something else, so those stay undecided. A mismatch
   is reported only when it is certain. *)
and same_value (engine : Operands.engine) st first_order left right =
  if left == right then Matched
  else (
    Term.tick st;
    Term.enter st;
    let datatype_constructor constructor =
      not
        (Term.eta_record st (Term.constructor_info st constructor).Term.datatype)
    in
    let type_constructor id =
      id >= 0
      &&
      match st.Term.globals.(id).Term.definition with
      | Term.Datatype info -> info.defined
      | _ -> false
    in
    (* A head that no rule or clause can change. *)
    let settled = function
      | Term.VRigid (variable, _) -> Some (-variable - 1)
      | Term.VDef (id, _)
        when st.Term.globals.(id).Term.definition = Term.Axiom
             && Term.rewrite_rules_for st id = [] ->
          Some id
      | Term.VCon (constructor, _) when datatype_constructor constructor ->
          Some constructor
      | _ -> None
    in
    (* Two applications of one head differ when their arguments do, if the
       head cannot compute and their type has no eta. *)
    let rec spines certain left right =
      match (left, right) with
      | [], [] -> Matched
      | Term.EApp left :: lefts, Term.EApp right :: rights -> (
          let left = Operands.force_operand st left in
          let right = Operands.force_operand st right in
          match same_value engine st false left right with
          | Matched -> spines certain lefts rights
          | Unmatched when not certain -> Undecided
          | outcome -> outcome)
      | Term.EProj (field, left) :: lefts, Term.EProj (other, right) :: rights
        when field = other && left = right ->
          spines certain lefts rights
      | _ -> if certain then Unmatched else Undecided
    in
    let rec fields first_order left right =
      match (left, right) with
      | left :: lefts, right :: rights -> (
          let left = Operands.force_operand st left in
          let right = Operands.force_operand st right in
          match same_value engine st first_order left right with
          | Matched -> fields first_order lefts rights
          | outcome -> outcome)
      | _ -> Matched
    in
    let outcome =
      match (engine.force st left, engine.force st right) with
      | Term.VFlex (meta, _), _ | _, Term.VFlex (meta, _) -> Waiting meta
      | Term.VBlocked (_, _, blocker), _
        when blocker <> Term.rigid && not (Term.is_undefined blocker) ->
          Waiting blocker
      | _, Term.VBlocked (_, _, blocker)
        when blocker <> Term.rigid && not (Term.is_undefined blocker) ->
          Waiting blocker
      (* Distinct type constructors cannot coincide. This also applies to
         the types of eta records, independently of their inhabitants. *)
      | Term.VDef (a, _), Term.VDef (b, _)
        when a <> b && type_constructor a && type_constructor b ->
          Unmatched
      | Term.VLevel (a, []), Term.VLevel (b, []) when a = b -> Matched
      | Term.VLam (a, l), Term.VLam (b, r)
        when a.visibility = b.visibility
             && a.erased = b.erased
             && a.irrelevant = b.irrelevant -> (
          (* Ordinary levels grow from zero. Each nested comparison
             enters a deeper frame and gets its own temporary level.
             Only a successful comparison establishes a match. *)
          let fresh = Term.VRigid (max_int - st.depth, []) in
          let x = engine.instantiate st l fresh in
          let y = engine.instantiate st r fresh in
          match same_value engine st false x y with
          | Unmatched -> Undecided
          | outcome -> outcome)
      | Term.VLit left, Term.VLit right ->
          if Term.equal_literals left right then Matched else Unmatched
      | ( Term.VLit ((Term.Nat _ | Term.Wide_nat _) as number),
          Term.VCon (constructor, [ predecessor ]) )
      | ( Term.VCon (constructor, [ predecessor ]),
          Term.VLit ((Term.Nat _ | Term.Wide_nat _) as number) )
        when constructor = st.nat_suc ->
          let predecessor = Operands.force_operand st predecessor in
          if Term.natural_zero number then Unmatched
          else
            same_value engine st true
              (Term.VLit (Term.natural_pred number))
              predecessor
      (* Distinct constructors at one type belong to a datatype, since a
         record has one. *)
      | Term.VCon (left, lefts), Term.VCon (right, rights) ->
          if left <> right then Unmatched
          else fields (left = st.nat_suc) lefts rights
      (* A record with eta: compare the fields with the other side's
         projections, as conversion does. *)
      | Term.VCon (constructor, values), other
      | other, Term.VCon (constructor, values)
        when not (datatype_constructor constructor) ->
          let info =
            Term.datatype_info st
              (Term.constructor_info st constructor).Term.datatype
          in
          (* Irrelevant fields are convertible. *)
          let rec go field = function
            | [] -> Matched
            | _ :: values when Term.irrelevant_field info field ->
                go (field + 1) values
            | value :: values -> (
                let value = Operands.force_operand st value in
                match
                  same_value engine st false value
                    (engine.project st other field
                       info.Term.projections.(field))
                with
                | Matched -> go (field + 1) values
                | outcome -> outcome)
          in
          go 0 (List.rev values)
      | (Term.VRigid (left, lefts) as head), Term.VRigid (right, rights)
        when left = right ->
          spines (first_order && settled head <> None) lefts rights
      | ( ((Term.VDef (left, lefts) | Term.VBlocked (left, lefts, _)) as head),
          (Term.VDef (right, rights) | Term.VBlocked (right, rights, _)) )
        when left = right ->
          spines (first_order && settled head <> None) lefts rights
      | Term.VLit _, other | other, Term.VLit _ -> (
          match settled other with
          | Some _ when first_order -> Unmatched
          | _ -> Undecided)
      | left, right -> (
          match (settled left, settled right) with
          | Some left, Some right when first_order && left <> right -> Unmatched
          | _ -> Undecided)
    in
    st.depth <- st.depth - 1;
    outcome)

and match_literal (engine : Operands.engine) st literal value =
  Term.tick st;
  match (literal, engine.force st value) with
  | _, Term.VLit other ->
      if Term.equal_literals literal other then Matched else Unmatched
  | ( ((Term.Nat _ | Term.Wide_nat _) as number),
      Term.VCon (constructor, [ predecessor ]) )
    when constructor = st.Term.nat_suc && st.nat_suc >= 0 ->
      let predecessor = Operands.force_operand st predecessor in
      if Term.natural_zero number then Unmatched
      else match_literal engine st (Term.natural_pred number) predecessor
  | _, Term.VFlex (meta, _) -> Waiting meta
  | _, Term.VBlocked (_, _, blocker) when blocker <> Term.rigid ->
      Waiting blocker
  | _ -> Unmatched
