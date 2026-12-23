module Heads = Unify_clause_heads
module Spines = Unify_spines
module Trials = Unify_trials

let visible st id field args =
  match Spines.applied_type st (Term.global st id) args with
  | Term.VDef (data, _) when data >= 0 && Term.eta_record st data ->
      let info = Term.datatype_info st data in
      info.defined
      && Array.length info.projections = 2
      && info.projections.(0) = field
      && not (Term.irrelevant_field info 0 || (Term.global st data).sealed)
  | _ -> false

let under_inversion st (run @ local) =
  let depth = st.Term.inversion_depth in
  st.inversion_depth <- depth + 1;
  match run () with
  | result ->
      st.inversion_depth <- depth;
      result
  | exception error ->
      st.inversion_depth <- depth;
      raise error

(* Transport along reflexivity returns its last argument. After record
   eta the equation observes just one field. Only use an inverse when
   the clause has a single nullary match on a one-constructor datatype. *)
let rec single_match st found = function
  | [] -> found
  | (Heads.Any _ | Heads.Dot _) :: rest -> single_match st found rest
  | Heads.Constructor (c, []) :: rest when (not found) && c >= 0 ->
      let data = (Term.constructor_info st c).datatype in
      let info = Term.datatype_info st data in
      info.defined && (not info.record)
      && Array.length info.constructors = 1
      && (not ((Term.global st data).sealed || (Term.global st c).sealed))
      && single_match st true rest
  | _ -> false

let forwarded (engine : Spines.engine) st level id spine blocker other clause
    invert =
  match (spine, clause.Heads.result) with
  | ( Term.EProj (0, field) :: (Term.EApp source :: _ as args),
      Heads.Head_argument pos )
    when id >= 0 && field >= 0 && blocker >= 0
         && pos + 1 = clause.arity
         && clause.arity <= 16
         && st.Term.call_inference = Term.Lossy
         && st.faces.path < 0 && st.operand_capture = None
         && (not (Eval.rewriting_active st || (Term.global st id).sealed))
         && List.compare_length_with args clause.arity = 0
         && single_match st false clause.patterns ->
      let rec collect acc = function
        | [] -> acc
        | Term.EApp value :: tail ->
            collect (Eval.force_operand st value :: acc) tail
        | Term.EProj _ :: _ -> raise Term.Mismatch
      in
      Trials.trial ~commit:true st (fun () ->
          let values = collect [] args in
          if not (visible st id field args) then raise Term.Mismatch;
          let pair = Eval.force st (Eval.force_operand st source) in
          (match pair with
          | Term.VCon (c, [ _; _ ]) when c >= 0 ->
              let data = (Term.constructor_info st c).datatype in
              let info = Term.datatype_info st data in
              if
                not
                  (Term.eta_record st data
                  && Array.length info.projections = 2
                  && info.projections.(0) = field
                  && not (Term.global st c).sealed)
              then raise Term.Mismatch
          | _ -> raise Term.Mismatch);
          let projected = Eval.project st pair 0 field in
          (match Eval.force st projected with
          | Term.VRigid _ when engine.same st level projected other -> ()
          | _ -> raise Term.Mismatch);
          under_inversion st (fun () ->
              if
                not
                  (invert engine st level id spine blocker values clause other)
              then raise Term.Mismatch);
          if
            not
              (Term.meta_solved st blocker
              && engine.same st level (Term.VBlocked (id, spine, blocker)) other
              )
          then raise Term.Mismatch)
      = Trials.Fits
  | _ -> false

(* A selector that can only return one of two rigid parameters cannot
   reduce to another call of itself, even after observing an eta field.
   Compare the original spines and require the projected values to agree
   without solving anything further. *)
let projected_selector (engine : Spines.engine) st level id spine blocker other
    clauses =
  let rigid args pos =
    match List.nth_opt args pos with
    | Some (Term.EApp arg) -> (
        match Eval.force st (Eval.force_operand st arg) with
        | Term.VRigid _ -> true
        | _ -> false)
    | _ -> false
  in
  match (spine, clauses) with
  | ( Term.EProj (0, field) :: args,
      [
        { Heads.result = Heads.Head_argument x; arity; _ };
        { Heads.result = Heads.Head_argument y; arity = n; _ };
      ] )
    when id >= 0 && field >= 0 && x <> y && arity = n && arity <= 32
         && blocker >= 0
         && st.Term.call_inference = Term.Unique
         && st.faces.path < 0 && st.operand_capture = None
         && (not (Eval.rewriting_active st || (Term.global st id).sealed))
         && List.compare_length_with args arity = 0 -> (
      match Eval.force st other with
      | Term.VBlocked
          (target, (Term.EProj (0, other_field) :: tail as rhs), stop)
        when target = id && stop = Term.rigid && other_field = field
             && List.compare_length_with tail arity = 0
             && rigid args (arity - x - 1)
             && rigid args (arity - y - 1)
             && rigid tail (arity - x - 1)
             && rigid tail (arity - y - 1) ->
          let visible = visible st id field in
          Trials.trial ~commit:true st (fun () ->
              if not (visible args && visible tail) then raise Term.Mismatch;
              under_inversion st (fun () ->
                  engine.unify_stuck_spines st Spines.Solve level id spine rhs);
              if
                not
                  (engine.same st level
                     (Term.VBlocked (id, spine, blocker))
                     other)
              then raise Term.Mismatch)
          = Trials.Fits
      | _ -> false)
  | _ -> false

let invert engine st level id spine blocker other clauses invert_clause =
  match clauses with
  | [ clause ] ->
      forwarded engine st level id spine blocker other clause invert_clause
  | _ -> projected_selector engine st level id spine blocker other clauses

(* The arguments that [term] applies the definition [target] to directly,
   first argument first. Each has to be a variable or a lambda. *)
let direct_arguments st target term =
  let rec collect room arguments = function
    | Term.App (fn, ((Term.Var _ | Term.Lam _) as argument)) when room > 0 ->
        collect (room - 1) (argument :: arguments) fn
    | Term.Def head when head = target && arguments <> [] ->
        Term.tick st;
        This arguments
    | _ -> Null
  in
  collect 32 [] term

(* The body of a function without cases and its number of parameters, from
   one to 32. *)
let rec plain_body parameters = function
  | Term.Bind tree when parameters < 32 -> plain_body (parameters + 1) tree
  | Term.Body body when parameters > 0 -> #(parameters, This body)
  | _ -> #(0, Null)

(* A module copy can retain the name of a binary operation while
   the expected type still mentions its original definition. Recover
   only a direct application to parameters of the copy. The supplied
   operands and result are unchanged. *)
let pair_alias st wrapper args image target =
  match Term.global st wrapper with
  | {
   sealed = false;
   definition = Term.Function { tree = Some tree; builtin = None; _ };
   _;
  }
    when List.compare_length_with args 32 <= 0
         && List.for_all (function Term.EApp _ -> true | _ -> false) args -> (
      match plain_body 0 tree with
      | #(_, Null) -> Null
      | #(parameters, This body) -> (
          let operands = List.length args - parameters in
          if operands < 2 then Null
          else
            match direct_arguments st target body with
            | Null -> Null
            | This arguments ->
                let env =
                  List.filter_map
                    (function Term.EApp x -> Some x | Term.EProj _ -> None)
                    (List.drop operands args)
                in
                let argument term =
                  Term.EApp { Term.operand_raw = Eval.eval st env term }
                in
                let spine =
                  List.take operands args @ List.rev_map argument arguments
                in
                This (Term.VCall (target, spine, image))))
  | _ -> Null

(* A selector may have replaced the name of a family by its record
   image. Recover the original call only when the first field returned
   that very image. The caller still checks both spines and reducts. *)
let selected_family st left right =
  match (left, right) with
  | ( Term.VCall
        ( f,
          Term.EApp
            { operand_raw = Term.VCall (_, _, Term.VCon (_, [ _; field ])) }
          :: _,
          (Term.VDef (d, _ :: _) as image) ),
      Term.VCall
        ( g,
          Term.EApp { operand_raw = Term.VFlex (n, _) }
          :: Term.EApp { operand_raw = Term.VFlex (m, _) }
          :: _,
          Term.VDef (e, _ :: _) ) )
    when f <> g && d = e && d >= 0 && g >= 0
         && st.Term.call_inference = Term.Lossy
         && st.faces.path < 0 && st.operand_capture = None
         && (not (Eval.rewriting_active st))
         && g < st.scope.completed_globals
         && d < st.scope.completed_globals
         && (not (Term.meta_solved st m || Term.meta_solved st n))
         && Term.eta_record st d -> (
      match field.operand_raw with
      | Term.VCall (h, _, v) as call when h = g && v == image ->
          This (call, right)
      | _ -> Null)
  | _ -> Null

(* Limit the extra inspection to functions that construct several fields.
   Stop on any split, unknown head, or long telescope. *)
let record_builder st id =
  let rec constructor room supplied = function
    | Term.App (f, _) when room > 0 -> constructor (room - 1) (supplied + 1) f
    | Term.Con c when c >= 0 && c < st.Term.scope.completed_globals -> (
        match (Term.global st c).definition with
        | Term.Constructor info ->
            info.fields >= 2 && supplied >= info.fields
            && Term.eta_record st info.datatype
        | _ -> false)
    | _ -> false
  in
  let rec body room = function
    | (Term.Bind t | Term.Bound (_, t)) when room > 0 -> body (room - 1) t
    | Term.Body t -> constructor room 0 t
    | _ -> false
  in
  match (Term.global st id).definition with
  | Term.Function { tree = Some t; _ } -> body 64 t
  | _ -> false

(* Read one checked non-pattern clause with the original operands.
   Keep this speculative work bounded independently of the telescope. *)
let call_body st id args =
  let rec collect left tree env = function
    | Term.EApp x :: xs when left > 0 -> (
        Term.tick st;
        match tree with
        | Term.Bind more -> collect (left - 1) more (x :: env) xs
        | _ -> Null)
    | [] -> (
        match tree with Term.Body t -> This (List.rev env, t) | _ -> Null)
    | _ -> Null
  in
  if id < 0 || id >= Term.global_count st then Null
  else
    match Term.global st id with
    | {
     sealed = false;
     definition = Term.Function { tree = Some tree; builtin = None; _ };
     _;
    } ->
        collect 32 tree [] args
    | _ -> Null

(* A solved argument can name a wrapper around the record builder
   on the other side. Open one complete, unsplit clause for distinct heads. Congruence
   requires all the builder arguments, including unused ones. *)
let same_builder (engine : Spines.engine) (st : Term.t) level f xs g ys =
  let rec head room target = function
    | Term.App (fn, _) when room > 0 ->
        Term.tick st;
        head (room - 1) target fn
    | Term.Def id -> id = target
    | _ -> false
  in
  let same_inputs limit a b =
    let read = Spines.inspect_with ~limit ~stop_on_replay:true st in
    let depth = st.depth in
    try
      engine.compare_partial_spine st read level a b
      && match read with Inspect { replay = false; _ } -> true | _ -> false
    with Spines.Replay_required ->
      st.depth <- depth;
      false
  in
  let inspect left wrapper args target other =
    match call_body st wrapper args with
    | This (env, body) when head 32 target body -> (
        match Eval.eval st env body with
        | Term.VCall (id, actual, _) when id = target ->
            let a, b = if left then (actual, other) else (other, actual) in
            let limit = min 2_097_152 (st.fuel lsr 3) in
            same_inputs limit a b
        | _ -> false)
    | _ -> false
  in
  st.call_inference = Term.Lossy
  && st.retain_calls && st.depth < 8 && st.fuel >= 2_097_152
  && st.faces.path < 0 && st.operand_capture = None
  && st.scope.flexible_scrutinee = Null
  && (not
        (st.scope.reading_line || st.scope.reading_endpoint
       || Eval.rewriting_active st))
  && f >= 0 && g >= 0
  && f < st.scope.completed_globals
  && g < st.scope.completed_globals
  && (not ((Term.global st f).sealed || (Term.global st g).sealed))
  && List.compare_length_with xs 4 >= 0
  && List.compare_length_with ys 4 >= 0
  && List.compare_length_with xs 32 <= 0
  && List.compare_length_with ys 32 <= 0
  &&
  if f = g then same_inputs 131_072 xs ys
  else inspect true f xs g ys || inspect false g ys f xs

(* A notation can take an index and a function separately and pass
   them as a pair to its captured operation. Match both wrappers before
   using those two fields as a candidate for the other call's input. *)
let packed_pair st id args constructor =
  let rec forwarded position = function
    | Term.App (fn, Term.Var slot) when slot = position && position < 32 ->
        forwarded (position + 1) fn
    | Term.Def target
      when position = List.length args
           && target >= 0
           && target < st.Term.scope.completed_globals -> (
        match call_body st target args with
        | This
            ( _,
              Term.App
                ( Term.Var 2,
                  Term.App (Term.App (Term.Con c, Term.Var 1), Term.Var 0) ) )
          ->
            c = constructor
        | _ -> false)
    | _ -> false
  in
  match call_body st id args with
  | This (_, term) -> forwarded 0 term
  | Null -> false

let selected st id prefix =
  let partial = Eval.apply_spine st (Eval.eval st [] (Term.Def id)) prefix in
  Eval.force st partial

let paired_notation (engine : Spines.engine) st level left right =
  match (left, right) with
  | ( Term.VCall (f, Term.EApp field :: (_ :: _ as prefix), _),
      Term.VCall
        ( g,
          (Term.EApp fn
           :: Term.EApp ({ operand_raw = Term.VFlex (m, _) } as index)
           :: Term.EApp { operand_raw = Term.VLam _ as operation }
           :: _ as args),
          _ ) )
    when f <> g && f >= 0 && g >= 0
         && f < st.Term.scope.completed_globals
         && g < st.scope.completed_globals
         && st.call_inference = Term.Lossy
         && st.faces.path < 0 && st.operand_capture = None
         && (not (Eval.rewriting_active st))
         && (not (Term.meta_solved st m || (Term.global st f).sealed))
         && List.compare_length_with args 32 <= 0
         && List.compare_length_with prefix 32 <= 0
         && List.for_all (function Term.EApp _ -> true | _ -> false) prefix -> (
      match Eval.force st (Eval.force_operand st field) with
      | Term.VCon (p, [ _; _ ]) as pair
        when p >= 0
             && p < st.scope.completed_globals
             && Term.eta_record st (Term.constructor_info st p).datatype
             && packed_pair st g args p
             && (let info =
                   Term.datatype_info st (Term.constructor_info st p).datatype
                 in
                 not
                   (Term.irrelevant_field info 0 || Term.irrelevant_field info 1))
             && engine.same st level (selected st f prefix) operation ->
          Trials.trial ~commit:true st (fun () ->
              engine.unify st Spines.Solve level pair
                (Term.VCon (p, [ fn; index ]));
              if not (engine.same st level left right) then raise Term.Mismatch)
          = Trials.Fits
      | _ -> false)
  | _ -> false

(* A relation selected from a record can be the very same checked
   function as the other head. Expose it before applying the two operands. *)
let relation st wrapper prefix left right target =
  if
    List.compare_length_with prefix 32 > 0
    || (Term.global st wrapper).sealed || (Term.global st target).sealed
    || not (List.for_all (function Term.EApp _ -> true | _ -> false) prefix)
  then Null
  else
    match selected st wrapper prefix with
    | Term.VDef (id, _) as fn when id = target -> (
        let fn = Eval.apply st fn (Eval.force_operand st left) in
        match Eval.apply st fn (Eval.force_operand st right) with
        | Term.VCall (id, _, _) as call when id = target -> This call
        | _ -> Null)
    | _ -> Null

(* In [?F Γ (g p.fst , (g p.snd.fst , tt)) = h (g p.fst) (g p.snd.fst)]
   the fresh receiver p is outside Γ. Abstract its two images together
   and let pattern assignment invert the resulting constructor spine.
   The original constraints still have to hold with the inferred map. *)
let mapped_fields same st level meta spine head elims =
  let force arg = Eval.force st (Eval.force_operand st arg) in
  let image value inner =
    match value with
    | Term.VRigid (g, Term.EApp arg :: projections)
      when g < level - 1
           && List.compare_length_with projections 8 <= 0
           && List.for_all
                (function Term.EProj _ -> true | _ -> false)
                projections -> (
        match force arg with
        | Term.VRigid (p, [ Term.EProj (0, _) ]) -> p = level - 1 && not inner
        | Term.VRigid (p, [ Term.EProj (0, _); Term.EProj (1, _) ]) ->
            p = level - 1 && inner
        | _ -> false)
    | _ -> false
  in
  match (spine, elims) with
  | ( Term.EApp { operand_raw = Term.VCon (pair, [ tail; first ]) } :: args,
      [ Term.EApp y; Term.EApp x ] )
    when head < level - 1
         && st.Term.operand_capture = None
         && (not (Eval.rewriting_active st))
         && Rename.full_context (level - 1) args -> (
      match force tail with
      | Term.VCon (nested, [ unit; second ]) when nested = pair ->
          let a = force first and b = force second and last = force unit in
          if
            (match last with
            | Term.VCon (_, [])
            | Term.VCon (_, [ { operand_raw = Term.VCon (_, []) } ]) ->
                true
            | _ -> false)
            && image a false && image b true
            && same st level a (force x)
            && same st level b (force y)
          then
            let fresh i = { Term.operand_raw = Term.VRigid (i, []) } in
            let left = fresh (level - 1) and right = fresh level in
            let pack x y = { Term.operand_raw = Term.VCon (pair, [ y; x ]) } in
            let vector = pack left (pack right { Term.operand_raw = last }) in
            Unify_metavariables.assign st (level + 1) meta
              (Term.EApp vector :: args)
              (Term.VRigid (head, [ Term.EApp right; Term.EApp left ]))
          else false
      | _ -> false)
  | _ -> false
