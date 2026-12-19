module Metavariables = Unify_metavariables
module Spines = Unify_spines
module Trials = Unify_trials

(* The application has already compared the four operands. Its image
   may be precisely the same level and endpoints, with the carrier
   under a constant interval lambda. Check the actual images: neither
   an identifier nor the function's type proves that it forwarded its
   arguments. Restrict the environment lookup to the four call slots. *)
let forwarded_path st arguments image =
  match (arguments, Eval.observed st image) with
  | ( [ Term.EApp y; Term.EApp x; Term.EApp carrier; Term.EApp level ],
      Term.VDef
        ( path,
          [
            Term.EApp y';
            Term.EApp x';
            Term.EApp
              {
                Term.operand_raw =
                  Term.VLam (binder, { Term.body = Term.Var k; env });
              };
            Term.EApp level';
          ] ) )
    when path = st.Term.faces.path && path >= 0 && k > 0 && k <= 4
         && binder.visibility = Term.Explicit
         && (not (binder.irrelevant || binder.erased))
         && level == level' && x == x' && y == y' -> (
      match List.nth_opt env (k - 1) with
      | Some value -> value == carrier
      | None -> false)
  | _ -> false

(* A copattern call at a generic point is stuck on the record. If
   assignment quotes just that call, the resulting lambda will apply the
   definition as an ordinary function even at its two endpoints. Restore
   the eliminator from the declared path type before abstracting the
   point. Use the call's own faces, never those of the proposed solution. *)
let projected_line st x rhs =
  let rec projected = function
    | Term.Bind t -> projected t
    | Term.Copattern _ -> true
    | _ -> false
  in
  match Eval.observed st rhs with
  | Term.VBlocked
      ( fn,
        Term.EApp { Term.operand_raw = Term.VRigid (k, []) as i } :: prefix,
        reason )
    when k = x && reason = Term.rigid && fn >= 0
         && st.Term.faces.path_elim >= 0
         && st.operand_capture = None
         && not (Eval.rewriting_active st) -> (
      let entry = Term.global st fn in
      match entry.Term.definition with
      | Term.Function { Term.tree = Some t; _ } when projected t -> (
          match Spines.applied_type st entry prefix with
          | Term.VDef (p, ([ _; _; _; _ ] as boundary)) when p = st.faces.path
            ->
              Term.VDef
                ( st.faces.path_elim,
                  Term.EApp { Term.operand_raw = i }
                  :: Term.EApp { Term.operand_raw = Term.VDef (fn, prefix) }
                  :: boundary )
          | _ -> rhs
          | exception Term.Mismatch -> rhs)
      | _ -> rhs)
  | _ -> rhs

(* A fresh line may also abstract over an explicit eta expansion.
   Keep the two fields intact for Rename.invert_fields to check. *)
let path_pair st x value =
  match Eval.observed st value with
  | Term.VCon
      ( con,
        [
          { Term.operand_raw = Term.VRigid (b, [ Term.EProj (1, snd) ]) };
          { Term.operand_raw = Term.VRigid (a, [ Term.EProj (0, fst) ]) };
        ] )
    when a = b && a < x
         && st.Term.call_inference = Term.Unique
         && st.operand_capture = None
         && not (Eval.rewriting_active st) ->
      Term.tick st;
      let data = (Term.constructor_info st con).Term.datatype in
      let info = Term.datatype_info st data in
      Term.eta_record st data && info.defined
      && Array.length info.constructors = 1
      && info.constructors.(0) = con
      && Array.length info.projections = 2
      && info.projections.(0) = fst
      && info.projections.(1) = snd
      && (not (Term.irrelevant_field info 0 || Term.irrelevant_field info 1))
      && (not (Term.global st data).Term.sealed)
      && (not (Term.global st con).Term.sealed)
      && (not (Term.global st fst).Term.sealed)
      && not (Term.global st snd).Term.sealed
  | _ -> false

let rec path_spine st x fresh seen = function
  | [] -> if seen then `Pairs else `Variables
  | Term.EApp v :: rest -> (
      let v = Eval.force_operand st v in
      match Eval.force st v with
      | Term.VRigid (k, []) when k < x -> path_spine st x fresh seen rest
      | v when fresh && path_pair st x v -> path_spine st x fresh true rest
      | _ -> `Invalid)
  | _ -> `Invalid

let awaits_argument st id =
  match (Term.global st id).Term.definition with
  | Term.Function { Term.tree = Some _; _ } -> true
  | _ -> false

let force_path_operand st operand =
  Eval.force st (Eval.force_operand st operand)

let transposed_face st level = function
  | [ Term.EApp i; Term.EApp edge; _; _; _; _ ] -> (
      match (force_path_operand st i, force_path_operand st edge) with
      | ( Term.VRigid (x, []),
          Term.VBlocked (op, [ Term.EApp j; Term.EApp square; _; _; _; _ ], _) )
        when x = level - 2 && Spines.path_application st op -> (
          match (force_path_operand st j, force_path_operand st square) with
          | Term.VRigid (y, []), Term.VFlex _ -> y = level - 1
          | _ -> false)
      | _ -> false)
  | _ -> false

let rec spine_at_older_point st point spine =
  Term.tick st;
  match spine with
  | [
   Term.EApp { Term.operand_raw = Term.VRigid (argument, []) };
   Term.EApp { Term.operand_raw = Term.VRigid (path, _) };
   _;
   _;
   _;
   _;
  ] ->
      argument = point && path < point
  | Term.EApp
      { Term.operand_raw = Term.VRigid (argument, ([] | [ Term.EProj _ ])) }
    :: rest
    when argument < point ->
      spine_at_older_point st point rest
  | Term.EProj _ :: rest -> spine_at_older_point st point rest
  | _ -> false

(* Some families keep the path point under a map, as in
   [λ i → Σ A (λ a → f a ≡ g (q i))]. The assignment still checks scope,
   both endpoints, and the original equation. *)
let older_path_result st point = function
  | Term.VCon _ -> true
  | Term.VRigid (head, ([] | [ Term.EProj _ ])) -> head < point
  | Term.VDef (op, spine) when op = st.Term.faces.path_elim -> (
      (* An interval application of a higher constructor retains its
         point under later binders. Assignment checks that none of those
         binders escape through the constructor's parameters. *)
      match Eval.observed_spine st spine with
      | [
       Term.EApp { Term.operand_raw = Term.VRigid (argument, []) };
       Term.EApp { Term.operand_raw = Term.VCon _ };
       _;
       _;
       _;
       _;
      ] ->
          argument = point
      | spine -> spine_at_older_point st point spine)
  | Term.VRigid
      (head, Term.EApp { Term.operand_raw = Term.VDef (op, spine) } :: _)
    when op = st.Term.faces.path_elim ->
      head < point
      && spine_at_older_point st point (Eval.observed_spine st spine)
  | _ -> false

(* Solve [?p @ i @ j … = v] by abstracting the right side over
   consecutive fresh interval variables. Keep each path eliminator so
   both faces of each dimension compute after assignment. *)
let rec assign_path ~(unify : Spines.convert) ?(pending = false) st level
    blocked rhs =
  (* The arms below look through operands of both sides. *)
  let blocked = Eval.observed_spine st blocked in
  let rhs = Eval.observed st rhs in
  let names = st.Term.faces.endpoints in
  (* A cube face can present its square as [?p @ j @ i]. Admit exactly
     the two newest variables in this order. All arguments of [?p] must
     predate both coordinates, just as in the ordinary order. *)
  let transposed = pending && transposed_face st level blocked in
  let check (path, left, right) =
    let solution = Eval.force st path in
    unify st Spines.Solve level
      (Eval.apply st solution (Term.VDef (names.Term.zero, [])))
      left;
    unify st Spines.Solve level
      (Eval.apply st solution (Term.VDef (names.one, [])))
      right
  in
  let rec collect next points faces = function
    | [ Term.EApp i; Term.EApp path; Term.EApp right; Term.EApp left; _; _ ]
      -> (
        let i = Eval.force_operand st i in
        let path = Eval.force_operand st path in
        let right = Eval.force_operand st right in
        let left = Eval.force_operand st left in
        Term.tick st;
        match Eval.force st i with
        (* Negation is its own inverse. A comparison under later binders
           can still use an earlier coordinate. Reflect just that slot,
           check both endpoints and replay the equation read-only. *)
        | Term.VDef (neg, [ Term.EApp inner ]) as reversed
          when points = [] && faces = [] && st.operand_capture = None
               && (not (Eval.rewriting_active st))
               &&
               match (Term.global st neg).Term.definition with
               | Term.Primitive (Term.Interval_negation ep) ->
                   ep.Term.zero = names.zero && ep.one = names.one
               | _ -> false -> (
            let inner = Eval.force_operand st inner in
            match (Eval.force st inner, Eval.force st path) with
            | (Term.VRigid (x, []) as point), Term.VFlex (meta, args)
              when (x = next
                   || (x >= 0 && x < next && older_path_result st x rhs))
                   && List.for_all
                        (function
                          | Term.EApp v -> (
                              let v = Eval.force_operand st v in
                              match Eval.force st v with
                              | Term.VRigid (k, []) -> k < x
                              | _ -> false)
                          | _ -> false)
                        args ->
                Trials.trial ~commit:true st (fun () ->
                    let env =
                      List.init level (fun i ->
                          Term.tick st;
                          {
                            Term.operand_raw =
                              (if level - 1 - i = x then reversed
                               else Term.VRigid (level - 1 - i, []));
                          })
                    in

                    let candidate =
                      Eval.eval st env (Eval.quote st level rhs)
                    in
                    if
                      not
                        (Metavariables.assign st level meta
                           (Term.EApp { Term.operand_raw = point } :: args)
                           candidate)
                    then raise Term.Mismatch;
                    check (path, left, right);
                    unify st Spines.Read level
                      (Eval.apply st (Eval.force st path) reversed)
                      rhs)
                = Trials.Fits
            | _ -> false)
        (* When a square solution is checked on its inner faces the
           outer coordinate is no longer the newest variable. A point
           constructor may still determine that edge. Comparing families
           under a binder also exposes [?p i = q i] or [?p i = x], with
           q or x (possibly a projection) in scope before i. Keep both
           faces. Assignment checks that no later variable escapes. *)
        | Term.VRigid (x, []) as point
          when x = next
               || (x < next && points = [] && older_path_result st x rhs) -> (
            let points = Term.EApp { Term.operand_raw = point } :: points in
            let faces = (path, left, right) :: faces in
            match Eval.force st path with
            | Term.VBlocked (id, args, _) when Spines.path_application st id ->
                collect
                  (if transposed then level - 1 else x - 1)
                  points faces args
            | Term.VFlex (meta, args) -> (
                match
                  path_spine st
                    (if transposed then level - 2 else x)
                    (x = next && List.compare_length_with points 1 = 0)
                    false args
                with
                | `Invalid -> false
                | (`Pairs | `Variables) as spine ->
                    (* Roll back the whole candidate if any face disagrees
                       or would leave an equation pending. *)
                    Trials.trial ~commit:true st (fun () ->
                        let candidate =
                          match faces with
                          | [ _ ] -> projected_line st x rhs
                          | _ -> rhs
                        in
                        if
                          not
                            (Metavariables.assign st level meta
                               (List.rev_append points args)
                               candidate)
                        then raise Term.Mismatch;
                        List.iter check faces;
                        if
                          spine = `Pairs || candidate != rhs || pending
                          || x < next
                             &&
                             match rhs with
                             | Term.VRigid (_, Term.EApp _ :: _) -> true
                             | _ -> false
                        then
                          unify st Spines.Read level
                            (List.fold_left (Eval.apply_elim st)
                               (Eval.force st path) points)
                            rhs)
                    = Trials.Fits)
            | _ -> false)
        | _ -> false)
    | _ -> false
  in
  names.zero >= 0 && names.one >= 0
  &&
  match (blocked, rhs) with
  | ( Term.EApp { Term.operand_raw = Term.VRigid (a, []) as arg }
      :: ([
            Term.EApp { Term.operand_raw = Term.VRigid (i, []) as point };
            Term.EApp path;
            _;
            _;
            _;
            _;
          ] as line),
      Term.VDef
        ( op,
          Term.EApp { Term.operand_raw = Term.VRigid (b, []) }
          :: ([
                Term.EApp { Term.operand_raw = Term.VRigid (j, []) };
                _;
                _;
                _;
                _;
                _;
              ] as other) ) )
    when op = st.faces.path_elim && a = b
         && a = level - 1
         && i = j
         && i = level - 2 ->
      (* Strip the common fresh argument from two function-valued lines.
         Solve the path with both faces intact and replay the full equation
         without making any further assignments. *)
      let path = Eval.force_operand st path in
      Trials.trial ~commit:true st (fun () ->
          if not (assign_path ~unify st level line (Term.VDef (op, other))) then
            raise Term.Mismatch;
          unify st Spines.Read level
            (Eval.apply st (Eval.apply st (Eval.force st path) point) arg)
            rhs)
      = Trials.Fits
  | ( [
        Term.EApp { Term.operand_raw = Term.VRigid (i, []) as point };
        Term.EApp path;
        Term.EApp right;
        Term.EApp left;
        _;
        _;
      ],
      Term.VDef
        ( op,
          [
            Term.EApp { Term.operand_raw = Term.VRigid (j, []) };
            Term.EApp { Term.operand_raw = Term.VBlocked (_, _, blocker) };
            _;
            _;
            _;
            _;
          ] ) )
    when op = st.faces.path_elim && i = j
         && i = level - 2
         && blocker = Term.rigid -> (
      let path = Eval.force_operand st path in
      let right = Eval.force_operand st right in
      let left = Eval.force_operand st left in
      (* Extensionality can introduce the domain variable after the
         interval variable: [?p Γ x @ i = q x @ i]. Abstract the two
         variables in application order. The intact path eliminator
         computes both endpoints when checking the candidate. *)
      match Eval.observed st (Eval.force st path) with
      | Term.VFlex
          ( meta,
            (Term.EApp { Term.operand_raw = Term.VRigid (x, []) } :: rest as
             args) )
        when x = level - 1
             && List.for_all
                  (function
                    | Term.EApp { Term.operand_raw = Term.VRigid (k, []) } ->
                        k < i
                    | _ -> false)
                  rest ->
          Trials.trial ~commit:true st (fun () ->
              if
                not
                  (Metavariables.assign st level meta
                     (Term.EApp { Term.operand_raw = point } :: args)
                     rhs)
              then raise Term.Mismatch;
              check (path, left, right);
              unify st Spines.Read level
                (Eval.apply st (Eval.force st path) point)
                rhs)
          = Trials.Fits
      | _ -> false)
  | _ -> collect (if transposed then level - 2 else level - 1) [] [] blocked

(* Prefer a copattern call with its declared faces to the fields
   exposed by record eta. Keep the constructor trial as a fallback. *)
let assign_point ~(unify : Spines.convert) st level blocked original rhs =
  let attempt value = assign_path ~unify st level blocked value in
  (match Eval.force st original with
  | Term.VBlocked (_, _, k) as call when k = Term.rigid -> attempt call
  | _ -> false)
  || attempt rhs

(* In lossy mode the original call can hide the blocker. For a pending
   definition use its forced image, check all faces and replay the entire
   application without further assignments. *)
let assign_blocked_path ~(unify : Spines.convert) st level blocked blocker
    original forced =
  if blocker = Term.rigid then assign_path ~unify st level blocked original
  else
    Term.is_undefined blocker
    && st.Term.operand_capture = None
    && (not (Eval.rewriting_active st))
    && assign_path ~unify ~pending:true st level blocked forced

(* Comparing two copies of the same Pi body can expose [(?p @ i) x]
   only after evaluating [(q @ i) x] to a stuck helper. Recover [q]
   from the other closure only if the new equations actually compare
   these lines at the fresh argument. The captured type, including both
   faces, must agree. Leave all constraints for the ordinary retry. *)
let recover_function_line ~(unify : Spines.convert) st level pending left right
    =
  let recover flex named =
    match
      ( Eval.observed st (Eval.force st flex),
        Eval.observed st (Eval.force st named) )
    with
    | ( Term.VBlocked
          ( elim,
            (Term.EApp { Term.operand_raw = Term.VRigid (i, []) }
             :: Term.EApp path
             :: boundary as line),
            _ ),
        Term.VDef
          (fn, Term.EApp { Term.operand_raw = Term.VRigid (j, []) } :: prefix) )
      when elim = st.Term.faces.path_elim
           && i = j
           && i = level - 1
           && List.compare_length_with boundary 4 = 0
           && fn >= 0 && awaits_argument st fn -> (
        let path = Eval.force_operand st path in
        let observes a b =
          match (Eval.observed st a, Eval.observed st b) with
          | ( Term.VBlocked
                ( id,
                  Term.EApp { Term.operand_raw = Term.VRigid (x, []) } :: args,
                  _ ),
              Term.VBlocked
                ( _,
                  Term.EApp { Term.operand_raw = Term.VRigid (y, []) }
                  :: Term.EApp { Term.operand_raw = Term.VRigid (k, []) }
                  :: _,
                  reason ) ) ->
              id = elim && args == line && x = level && y = level && k = i
              && reason = Term.rigid
          | _ -> false
        in
        let rec find = function
          | (eq : Term.postponed) :: rest as all when all != pending ->
              Term.tick st;
              if
                (not eq.Term.guarded)
                && eq.level = level + 1
                && (observes eq.left eq.right || observes eq.right eq.left)
              then Some eq
              else find rest
          | _ -> None
        in
        match (Eval.observed st (Eval.force st path), find st.postponed) with
        | Term.VFlex (meta, args), Some eq
          when List.for_all
                 (fun arg ->
                   Term.tick st;
                   match arg with
                   | Term.EApp { Term.operand_raw = Term.VRigid (k, []) } ->
                       k < i
                   | _ -> false)
                 args ->
            ignore
              (Trials.trial ~commit:true st (fun () ->
                   let declared =
                     Spines.applied_type st (Term.global st fn) prefix
                   in
                   unify st Spines.Read level declared
                     (Term.VDef (st.faces.path, boundary));
                   if
                     not
                       (Metavariables.assign st level meta args
                          (Term.VDef (fn, prefix)))
                   then raise Term.Mismatch;
                   unify st Spines.Read eq.Term.level eq.left eq.right))
        | _ -> ())
    | _ -> ()
  in
  match (Eval.observed_fields st left, Eval.observed_fields st right) with
  | ( [ { Term.operand_raw = Term.VBlocked _ as flex } ],
      [ { Term.operand_raw = Term.VDef _ as named } ] )
  | ( [ { Term.operand_raw = Term.VDef _ as named } ],
      [ { Term.operand_raw = Term.VBlocked _ as flex } ] ) ->
      recover flex named
  | _ -> ()

(* A neutral path application against something else. Eta for paths
   applies the other side to a fresh variable as a function, so compare
   [p @ r] there as the application [p r]. [r] is not an endpoint, or the
   path application would have reduced. *)
let path_unfold st spine =
  match List.rev spine with
  | Term.EApp _ :: Term.EApp _ :: Term.EApp _ :: Term.EApp _
    :: Term.EApp path
    :: Term.EApp point
    :: rest ->
      let path = Eval.force_operand st path in
      let point = Eval.force_operand st point in
      List.fold_left (Eval.apply_elim st) (Eval.apply st path point) rest
  | _ -> raise Term.Mismatch

let unify_path ~(unify : Spines.convert) st (mode @ local) level left left_spine
    right right_spine =
  if Spines.path_application st left then
    unify st mode level
      (path_unfold st left_spine)
      (Term.VDef (right, right_spine))
  else
    unify st mode level
      (Term.VDef (left, left_spine))
      (path_unfold st right_spine)

(* Projected paths compute only the requested field to allow a field to
   use its siblings. During whole-record conversion expose the constructor
   again, but only for fully applied definitions of records with eta. *)
let force_record st value =
  match Eval.force st value with
  | Term.VBlocked (id, spine, blocker) as value
    when blocker = Term.rigid && st.Term.faces.path >= 0 -> (
      let rec expose tree = function
        | Term.EApp _ :: rest -> (
            match tree with Term.Bind tree -> expose tree rest | _ -> value)
        | [] -> (
            match tree with
            | Term.Copattern { record; fields } when Term.eta_record st record
              ->
                let info = Term.datatype_info st record in
                let arguments = Eval.arguments_of st spine in
                let values = ref [] in
                Iarray.iter
                  (fun field ->
                    Term.tick st;
                    let v =
                      if field = Term.erased then Term.VDef (Term.erased, [])
                      else Eval.apply_global st field arguments
                    in
                    values := { Term.operand_raw = v } :: !values)
                  fields;
                Term.VCon (info.Term.constructors.(0), !values)
            | Term.Copattern _
              when st.operand_capture = None && not (Eval.rewriting_active st)
              -> (
                (* Substitution in a generic copattern call may turn its
                   last argument into an endpoint after path application
                   has consumed the eliminator. Recover the declared
                   boundary, never eta-expand a record without eta. *)
                match Eval.observed_spine st spine with
                | Term.EApp { Term.operand_raw = Term.VDef (i, []) } :: prefix
                  when i >= 0
                       && (i = st.faces.endpoints.zero
                          || i = st.faces.endpoints.one) -> (
                    match Spines.applied_type st (Term.global st id) prefix with
                    | Term.VDef (p, [ Term.EApp r; Term.EApp l; _; _ ])
                      when p = st.faces.path ->
                        let r = Eval.force_operand st r in
                        let l = Eval.force_operand st l in
                        Eval.force st
                          (if i = st.faces.endpoints.zero then l else r)
                    | _ -> value
                    | exception Term.Mismatch -> value)
                | _ -> value)
            | _ -> value)
        | Term.EProj _ :: _ -> value
      in
      match (Term.global st id).Term.definition with
      | Term.Function { Term.tree = Some tree; _ } -> expose tree spine
      | _ -> value)
  | value -> value

(* Suspended prefixes end in rigid variables. Different prefix lengths
   leave a successor against a variable, and a literal cannot have that
   variable as its tail. Equal lengths still require comparing the tails
   at the caller's type, including their spines. *)

let unify_constructor_function (engine : Spines.engine) st (mode @ local) level
    id spine constructor =
  match Spines.applied_type st (Term.global st id) spine with
  | Term.VPi (binder, _, codomain)
    when binder.visibility = Term.Explicit
         && (not (binder.irrelevant || binder.erased))
         && st.operand_capture = None
         && not (Eval.rewriting_active st) -> (
      (* A constructor missing one field can be the function compared to
         a substitution. Require the same visible result datatype before
         comparing the two applications at a fresh variable. *)
      match constructor with
      | Term.VCon (c, fields) when c >= 0 && not (Term.global st c).sealed -> (
          let info = Term.constructor_info st c in
          if
            info.fields = 0
            || List.compare_length_with fields (info.fields - 1) <> 0
          then raise Term.Mismatch;
          let fresh = Term.VRigid (level, []) in
          match Eval.force st (Eval.instantiate st codomain fresh) with
          | Term.VDef (target, _)
            when target = info.datatype
                 && (not (Term.global st target).sealed)
                 &&
                 let data = Term.datatype_info st target in
                 data.defined && not data.record ->
              engine.unify st mode (level + 1)
                (Eval.apply st (Term.VDef (id, spine)) fresh)
                (Eval.apply st constructor fresh)
          | _ -> raise Term.Mismatch)
      | _ -> raise Term.Mismatch)
  (* A named path such as [cong f p] may reduce at a generic point to
     a path constructor. Preserve its boundary wrapper. *)
  | Term.VDef (path, boundary) when path >= 0 && path = st.Term.faces.path -> (
      let fresh = Term.VRigid (level, []) in
      match
        Eval.observed st
          (Eval.force st (Eval.apply st (Term.VDef (id, spine)) fresh))
      with
      | Term.VDef
          ( head,
            Term.EApp { Term.operand_raw = Term.VRigid (i, []) }
            :: Term.EApp { Term.operand_raw = Term.VCon _ as actual }
            :: faces )
        when Spines.path_application st head
             && i = level
             && List.compare_length_with faces 4 = 0 ->
          engine.unify_spine st mode (level + 1) boundary faces;
          engine.unify st mode (level + 1) actual constructor
      | Term.VBlocked (_, _, blocker) when blocker >= 0 ->
          (* Retry the original path, preserving the constructor boundary
             while an overloaded argument waits for its carrier. *)
          engine.postpone st mode level (Term.VDef (id, spine)) constructor
      | _ -> raise Term.Mismatch)
  | _ -> raise Term.Mismatch

(* Compare checked functions at a Pi type by applying them to a fresh
   argument. The applications can determine universes left open by the
   telescope equations. Distinct datatype heads remain nominal. *)
