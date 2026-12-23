module Metavariables = Unify_metavariables
module Spines = Unify_spines
module Trials = Unify_trials

let force_path_operand st operand =
  Eval.force st (Eval.force_operand st operand)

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

type face = { path : Term.value; left : Term.value; right : Term.value }

(* The solution of [path] must have both declared endpoints. *)
let check_face ~(unify : Spines.convert) st level { path; left; right } =
  let names = st.Term.faces.endpoints in
  let solution = Eval.force st path in
  let at endpoint = Eval.apply st solution (Term.VDef (endpoint, [])) in
  unify st Spines.Solve level (at names.Term.zero) left;
  unify st Spines.Solve level (at names.one) right

let assign_or_mismatch st level meta spine candidate =
  if not (Metavariables.assign st level meta spine candidate) then
    raise Term.Mismatch

let variable_before st bound = function
  | Term.EApp operand -> (
      match Eval.force st (Eval.force_operand st operand) with
      | Term.VRigid (variable, []) -> variable < bound
      | _ -> false)
  | Term.EProj _ -> false

let is_negation st head =
  let names = st.Term.faces.endpoints in
  match (Term.global st head).Term.definition with
  | Term.Primitive (Term.Interval_negation ends) ->
      ends.Term.zero = names.zero && ends.one = names.one
  | _ -> false

(* Negation is its own inverse. A comparison under later binders
   can still use an earlier coordinate. Reflect just that slot,
   check both endpoints and replay the equation read-only. *)
let assign_reversed ~(unify : Spines.convert) st level rhs ~next ~reversed
    ~inner face =
  match (Eval.force st inner, Eval.force st face.path) with
  | (Term.VRigid (x, []) as point), Term.VFlex (meta, arguments)
    when (x = next || (x >= 0 && x < next && older_path_result st x rhs))
         && List.for_all (variable_before st x) arguments ->
      Trials.trial ~commit:true st (fun () ->
          let env =
            List.init level (fun index ->
                Term.tick st;
                let variable = level - 1 - index in
                {
                  Term.operand_raw =
                    (if variable = x then reversed
                     else Term.VRigid (variable, []));
                })
          in
          let candidate = Eval.eval st env (Eval.quote st level rhs) in
          assign_or_mismatch st level meta
            (Term.EApp { Term.operand_raw = point } :: arguments)
            candidate;
          check_face ~unify st level face;
          unify st Spines.Read level
            (Eval.apply st (Eval.force st face.path) reversed)
            rhs)
      = Trials.Fits
  | _ -> false

(* [?p] applied to the coordinates in [points], ending at [x], with one
   face for each of them. Roll back the whole candidate if any face
   disagrees or would leave an equation pending. *)
let assign_line ~(unify : Spines.convert) st level rhs ~pending ~bound
    ~outermost ~newest x points faces path meta arguments =
  match path_spine st bound (newest && outermost) false arguments with
  | `Invalid -> false
  | (`Pairs | `Variables) as spine ->
      Trials.trial ~commit:true st (fun () ->
          let candidate =
            match faces with [ _ ] -> projected_line st x rhs | _ -> rhs
          in
          assign_or_mismatch st level meta
            (List.rev_append points arguments)
            candidate;
          List.iter (check_face ~unify st level) faces;
          let applied_variable =
            match rhs with
            | Term.VRigid (_, Term.EApp _ :: _) -> true
            | _ -> false
          in
          if
            spine = `Pairs || candidate != rhs || pending
            || ((not newest) && applied_variable)
          then
            unify st Spines.Read level
              (List.fold_left (Eval.apply_elim st) (Eval.force st path) points)
              rhs)
      = Trials.Fits

(* Collect the coordinates of nested path applications from the outermost
   inwards. [next] is the coordinate expected at this depth. *)
let rec collect_line ~(unify : Spines.convert) st level rhs ~pending ~transposed
    next points faces = function
  | [ Term.EApp i; Term.EApp path; Term.EApp right; Term.EApp left; _; _ ] -> (
      let i = Eval.force_operand st i in
      let path = Eval.force_operand st path in
      let right = Eval.force_operand st right in
      let left = Eval.force_operand st left in
      let face = { path; left; right } in
      Term.tick st;
      match Eval.force st i with
      | Term.VDef (neg, [ Term.EApp inner ]) as reversed
        when points = [] && faces = [] && st.operand_capture = None
             && (not (Eval.rewriting_active st))
             && is_negation st neg ->
          let inner = Eval.force_operand st inner in
          assign_reversed ~unify st level rhs ~next ~reversed ~inner face
      (* When a square solution is checked on its inner faces the
         outer coordinate is no longer the newest variable. A point
         constructor may still determine that edge. Comparing families
         under a binder also exposes [?p i = q i] or [?p i = x], with
         q or x (possibly a projection) in scope before i. Keep both
         faces. Assignment checks that no later variable escapes. *)
      | Term.VRigid (x, []) as point
        when x = next || (x < next && points = [] && older_path_result st x rhs)
        -> (
          let outermost = points = [] in
          let points = Term.EApp { Term.operand_raw = point } :: points in
          let faces = face :: faces in
          match Eval.force st path with
          | Term.VBlocked (id, arguments, _) when Spines.path_application st id
            ->
              collect_line ~unify st level rhs ~pending ~transposed
                (if transposed then level - 1 else x - 1)
                points faces arguments
          | Term.VFlex (meta, arguments) ->
              assign_line ~unify st level rhs ~pending
                ~bound:(if transposed then level - 2 else x)
                ~outermost ~newest:(x = next) x points faces path meta arguments
          | _ -> false)
      | _ -> false)
  | _ -> false

(* Extensionality can introduce the domain variable after the
   interval variable: [?p Γ x @ i = q x @ i]. Abstract the two
   variables in application order. The intact path eliminator
   computes both endpoints when checking the candidate. *)
let assign_under_argument ~(unify : Spines.convert) st level rhs ~point face =
  let coordinate = level - 2 in
  let older = function
    | Term.EApp { Term.operand_raw = Term.VRigid (variable, []) } ->
        variable < coordinate
    | _ -> false
  in
  match Eval.observed st (Eval.force st face.path) with
  | Term.VFlex
      ( meta,
        (Term.EApp { Term.operand_raw = Term.VRigid (x, []) } :: rest as
         arguments) )
    when x = level - 1 && List.for_all older rest ->
      Trials.trial ~commit:true st (fun () ->
          assign_or_mismatch st level meta
            (Term.EApp { Term.operand_raw = point } :: arguments)
            rhs;
          check_face ~unify st level face;
          unify st Spines.Read level
            (Eval.apply st (Eval.force st face.path) point)
            rhs)
      = Trials.Fits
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
         && blocker = Term.rigid ->
      let path = Eval.force_operand st path in
      let right = Eval.force_operand st right in
      let left = Eval.force_operand st left in
      assign_under_argument ~unify st level rhs ~point { path; left; right }
  | _ ->
      collect_line ~unify st level rhs ~pending ~transposed
        (if transposed then level - 2 else level - 1)
        [] [] blocked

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
