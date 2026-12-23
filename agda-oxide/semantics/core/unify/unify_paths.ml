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

let awaits_argument st id =
  match (Term.global st id).Term.definition with
  | Term.Function { Term.tree = Some _; _ } -> true
  | _ -> false

(* Whether [left = right] applies the path application [line] to the variable
   [level], against a rigid call that takes the point [point] and then the
   same variable. *)
let compares_line st level point line left right =
  match (Eval.observed st left, Eval.observed st right) with
  | ( Term.VBlocked
        (id, Term.EApp { Term.operand_raw = Term.VRigid (x, []) } :: args, _),
      Term.VBlocked
        ( _,
          Term.EApp { Term.operand_raw = Term.VRigid (y, []) }
          :: Term.EApp { Term.operand_raw = Term.VRigid (k, []) }
          :: _,
          reason ) ) ->
      id = st.Term.faces.path_elim
      && args == line && x = level && y = level && k = point
      && reason = Term.rigid
  | _ -> false

(* The equation postponed since [pending] that compares [line] at the variable
   [level]. *)
let line_equation st level point line pending =
  let rec find = function
    | (eq : Term.postponed) :: rest as all when all != pending ->
        Term.tick st;
        if
          (not eq.Term.guarded)
          && eq.level = level + 1
          && (compares_line st level point line eq.left eq.right
             || compares_line st level point line eq.right eq.left)
        then Some eq
        else find rest
    | _ -> None
  in
  find st.Term.postponed

(* Comparing two copies of the same Pi body can expose [(?p @ i) x]
   only after evaluating [(q @ i) x] to a stuck helper. Recover [q]
   from the other closure only if the new equations actually compare
   these lines at the fresh argument. The captured type, including both
   faces, must agree. Leave all constraints for the ordinary retry. *)
let recover_function_line ~(unify : Spines.convert) st level pending left right
    =
  let solve meta args fn prefix boundary (eq : Term.postponed) =
    let declared = Spines.applied_type st (Term.global st fn) prefix in
    unify st Spines.Read level declared
      (Term.VDef (st.Term.faces.path, boundary));
    if not (Metavariables.assign st level meta args (Term.VDef (fn, prefix)))
    then raise Term.Mismatch;
    unify st Spines.Read eq.level eq.left eq.right
  in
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
        let earlier argument =
          Term.tick st;
          match argument with
          | Term.EApp { Term.operand_raw = Term.VRigid (k, []) } -> k < i
          | _ -> false
        in
        match
          ( Eval.observed st (Eval.force st path),
            line_equation st level i line pending )
        with
        | Term.VFlex (meta, args), Some eq when List.for_all earlier args ->
            ignore
              (Trials.trial ~commit:true st (fun () ->
                   solve meta args fn prefix boundary eq))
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

let unify_constructor_function (engine : Spines.engine) st (mode @ local) level
    id spine constructor =
  match Spines.applied_type st (Term.global st id) spine with
  | Term.VPi _ as ty
    when st.operand_capture = None && not (Eval.rewriting_active st) -> (
      (* A path constructor may be passed to a recursor alongside its
         eta expansion. Supply each missing field to both functions and
         require the expansion to compute the same constructor. *)
      match constructor with
      | Term.VCon (c, fields) when c >= 0 && not (Term.global st c).sealed ->
          let info = Term.constructor_info st c in
          let target = info.datatype in
          let data = Term.datatype_info st target in
          if (not data.defined) || data.record || (Term.global st target).sealed
          then raise Term.Mismatch;
          let rec compare n level ty lhs rhs =
            match ty with
            | Term.VPi (b, _, codomain)
              when n > 0
                   && b.visibility = Term.Explicit
                   && not (b.irrelevant || b.erased) ->
                Term.tick st;
                let z = Term.VRigid (level, []) in
                compare (n - 1) (level + 1)
                  (Eval.force st (Eval.instantiate st codomain z))
                  (Eval.apply st lhs z) (Eval.apply st rhs z)
            | Term.VDef (d, _)
              when n = 0
                   && (d = target
                      || d >= 0 && d = st.faces.path
                         &&
                         match Eval.force st lhs with
                         | Term.VCon (k, _) -> k = c
                         | _ -> false) ->
                engine.unify st mode level lhs rhs
            | _ -> raise Term.Mismatch
          in
          let n = info.fields - List.length fields in
          if n <= 0 || n > 32 then raise Term.Mismatch;
          compare n level ty (Term.VDef (id, spine)) constructor [@nontail]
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
