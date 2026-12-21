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
  | () -> st.inversion_depth <- depth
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
