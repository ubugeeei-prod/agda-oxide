module Metavariables = Unify_metavariables
module PairSolutions = Unify_pair_solutions
module UnusedFields = Unify_unused_fields

let uses_field = UnusedFields.uses_field

(* The variables that fields are, or are projections of. *)
let rec field_variables st projection = function
  | [] -> Some []
  | field :: rest -> (
      let field = Eval.force_operand st field in
      Term.tick st;
      match (Eval.force st field, field_variables st projection rest) with
      (* A projection in an eta record also uses its receiver. Exclude
         that receiver from the inverse just like a bare field variable. *)
      | Term.VRigid (variable, spine), Some variables
        when List.for_all
               (function
                 | Term.EProj (field, id) ->
                     Term.tick st;
                     UnusedFields.relevant st projection field id
                 | Term.EApp _ -> false)
               spine ->
          Some (variable :: variables)
      | _ -> None)

(* An inverse without the entries of [variables]. *)
let rec without variables (map @ local) = exclave_
  match map with
  | [] -> []
  | (key, _) :: rest when List.mem key variables -> without variables rest
  | entry :: rest -> entry :: without variables rest

(* In [?B Γ (a , x) = A] or [?B Γ (a , x) z = A], the solution
   can depend on a unique parameter of Γ independent of the fields
   and of any trailing variable. Keep the original positions in Γ. *)
let independent st projection level meta value ~extra constructor fields args =
  if
    (not (UnusedFields.invertible_record st constructor))
    || List.compare_length_with fields
         (Term.constructor_info st constructor).Term.fields
       <> 0
  then false
  else
    match field_variables st projection fields with
    | None -> false
    | Some variables -> (
        match Rename.invert st args with
        | None -> false
        | Some (arity, map) ->
            let width = arity + extra in
            Metavariables.install st meta width
              (Rename.rename st meta width level (without variables map) value))

(* Whether a projection of a variable applied to arguments is itself
   applied. *)
let rec applied_receiver st = function
  | Term.EApp _ :: rest ->
      Term.tick st;
      applied_receiver st rest
  | Term.EProj _ :: Term.EApp _ :: _ -> true
  | _ -> false

(* The other side eliminates a variable: [?m spine = source elims]. *)
let eliminated_variable st projection same level meta spine source elims value =
  (match elims with
  | Term.EApp _ :: _ ->
      (* [?F Γ (?x Γ)] shares Γ for pruning rigid arguments on
         the right. Assignment still needs the original spine. *)
      (match spine with
      | Term.EApp arg :: rest
        when Rename.full_context (level - 1) rest && applied_receiver st elims
        -> (
          match Eval.force st (Eval.force_operand st arg) with
          | Term.VFlex (other, args)
            when other <> meta
                 && Rename.full_context (level - 1)
                      (Eval.observed_spine st args) ->
              Metavariables.restrict_datatype_arguments ~projection
                ~shared_scope:true st level meta rest value
          | _ -> false)
      | _ -> false)
      || Unify_projected_calls.mapped_fields same st level meta spine source
           elims
      || Metavariables.restrict_datatype_arguments ~projection st level meta
           spine value
  | _ -> false)
  || (match Rename.sibling_field ~projection st meta level spine value with
     | Some { arity; body } -> Metavariables.install st meta arity body
     | None -> false)
  || UnusedFields.prune_field st projection level meta spine source value
  ||
  match elims with
  | [ Term.EProj (field, id) ] ->
      UnusedFields.project_input st projection meta spine source field id
  | _ -> false

(* The newest argument of [?m] can determine the solution by its shape. *)
let newest_argument st projection level meta spine argument rest value =
  let argument = Eval.force_operand st argument in
  match (Eval.force st argument, value) with
  | Term.VRigid (source, [ Term.EProj _ ]), Term.VDef (id, [ _; _; _; _ ])
    when id = st.faces.path ->
      UnusedFields.prune_field st projection level meta spine source value
  (* A single-field eta projection can supply its whole record. *)
  | ( (Term.VRigid (source, [ Term.EProj (0, id) ]) as field),
      Term.VRigid (variable, []) )
    when source = variable -> (
      match projection id with
      | Some (data, 0) when Term.eta_record st data ->
          let info = Term.datatype_info st data in
          info.Term.defined
          && Array.length info.projections = 1
          && info.projections.(0) = id
          && (not (Term.irrelevant_field info 0))
          && Metavariables.assign st level meta spine
               (Term.VCon
                  (info.constructors.(0), [ { Term.operand_raw = field } ]))
      | _ -> false)
  | Term.VCon (constructor, fields), result
    when match result with
         | Term.VRigid (_, []) -> true
         | Term.VDef (data, []) when data = Term.level_zero -> true
         | Term.VDef (data, _) when data <> Term.erased -> (
             match (Term.global st data).Term.definition with
             | Term.Datatype _ -> true
             | _ -> false)
         | _ -> false ->
      independent st projection level meta value ~extra:1 constructor fields
        rest
  | Term.VRigid (last, []), Term.VRigid (source, []) when last <> source -> (
      match rest with
      | Term.EApp record :: args -> (
          let record = Eval.force_operand st record in
          match Eval.force st record with
          | Term.VCon (constructor, (_ :: _ as fields)) ->
              independent st projection level meta value ~extra:2 constructor
                fields args
          | _ -> false)
      | _ -> false)
  | Term.VRigid (source, [ Term.EProj (field, _) ]), Term.VPi _
    when field < 4096
         && List.exists
              (function
                | Term.EApp { Term.operand_raw = Term.VRigid (whole, []) } ->
                    whole = source
                | _ -> false)
              rest -> (
      (* Prefer the explicit field argument when the result can be
         renamed without referring to the whole record. *)
      match Rename.invert st rest with
      | None -> false
      | Some (arity, map) ->
          let map =
            stack_
              ((Rename.projected_key source field, arity)
              :: without [ source ] map)
          in
          Metavariables.install st meta (arity + 1)
            (Rename.rename st meta (arity + 1) level map value))
  | _ -> false

(* Try each shape of [?meta spine = value] that ordinary solving leaves. *)
let candidate st projection same level meta spine value =
  if st.Term.metas.(meta).Term.kept || st.metas.(meta).Term.frozen then false
  else
    let spine = Eval.observed_spine st spine in
    let value = Eval.observed st value in
    match (spine, value) with
    | ( Term.EProj (0, first) :: args,
        (Term.VRigid (_, ([] | [ Term.EProj (0, _) ])) as x) ) ->
        PairSolutions.complete_pair st projection level meta args first x
    | _
      when PairSolutions.reconstruct_pair st projection level meta spine value
             spine ->
        true
    (* Let the enclosing application settle before using local equations. *)
    | ( _,
        ( Term.VLevel (_, [])
        | Term.VDef _ | Term.VCon _ | Term.VBlocked _
        | Term.VRigid
            (_, ([] | [ Term.EProj _ ] | [ Term.EProj _; Term.EApp _ ])) ) )
      when (match value with
           | Term.VBlocked (id, _, reason) ->
               reason = Term.rigid
               || id >= 0
                  && reason = Term.undefined id
                  && Unify_rigid_support.sealed_blocker st id reason
           | _ -> true)
           &&
           match
             Rename.refined_solution ~fixed:true st meta level spine value
           with
           | Some { arity; body } -> Metavariables.install st meta arity body
           | None -> false ->
        true
    | _, Term.VCon (wrapper, [ arg ])
      when match
             Unify_rigid_pairs.nested_pair projection st level spine wrapper arg
           with
           | Some expanded -> Metavariables.assign st level meta spine expanded
           | None -> false ->
        true
    | ( Term.EApp
          { Term.operand_raw = Term.VCon (constructor, [ second; first ]) }
        :: _,
        Term.VRigid (source, []) )
      when let second = Eval.force_operand st second in
           let first = Eval.force_operand st first in
           PairSolutions.unpack_pair st projection level meta spine source
             constructor first second ->
        true
    | ( Term.EApp arg :: rest,
        ( Term.VDef _ | Term.VCon _ | Term.VBlocked _ | Term.VRigid _
        | Term.VPi _ ) )
      when let arg = Eval.force_operand st arg in
           UnusedFields.prune_nested st projection level meta arg rest value ->
        true
    | _, Term.VBlocked (_, _, blocker) when blocker = Term.rigid ->
        PairSolutions.projected_call st projection same level meta spine value
    | _, Term.VRigid (source, (_ :: _ as elims)) ->
        eliminated_variable st projection same level meta spine source elims
          value
    (* Ordinary solving already follows rigid type constructors, but
       only this retry knows which of their arguments are applications
       of a record projection under a sum or function type. *)
    | _, (Term.VDef (_, _ :: _) | Term.VPi _)
      when Metavariables.restrict_datatype_arguments ~projection st level meta
             spine value ->
        true
    | ( Term.EApp argument :: rest,
        (Term.VDef _ | Term.VPi _ | Term.VRigid (_, [])) ) ->
        newest_argument st projection level meta spine argument rest value
    | _ -> false

(* Once the ordinary equations have settled, try the remaining family
   equations by intersecting variable spines or inverting an eta record. *)
let try_stuck_family ~same ?(projection = fun _ -> None) st =
  let rec search = function
    | [] -> false
    | equation :: rest when Metavariables.waits_on_guard st equation ->
        Term.tick st;
        search rest
    | equation :: rest ->
        Term.tick st;
        let depth = st.depth in
        let solved =
          try
            match
              (Eval.force st equation.Term.left, Eval.force st equation.right)
            with
            | Term.VFlex (meta, left), Term.VFlex (other, right)
              when meta = other ->
                Unify_intersection.intersect st equation.level meta left right
            | Term.VFlex (meta, spine), value | value, Term.VFlex (meta, spine)
              ->
                candidate st projection same equation.level meta spine value
            | _ -> false
          with Exit | Term.Mismatch ->
            st.depth <- depth;
            false
        in
        solved || search rest
  in
  search st.Term.postponed
