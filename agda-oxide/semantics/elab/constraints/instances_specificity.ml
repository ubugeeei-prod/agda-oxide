let hidden, overlapping, overlappable, incoherent =
  Instances_candidates.(hidden, overlapping, overlappable, incoherent)

(* [specific] is strictly more specific than [general] when, with the hidden
   variables of [specific] fixed, [general] can be instantiated to it. *)
let specialises e ctx (specific : Instances_candidates.instance_candidate)
    general =
  let rec peel ctx type_ =
    Term.tick e.Session.core;
    match Eval.force e.core type_ with
    | Term.VPi (binder, domain, closure) when hidden binder ->
        peel
          (Session.bind e ctx binder.Term.name binder domain)
          (Eval.instantiate e.core closure
             (Term.VRigid (ctx.Context.level, [])))
    | type_ -> (ctx, type_)
  in
  let inner, target = peel ctx specific.candidate_type in
  Instances_trials.fits e inner general target <> Unify.Different

let overlaps e ctx newer older =
  (overlapping newer || overlappable older)
  && specialises e ctx newer older
  && not (specialises e ctx older newer)

(* The insertion of Agda's [resolveInstanceOverlap] for any overlap
   relation: drop every candidate that a strictly more specific one
   overlaps, keeping overlapping candidates that lost as guards against
   later ones. [OverlapInsertion.resolve] in instances.agda transcribes it,
   and instances_test.ml compares the two on every small relation. *)
let insert_overlapping ~overlaps ~overlapping ~tick candidates =
  let rec insert_new (survivors, guards) newer = function
    | [] -> ([ newer ], guards)
    | older :: olds as old_items ->
        if overlaps newer older then
          let items, guards = insert_new (survivors, guards) newer olds in
          if (not (overlapping newer)) && overlapping older then (items, guards)
          else (items, older :: guards)
        else if overlaps older newer then
          if overlapping older || not (overlapping newer) then
            (old_items, guards)
          else
            ( List.filter (fun item -> not (overlaps newer item)) old_items,
              newer :: guards )
        else
          let items, guards = insert_new (survivors, guards) newer olds in
          (older :: items, guards)
  in
  let insert newer (survivors, guards) =
    tick ();
    if List.exists (fun guard -> overlaps guard newer) guards then
      (survivors, guards)
    else insert_new (survivors, guards) newer survivors
  in
  fst (List.fold_right insert candidates ([], []))

(* Agda's [resolveInstanceOverlap]. Incoherent candidates sink below the
   coherent survivors. *)
let resolve_overlap e ctx ~settled candidates =
  let module Candidates = Instances_candidates in
  match candidates with
  | first :: rest when List.for_all incoherent candidates ->
      (* Agda enumerates global names by their module-local identifiers.
         Preserve local evidence and the existing order on ties. *)
      let earlier (a : Candidates.instance_candidate)
          (b : Candidates.instance_candidate) =
        Term.tick e.Session.core;
        match
          ( a.candidate_global,
            b.candidate_global,
            a.candidate_overlap,
            b.candidate_overlap )
        with
        | ( Some _,
            Some _,
            Some (Session.Incoherent i),
            Some (Session.Incoherent j) )
          when j < i ->
            b
        | _ -> a
      in
      [ List.fold_left earlier first rest ]
  | first :: _
    when List.for_all
           (fun (c : Candidates.instance_candidate) ->
             c.candidate_overlap = Some Session.Field_overlap)
           candidates ->
      [ first ]
  | _
    when List.for_all
           (fun (c : Candidates.instance_candidate) ->
             c.candidate_overlap = None)
           candidates
         || not settled ->
      candidates
  | _ ->
      let survivors =
        insert_overlapping ~overlaps:(overlaps e ctx) ~overlapping
          ~tick:(fun () -> Term.tick e.Session.core)
          candidates
      in
      let global (c : Candidates.instance_candidate) =
        c.candidate_global <> None
      in
      let sunk, coherent = List.partition incoherent survivors in
      if List.for_all global sunk then
        match coherent with [ c ] -> [ c ] | _ -> coherent @ sunk
      else survivors
