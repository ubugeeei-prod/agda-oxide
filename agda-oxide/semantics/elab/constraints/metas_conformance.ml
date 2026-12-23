(* Only specialize a known carrier. A family whose sort or head is
   still being inferred needs the general body before restriction. *)
let rigid_carrier core closure =
  let body = Eval.instantiate core closure (Term.VDef (Term.erased, [])) in
  match Eval.force core body with
  | Term.VDef _ | Term.VRigid _ -> true
  | _ -> false

(* An inferred path lambda can fix omitted endpoints, even when its
   original equation only exposed a face of the surrounding square. *)
let conform_path e ctx token solution expected =
  match Session.path_type e expected with
  | None -> false
  | Some (_, _, left, right) ->
      let ends = e.core.faces.endpoints in
      ends.zero >= 0 && ends.one >= 0
      &&
      let check point endpoint =
        Session.unify e ctx token
          (Eval.apply e.core solution (Term.VDef (point, [])))
          endpoint
      in
      check ends.zero left;
      check ends.one right;
      true

(* Agda never compares a solution's type. A stuck one could fix an
   open type at a non-pattern instance, such as ?n i0. Wait. *)
let is_stuck_instance core inferred expected =
  match (Eval.force core expected, Eval.force core inferred) with
  | Term.VFlex (meta, _), Term.VBlocked (_, _, blocker) ->
      blocker <> Term.rigid && not (Term.meta_solved core meta)
  | _ -> false

let equate_inferred ~owner ~unused_domain_sort e ctx token inferred expected =
  let cumulative = Options.cumulativity e.Session.options in
  match (inferred, expected) with
  | Term.VSort (Term.VUniverse actual), Term.VSort (Term.VUniverse target)
    when owner >= 0 && e.core.postponed <> [] && not cumulative ->
      Metas_universes.infer e.core ctx.Context.level actual target;
      Session.unify e ctx token inferred expected
  (* Only an omitted domain in a discarded signature sort owns
     this fresh level. A Setω solution has no finite level to
     infer. Close the unused placeholder without equating the
     domain's actual sort with a finite universe. *)
  | ( Term.VSort (Term.VOmega _),
      Term.VSort (Term.VUniverse (Term.VFlex (meta, _) as level)) )
    when unused_domain_sort && not (Term.meta_solved e.core meta) ->
      Session.unify e ctx token level Term.zero_level
  | _ ->
      if not (Sizes.size_sort e ctx inferred expected) then
        if cumulative then Sizes.subtype e ctx token inferred expected
        else Session.unify e ctx token inferred expected

(* Make the type of a solution agree with the type its position demands.
   A solution that is a function has no type to read off, but against a
   function type its body can be examined under the bound variable: that is
   how [λ x → B x] tells the level of [B]. [false] when nothing could be
   read. [owner] is the metavariable of the position, or -1. *)
let rec conform ?(owner = -1) ?(unused_domain_sort = false) e ctx token solution
    expected =
  match Eval.force e.Session.core solution with
  | Term.VLam _ as solution -> (
      match Eval.force e.core expected with
      | Term.VPi (binder, domain, closure) -> (
          match partial_face e binder domain closure with
          | Some face -> conform_on_face e ctx token solution closure face
          | None ->
              let variable = Term.VRigid (ctx.Context.level, []) in
              conform ~owner e
                (Session.bind e ctx "" binder domain)
                token
                (Eval.apply e.core solution variable)
                (Eval.instantiate e.core closure variable))
      | expected -> conform_path e ctx token solution expected)
  | Term.VFlex (found, _) as value
    when Metas_checks.solve_pruned_body e ctx owner found value expected ->
      true
  | _ when Option.is_some (Sizes.size_type e expected) ->
      (* A size has a size type; the bound of [Size< u] is a size
         constraint ([Sizes.bounded_meta]). *)
      true
  | solution -> (
      match Session.type_of e ctx solution with
      | Some inferred when is_stuck_instance e.core inferred expected -> false
      | Some inferred ->
          equate_inferred ~owner ~unused_domain_sort e ctx token inferred
            expected;
          true
      | None -> false)

(* The face of a partial element's type [.(IsOne φ) → A]. *)
and partial_face e binder domain closure =
  if binder.Term.irrelevant && e.core.faces.is_one >= 0 then
    match Unify.is_one_type e.core domain with
    | Some _ as face when rigid_carrier e.core closure -> face
    | _ -> None
  else None

(* A solution taken from a subtype can be well typed only where
   its face holds. Specialize both the body and its expected
   type, just as conversion specializes partial elements. *)
and conform_on_face e ctx token solution closure face =
  let core = e.core in
  let proof = Term.VDef (Term.erased, []) in
  let endpoints = core.faces.endpoints in
  let restrict ctx (slot, positive) =
    let point = if positive then endpoints.Term.one else endpoints.zero in
    Session.refine e ctx ~flexible:slot slot (Term.VDef (point, []))
  in
  let conforms map =
    let restricted = List.fold_left restrict ctx map in
    conform e restricted token
      (Session.refresh e restricted (Eval.apply core solution proof))
      (Session.refresh e restricted (Eval.instantiate core closure proof))
  in
  List.fold_left
    (fun checked map -> conforms map && checked)
    true
    (Option.value ~default:[ [] ] (Unify.face_maps core face))
