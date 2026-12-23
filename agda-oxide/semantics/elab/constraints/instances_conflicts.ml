let index_variable st = function
  | Term.EApp arg -> (
      Term.tick st;
      match Eval.force st (Eval.force_operand st arg) with
      | Term.VRigid (v, []) -> Some v
      | _ -> None)
  | Term.EProj _ -> None

let is_outer st level elim =
  match index_variable st elim with
  | Some variable -> variable >= 0 && variable < level
  | None -> false

let is_defined_datatype e id =
  match Session.datatype_of e id with
  | Some { defined = true; _ } -> true
  | _ -> false

let rec same_outer st level xs ys =
  match (xs, ys) with
  | [], [] -> true
  | x :: xs, y :: ys -> (
      match (index_variable st x, index_variable st y) with
      | Some a, Some b when a = b && a >= 0 && a < level ->
          same_outer st level xs ys
      | _ -> false)
  | _ -> false

(* Whether a value cannot have the head [datatype], or a local head when
   there is none. *)
let clashes e level datatype value =
  match (datatype, value) with
  | Some _, Term.VRigid (variable, _) -> variable >= 0 && variable < level
  | Some data, Term.VDef (id, _) when id >= 0 && id <> data -> (
      match (Term.global e.Session.core id).definition with
      | Term.Datatype { defined = true; _ } | Term.Axiom -> true
      | _ -> false)
  | None, Term.VDef (id, _) when id >= 0 -> is_defined_datatype e id
  | _ -> false

(* Remove the arguments that are the fresh variables below [depth]. *)
let rec without_fresh st level depth spine =
  if depth > level then
    match spine with
    | index :: rest when index_variable st index = Some (depth - 1) ->
        without_fresh st level (depth - 1) rest
    | _ -> None
  else Some spine

(* Whether [older] applies the family to [outer] and then to one index per
   binder between [level] and [depth]. *)
let rec is_older_application st level ~local_head depth outer older =
  if depth = level then same_outer st level outer older
  else
    match older with
    | (Term.EApp _ as index) :: older ->
        ((not local_head) || is_outer st level index)
        && is_older_application st level ~local_head (depth - 1) outer older
    | _ -> false

(* A rigid head at fresh indices fixes the same head at older
   applications of the family with identical outer variables. A local
   head can reduce after substitution, so require a variable index. *)
let reject_incompatible_family e level depth before meta args ~datatype =
  let st = e.Session.core in
  let local_head = Option.is_none datatype in
  let check outer left right =
    match Eval.force st left with
    | Term.VFlex (id, older)
      when id = meta
           && clashes e level datatype (Eval.force st right)
           && is_older_application st level ~local_head depth outer older ->
        raise Term.Mismatch
    | _ -> ()
  in
  let check_equation outer (equation : Term.postponed) =
    Term.tick st;
    if
      (equation.level = level
      || ((not local_head) && equation.level = level + 1))
      && not equation.guarded
    then (
      check outer equation.left equation.right;
      check outer equation.right equation.left)
  in
  Option.iter
    (fun outer -> List.iter (check_equation outer) before)
    (without_fresh st level depth args)

let is_universe st value =
  match Eval.force st value with
  | Term.VSort (Term.VUniverse _) -> true
  | _ -> false

(* An outer variable that is a type, or the interval. *)
let is_abstract_type e ctx value =
  let st = e.Session.core in
  match Eval.force st value with
  | Term.VRigid (id, []) when id >= 0 && id < ctx.Context.level ->
      is_universe st (Context.slot_type ctx id)
  | Term.VDef (id, []) when id >= 0 && Options.cubical e.options <> `None -> (
      match (Term.global st id).definition with
      | Term.Primitive Term.Interval_type -> true
      | _ -> false)
  | _ -> false

(* Whether an outer family is applied to a fresh index that it uses. *)
let depends_on_index e ctx depth family argument =
  let st = e.Session.core in
  match index_variable st argument with
  | Some variable when variable >= ctx.Context.level && variable < depth -> (
      match Eval.force st (Context.slot_type ctx family) with
      | Term.VPi (binder, domain, body) ->
          (not (binder.erased || binder.irrelevant))
          && is_abstract_type e ctx domain
          && is_universe st
               (Eval.instantiate st body (Term.VRigid (variable, [])))
      | _ -> false)
  | _ -> false

(* An outer parameter cannot depend on a fresh index, even under
   further binders. Check relevant datatype arguments and abstract
   families over abstract types or the interval. Record eta and
   reducible families may still make the two sides agree. *)
let reject_escaping_side e ctx first before depth left right =
  let st = e.Session.core in
  let level = ctx.Context.level in
  let outer elim =
    match index_variable st elim with
    | Some variable -> variable < level
    | None -> false
  in
  let observable = st.operand_capture = None in
  match (Eval.force st left, Eval.force st right) with
  | Term.VFlex (meta, args), Term.VRigid (family, [ argument ])
    when meta >= first && family >= 0 && family < level && observable
         && List.for_all outer args
         && depends_on_index e ctx depth family argument ->
      raise Term.Mismatch
  | Term.VFlex (meta, args), Term.VDef (id, _)
    when meta < first && depth <= level + 2 && before <> [] && observable ->
      if (id >= 0 && id = st.faces.path) || is_defined_datatype e id then
        reject_incompatible_family e level depth before meta args
          ~datatype:(Some id)
  | Term.VFlex (meta, args), Term.VRigid (variable, _)
    when meta < first && variable >= 0 && variable < level
         && depth = level + 1
         && before <> [] && observable ->
      reject_incompatible_family e level depth before meta args ~datatype:None
  | ( Term.VFlex (meta, args),
      ((Term.VDef _ | Term.VPi _ | Term.VRigid _) as data) )
    when meta >= first && observable && List.for_all outer args
         && Options.cubical e.options <> `None
         && Instances_rigid_indices.rigid_index e ctx ~depth data ->
      raise Term.Mismatch
  | Term.VFlex (meta, args), Term.VDef (id, Term.EApp last :: rest)
    when meta >= first && List.for_all outer args -> (
      match Eval.force st (Eval.force_operand st last) with
      | Term.VRigid (variable, [])
        when variable >= level && is_defined_datatype e id
             && Instances_rigid_indices.is_indexed_family st (List.length rest)
                  (Term.global st id).type_ ->
          raise Term.Mismatch
      | _ -> ())
  | _ -> ()

let reject_escaping_index e ctx first before =
  let st = e.Session.core in
  let check = reject_escaping_side e ctx first before in
  let rec inspect equations =
    if equations != before then
      match equations with
      | [] -> ()
      | (equation : Term.postponed) :: rest ->
          Term.tick st;
          if equation.level > ctx.Context.level && not equation.guarded then (
            check equation.level equation.left equation.right;
            check equation.level equation.right equation.left);
          inspect rest
  in
  if not (Eval.rewriting_active st) then inspect st.postponed

(* The head of a registered argument. *)
let argument_head st argument =
  let value =
    match argument.Term.operand_raw with
    | Term.VDef (id, [ Term.EApp inner ]) when id = Term.erased ->
        inner.operand_raw
    | value -> value
  in
  match value with
  | Term.VFlex (id, _) when Term.meta_solved st id -> Eval.force st value
  | _ -> value

let is_visible_datatype st id =
  let entry = Term.global st id in
  (not entry.sealed)
  &&
  match entry.definition with
  | Term.Datatype { defined = true; _ } -> true
  | _ -> false

(* Whether the parameter after the arguments [rest] is a type. *)
let rec next_is_type st type_ rest =
  Term.tick st;
  match (type_, rest) with
  | Term.Pi (_, Term.Sort _, _), [] -> true
  | Term.Pi (_, _, body), Term.EApp _ :: rest -> next_is_type st body rest
  | _ -> false

(* [splitTermKey] can recognize the head of a local in the goal
   even under projections. On the candidate side use only bare
   locals. An instance parameter remains flexible in the trial. *)
let incompatible_keys st candidate goal =
  match (argument_head st candidate, argument_head st goal) with
  | Term.VSort _, (Term.VPi _ | Term.VRigid _)
  | (Term.VPi _ | Term.VRigid (_, [])), Term.VSort _
  | Term.VPi _, Term.VRigid _
  | Term.VRigid (_, []), Term.VPi _ ->
      true
  | (Term.VSort _ | Term.VPi _), Term.VDef (id, _)
  | Term.VDef (id, _), (Term.VSort _ | Term.VPi _) ->
      is_visible_datatype st id
  | Term.VPi (a, _, _), Term.VPi (b, _, _) -> a.visibility <> b.visibility
  | _ -> false

(* Agda's instance discrimination tree gives sorts and function
   spaces distinct rigid keys. Consult those keys before retrying
   every argument of an incompatible class telescope. Registered
   candidates retain the value of an irrelevant argument under the
   erasure wrapper, even though conversion skips it. *)
let carrier_conflict st candidate goal =
  let rec conflict id left right =
    match (left, right) with
    | Term.EApp a :: xs, Term.EApp b :: ys ->
        Term.tick st;
        if incompatible_keys st a b then
          is_visible_datatype st id
          && next_is_type st (Term.global st id).type_ xs
        else conflict id xs ys
    | _ -> false
  in
  match (candidate, goal) with
  | Term.VDef (id, xs), Term.VDef (other, ys) when id = other ->
      conflict id xs ys
  | _ -> false
