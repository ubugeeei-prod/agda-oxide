(* Families that cannot be constant, since a rigid index mentions their
   argument. *)

(* A trial parameter outside a family cannot contain its fresh index.
   Follow relevant type arguments of rigid datatypes, including a
   function type stored as a parameter. An erased index still affects
   conversion. Leave projections, computations and eta indices open. *)
let closed_index st id =
  id >= 0
  &&
  match Term.global st id with
  | {
   definition = Term.Datatype { defined = true; record = false; _ };
   type_ = Term.Sort (Term.Universe _);
   _;
  } ->
      true
  | _ -> false

let rec is_indexed_family st n = function
  | Term.Pi (_, _, body) when n > 0 ->
      Term.tick st;
      is_indexed_family st (n - 1) body
  | Term.Pi (binder, Term.Def domain, Term.Sort (Term.Universe _)) ->
      (not (binder.irrelevant || binder.erased)) && closed_index st domain
  | _ -> false

(* In (x : A .carrier) → F x .carrier the projected result still
   depends on x. Require a relevant function on an abstract type
   and a genuine projection into a universe. *)
let projected_index (e : Session.state) (ctx : Context.t) ~depth family arg proj
    =
  let st = e.core in
  family >= 0 && family < ctx.level
  && (not (Eval.rewriting_active st))
  &&
  match
    (Eval.force st (Context.slot_type ctx family), Eval.force_operand st arg)
  with
  | Term.VPi (binder, domain, _), Term.VRigid (i, [])
    when i >= ctx.level && i < depth && not (binder.irrelevant || binder.erased)
    -> (
      (match Eval.force st domain with
      | Term.VRigid (v, [ Term.EProj _ ]) -> v >= 0 && v < ctx.level
      | _ -> false)
      &&
      match
        Session.spine_type e
          (Context.slot_type ctx family)
          (Term.VRigid (family, []))
          [ Term.EApp arg; proj ]
      with
      | Some (Term.VSort (Term.VUniverse _)) -> true
      | _ -> false)
  | _ -> false

(* A search below the binders from the level of [ctx] to [depth]. *)
type search = {
  e : Session.state;
  ctx : Context.t;
  depth : int;
  mutable fuel : int;
}

let spend search =
  search.fuel <- search.fuel - 1;
  Term.tick search.e.core;
  search.fuel >= 0

let is_bound { ctx; depth; _ } slot = slot >= ctx.level && slot < depth

let is_bound_variable search value =
  match Eval.force search.e.core value with
  | Term.VRigid (slot, []) -> is_bound search slot
  | _ -> false

(* A path in an abstract type cannot lose an applied function
   variable by record eta. The escaping head is itself the index. *)
let is_applied_variable search value =
  match Eval.force search.e.core value with
  | Term.VRigid (slot, [ Term.EApp _ ]) -> is_bound search slot
  | _ -> false

(* A rigid call on a closed data index remains stuck under the
   binder. Only inspect relevant, nondependent arguments. *)
let rec is_stuck_on_variable search value =
  let core = search.e.core in
  spend search
  &&
  match Eval.force core value with
  | Term.VBlocked (id, spine, blocker)
    when id >= 0 && blocker = Term.rigid
         && List.compare_length_with spine 8 <= 0 ->
      let rec any_argument type_ spine =
        match (type_, spine) with
        | Term.Pi (b, Term.Def data, rest), Term.EApp argument :: more
          when closed_index core data && not (b.irrelevant || b.erased) ->
            is_stuck_on_variable search (Eval.force_operand core argument)
            || any_argument rest more
        | _ -> false
      in
      any_argument (Term.global core id).type_ (List.rev spine)
  | value -> is_bound_variable search value

(* Whether an endpoint of a path type is such an index. *)
let is_path_index search level value =
  let e = search.e in
  match Session.path_type e value with
  | None -> false
  | Some (_, family, x, y) -> (
      match Eval.force e.core family with
      | Term.VLam (_, closure) -> (
          match
            Eval.force e.core
              (Eval.instantiate e.core closure (Term.VRigid (level, [])))
          with
          | Term.VRigid (slot, []) when slot >= 0 && slot < search.ctx.level ->
              is_applied_variable search x || is_applied_variable search y
          | Term.VDef (id, []) when closed_index e.core id ->
              is_stuck_on_variable search x || is_stuck_on_variable search y
          | _ -> false)
      | _ -> false)

(* The arguments of a spine, first one first. *)
let rec arguments_in_order search arguments = function
  | [] -> Some arguments
  | Term.EApp argument :: rest when search.fuel > 0 ->
      Term.tick search.e.core;
      search.fuel <- search.fuel - 1;
      arguments_in_order search (argument :: arguments) rest
  | _ -> None

let rec contains search level value =
  let e = search.e in
  let core = e.core in
  spend search
  &&
  match Eval.force core value with
  | Term.VPi (_, domain, body) ->
      contains search level domain
      || contains search (level + 1)
           (Eval.instantiate core body (Term.VRigid (level, [])))
  | Term.VRigid (family, [ (Term.EProj _ as projection); Term.EApp argument ])
    ->
      projected_index e search.ctx ~depth:search.depth family argument
        projection
  | Term.VDef _ when is_path_index search level value -> true
  | Term.VDef (id, spine) when id >= 0 -> (
      match Session.datatype_of e id with
      | Some { defined = true; _ } -> (
          match arguments_in_order search [] spine with
          | Some arguments ->
              any_index search level (Term.global core id).type_ arguments
          | None -> false)
      | _ -> false)
  | _ -> false

and any_index search level type_ arguments =
  let core = search.e.core in
  match (type_, arguments) with
  | Term.Pi (binder, domain, body), argument :: rest ->
      Term.tick core;
      ((not binder.irrelevant)
      &&
      match domain with
      | Term.Def id when closed_index core id ->
          is_bound_variable search (Eval.force_operand core argument)
      | Term.Sort (Term.Universe _) ->
          contains search level (Eval.force_operand core argument)
      | _ -> false)
      || any_index search level body rest
  | _ -> false

let rigid_index e ctx ~depth value =
  contains { e; ctx; depth; fuel = 64 } depth value
