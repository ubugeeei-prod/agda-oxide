(* A flexible domain can suspend comparison of the whole function
   type. Its result can already exclude an arrow when the other
   side is a bare parameter. Inspect only the first codomain. *)
let result_conflict st (q : Term.postponed) =
  match (Eval.force st q.left, Eval.force st q.right) with
  | Term.VPi (_, _, x), Term.VPi (_, _, y) -> (
      let body b =
        Eval.force st (Eval.instantiate st b (Term.VRigid (q.level, [])))
      in
      match (body x, body y) with
      | Term.VPi _, Term.VRigid (_, []) | Term.VRigid (_, []), Term.VPi _ ->
          true
      | Term.VPi _, Term.VFlex (id, []) | Term.VFlex (id, []), Term.VPi _ ->
          Term.meta_frozen st id
      | _ -> false)
  | _ -> false

let awake (e : Session.state) blockers equation =
  match List.assq_opt equation blockers with
  | Some metas when List.exists (Term.meta_solved e.core) metas ->
      if
        (not equation.Term.guarded)
        && e.core.operand_capture = None
        && Options.cubical e.options <> `None
        && (not (Eval.rewriting_active e.core))
        && result_conflict e.core equation
      then raise Term.Mismatch;
      true
  | _ -> false

type blocked = {
  equations : (Term.postponed * int list) list;
  constructors : (int * Session.constructor_obligation) list;
}

let direct_overload (obligation : Session.constructor_obligation) =
  List.compare_length_with obligation.constructor_candidates 1 > 0
  &&
  match obligation.constructor_operands with
  | Session.Bare_constructor _
  | Session.Written_constructor { head = Session.Direct_constructor _; _ } ->
      true
  | _ -> false

let can_compare_constructor_heads e =
  e.Session.core.operand_capture = None && not (Eval.rewriting_active e.core)

(* An overloaded constructor waits for the head of its expected type.
   A trial that fixes that head to a different datatype cannot satisfy it.
   Inspect the head without checking operands or recording a selection. *)
let constructor_blockers e =
  if not (can_compare_constructor_heads e) then []
  else
    List.filter_map
      (fun (obligation : Session.constructor_obligation) ->
        Term.tick e.core;
        if direct_overload obligation then
          match Metas.constructor_target e obligation with
          | Term.VFlex (meta, _) -> Some (meta, obligation)
          | _ -> None
        else None)
      e.constructor_obligations

let blockers e =
  {
    equations = Instances_witness.equation_blockers ~waking:true e.Session.core;
    constructors = constructor_blockers e;
  }

(* A failed candidate or one that only solves its own fresh parameters
   cannot wake an earlier equation. Discover dependencies only on the first
   assignment to an older meta, after rolling back to the original state.
   Keep eager readback when forcing can record operands or apply rewrites. *)
exception Need_blockers

let pending_blockers e =
  let needs_constructors () =
    e.Session.constructor_obligations <> []
    && can_compare_constructor_heads e
    && List.exists
         (fun obligation ->
           Term.tick e.core;
           direct_overload obligation)
         e.constructor_obligations
  in
  if Term.postponed e.Session.core = [] && not (needs_constructors ()) then
    ref (Some { equations = []; constructors = [] })
  else if e.core.operand_capture <> None || Eval.rewriting_active e.core then
    ref (Some (blockers e))
  else ref None
