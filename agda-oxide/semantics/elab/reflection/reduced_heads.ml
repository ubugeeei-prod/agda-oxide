(* The term that [reduce] gives back, in weak head normal form. *)

module Queries = Reflection_queries
module Checks = Reflection_checks

let is_field e term =
  match Term.spine_view [] term with
  | Term.Def id, _ | Term.Proj (_, _, id), _ ->
      Session.Ids.mem e.Session.session.fields id
  | _ -> false

(* Whether evaluation leaves nothing of a value's syntax to lose. *)
let atom core (ctx : Session.ctx) = function
  | Term.VLit (Term.Nat _) | Term.VCon (_, []) -> true
  | Term.VRigid (slot, []) when slot >= 0 && slot < ctx.level ->
      Quotation.variable_slot core ctx.level ctx.env (ctx.level - 1 - slot)
  | _ -> false

(* An argument made of atoms: a nullary definition, a family that is constant
   at one, or a definition applied to such arguments once. *)
let rec simple ?(nested = false) core (ctx : Session.ctx) = function
  | Term.EProj _ -> false
  | Term.EApp argument -> (
      Term.tick core;
      match Eval.force_operand core argument with
      | Term.VLevel (_, []) | Term.VDef (_, []) -> true
      | Term.VDef (id, arguments) when id >= 0 && not nested ->
          List.for_all (simple ~nested:true core ctx) arguments
      | Term.VLam (_, family) when not nested -> (
          match Eval.instantiate core family (Term.VRigid (ctx.level, [])) with
          | Term.VDef (id, []) -> id >= 0
          | _ -> false)
      | value -> atom core ctx value)

let reflected (r : Tc_run.t) ctx term type_ =
  Option.map (Session.eval r.e ctx)
    (Quotation.reflect_tc_term r.e ctx r.kit term type_)

let solved_hole (r : Tc_run.t) term =
  match Term.spine_view [] term with
  | Term.Meta id, _ ->
      Session.Generated.mem id !(r.holes) && Term.meta_solved r.e.core id
  | _ -> false

(* A solved hole with a nullary constructor has no argument syntax
   left for weak head reduction to preserve. *)
let nullary_constructor (r : Tc_run.t) ctx value type_ =
  let core = r.e.core in
  match Eval.force core value with
  | Term.VCon (id, []) -> (
      match (Term.global core id).definition with
      | Term.Constructor info when info.fields = 0 ->
          reflected r ctx (Term.Con id) type_
      | _ -> None)
  | _ -> None

(* A proper projection can reduce to a literal, a bound variable, or a
   path proof applied to atoms. In those cases weak head reduction also
   determines the syntax of each argument without normalising a redex. *)
let projected_atom (r : Tc_run.t) (ctx : Session.ctx) value type_ =
  let e = r.e in
  let core = e.core in
  let head = Eval.force core value in
  let ready =
    match head with
    | Term.VDef (id, spine) when id >= 0 ->
        Option.is_some (Session.path_type e (Lazy.force type_))
        && List.for_all (simple core ctx) spine
    | value -> atom core ctx value
  in
  if ready then reflected r ctx (Eval.quote core ctx.level head) type_ else None

let applied (r : Tc_run.t) ctx id arguments =
  let e = r.e in
  let shown =
    Reflected_clauses.opaque_arguments r ctx (Term.global e.core id).type_value
      arguments
  in
  Session.eval e ctx
    (Quotation.construct r.kit.def
       [
         Term.Lit (Term.Name (Term.Defined_name id)); Quotation.list r.kit shown;
       ])

let path (r : Tc_run.t) ctx value =
  Option.map
    (fun (level, family, left, right) ->
      let pathp = Reflection_values.need r.e r.token "PATHP" in
      applied r ctx pathp [ level; family; left; right ])
    (Session.path_type r.e value)

(* A path keeps the endpoints that its checked term wrote. *)
let written_path (r : Tc_run.t) (ctx : Session.ctx) checked value type_ =
  match checked with
  | Some term
    when Tc_run.unrestricted r && Option.is_some (Session.path_type r.e value)
    -> (
      let term = Unify.instantiate_solved r.e.core ctx.level term in
      match Reflected_terms.restricted_path r ctx term type_ with
      | Some _ as head -> head
      | None -> path r ctx value)
  | _ -> path r ctx value

(* A fully applied datatype is already in weak head form.
   Preserve its checked arguments when the input is explicit. *)
let datatype (r : Tc_run.t) (ctx : Session.ctx) checked id spine type_ =
  let e = r.e in
  let saturated (info : Term.datatype) =
    info.defined
    && List.compare_length_with spine (info.parameters + info.indices) = 0
    && List.for_all (function Term.EApp _ -> true | _ -> false) spine
    && Term.rewrite_rules_for e.core id = []
  in
  let written term =
    match Term.spine_view [] term with
    | Term.Def head, arguments
      when head = id
           && List.compare_lengths arguments spine = 0
           && Option.is_some
                (Quotation.member_arguments e ctx r.kit id arguments) ->
        Quotation.reflect_tc_term ~operand:true e ctx r.kit term type_
    | _ -> None
  in
  match Session.datatype_of e id with
  | Some info when saturated info -> (
      match Option.bind checked written with
      | Some term -> Some (Session.eval e ctx term)
      | None ->
          let kit = { r.kit with outer = ctx.level } in
          if Quotation.free_parameters e kit id = 0 then
            Some (applied r ctx id (Session.arguments_of_spine e spine))
          else None)
  | _ -> None

(* The head of [value] that the reflection of its term can show. *)
let visible_head (r : Tc_run.t) (ctx : Session.ctx) checked value type_ =
  let core = r.e.core in
  match written_path r ctx checked value type_ with
  | Some _ as head -> head
  | None when not (Tc_run.unrestricted r) -> None
  | None -> (
      match Eval.force core value with
      | Term.VPi _ ->
          Option.bind checked (fun term ->
              Reflected_terms.restricted_syntax r ctx term (Lazy.force type_) [])
      | Term.VRigid (slot, spine)
        when slot >= 0 && slot < ctx.level
             && Quotation.variable_slot core ctx.level ctx.env
                  (ctx.level - 1 - slot) ->
          Reflected_clauses.reduced_projection r ctx slot spine value type_
      | Term.VDef (id, spine) -> datatype r ctx checked id spine type_
      | _ -> None)

let reduced_head (r : Tc_run.t) ctx checked value type_ =
  match visible_head r ctx checked value type_ with
  | Some _ as head -> head
  | None when Tc_run.unrestricted r && not (Eval.rewriting_active r.e.core) -> (
      match checked with
      | Some term when solved_hole r term ->
          nullary_constructor r ctx value type_
      | Some term when r.kit.order = None && is_field r.e term ->
          projected_atom r ctx value type_
      | _ -> None)
  | None -> None

let first_of attempts = List.find_map (fun attempt -> attempt ()) attempts

let reduce (r : Tc_run.t) ctx source term value type_ =
  if Queries.can_reflect r source then
    match
      Reflection_definitions.applied_field ~reduce:true r ctx term value type_
    with
    | Some field -> Some (Session.eval r.e ctx field)
    | None ->
        let copied = Checks.equality_copies r ctx term in
        reduced_head r ctx (Some copied) value type_
  else
    first_of
      [
        (fun () -> Checks.reduced_equality r ctx source term value);
        (fun () -> Checks.open_product r ctx source value);
        (fun () -> reduced_head r ctx None value type_);
      ]
