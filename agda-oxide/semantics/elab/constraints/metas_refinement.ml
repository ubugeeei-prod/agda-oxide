(* Refining a type that is not known yet: a hidden record that is projected
   and a function type for something that is applied. *)

let expand_eta = Metas_records.expand_eta

(* In a local map [λ f x → f x] both the target of the second lambda
   and the type of [f] can project hidden records. Expand only the typed
   record that owns this projection. The field metas keep their
   obligations, so the enclosing use must still determine the record. *)
let expand_projected_type (e : Session.state) meta field projection =
  let rec find remaining = function
    | [] -> false
    | _ when remaining = 0 -> false
    | obligation :: rest -> (
        Term.tick e.core;
        match obligation.Session.obligation_meta with
        | Term.VFlex (owner, _) when owner = meta -> (
            match Eval.force e.core obligation.obligation_type with
            | Term.VDef (data, _)
              when Session.Ids.find_opt e.session.fields projection
                   = Some (data, field) ->
                expand_eta e meta obligation;
                Term.meta_solved e.core meta
            | _ -> false)
        | _ -> find (remaining - 1) rest)
  in
  (not (Term.meta_frozen e.core meta)) && find 32 e.obligations

(* What a comparison of two endpoints may still inspect. Each endpoint has
   its own budget so a shared tree on one side cannot starve the other. *)
type inspection = {
  e : Session.state;
  token : int;
  first : int;
  mutable remaining : int;
  mutable attempts : int;
}

let may_continue { remaining; attempts; _ } = remaining > 0 && attempts > 0

let spend inspection =
  inspection.remaining <- inspection.remaining - 1;
  Term.tick inspection.e.core

(* A projection of a record made for this expression. *)
let is_own_record { e; token; first; _ } meta =
  meta >= first
  && Term.meta_origin e.core meta = token
  && not (Term.meta_solved e.core meta)

(* Expand the records that one side projects where the other projects a
   variable. Only inspect existing operands. *)
let rec inspect inspection depth left right =
  if may_continue inspection then (
    spend inspection;
    if left != right then
      match (left, right) with
      | ( Term.VFlex (meta, Term.EProj (i, projection) :: _),
          Term.VRigid (_, [ Term.EProj (j, other) ]) )
        when i = j && other = projection && is_own_record inspection meta ->
          inspection.attempts <- inspection.attempts - 1;
          ignore (expand_projected_type inspection.e meta i projection)
      | Term.VDef (i, xs), Term.VDef (j, ys)
      | Term.VRigid (i, xs), Term.VRigid (j, ys)
        when depth > 0 && i = j ->
          inspect_spine inspection (depth - 1) xs ys
      | Term.VCon (i, xs), Term.VCon (j, ys) when depth > 0 && i = j ->
          inspect_fields inspection (depth - 1) xs ys
      | _ -> ())

and inspect_spine inspection depth left right =
  if may_continue inspection then
    match (left, right) with
    | Term.EApp a :: xs, Term.EApp b :: ys ->
        inspect inspection depth a.operand_raw b.operand_raw;
        inspect_spine inspection depth xs ys
    | Term.EProj (i, p) :: xs, Term.EProj (j, q) :: ys when i = j && p = q ->
        spend inspection;
        inspect_spine inspection depth xs ys
    | _ -> ()

and inspect_fields inspection depth left right =
  if may_continue inspection then
    match (left, right) with
    | a :: xs, b :: ys ->
        inspect inspection depth a.Term.operand_raw b.Term.operand_raw;
        inspect_fields inspection depth xs ys
    | _ -> ()

(* A path endpoint can mention the same projection of a hidden record
   below many binders. Waiting for the first failed comparison can
   enqueue an equation at every occurrence. Use matching projections
   only to request typed eta expansion. Ordinary conversion still has
   to determine every field and check both endpoints. *)
let prepare_path_endpoints (e : Session.state) ~first token inferred expected =
  let core = e.core in
  let prepare left right =
    inspect
      { e; token; first; remaining = 64; attempts = 4 }
      5 left.Term.operand_raw right.Term.operand_raw
  in
  match (inferred, expected, e.obligations) with
  | ( Term.VDef (id, [ Term.EApp y; Term.EApp x; Term.EApp _; Term.EApp _ ]),
      Term.VDef (other, [ Term.EApp y'; Term.EApp x'; Term.EApp _; Term.EApp _ ]),
      obligation :: _ )
    when id >= 0 && id = core.faces.path && other = id
         && first < Term.meta_count core
         && obligation.obligation_token = token
         && core.call_inference = Term.Unique
         && core.solution_trail = None
         && core.operand_capture = None
         && not (Eval.rewriting_active core) ->
      prepare x x';
      prepare y y'
  | _ -> ()

(* Over a spine of distinct variables the new metavariables take the
   same spine. Over another spine they could never be solved from it,
   so they range over the context instead. *)
let is_pattern core spine =
  let rec distinct seen = function
    | [] -> true
    | Term.EApp value :: rest -> (
        match Eval.force core (Eval.force_operand core value) with
        | Term.VRigid (level, []) when not (List.mem level seen) ->
            distinct (level :: seen) rest
        | _ -> false)
    | Term.EProj _ :: _ -> false
  in
  distinct [] spine

(* A new metavariable applied to [spine], read back under [level] variables. *)
let applied_meta core spine level =
  let meta = Term.fresh_meta core in
  let argument = function
    | Term.EApp value -> Eval.quote core level (Eval.force_operand core value)
    | Term.EProj _ -> raise (Term.Internal "projection in a metavariable spine")
  in
  List.fold_left
    (fun fn argument -> Term.App (fn, argument))
    (Term.Meta meta)
    (List.rev_map argument spine)

(* A domain and codomain to be inferred for a function type that a
   metavariable applied to [spine] stands for. *)
let fresh_function_type (e : Session.state) ctx binder spine ~pattern =
  let core = e.core in
  let domain, body =
    if pattern then
      let codomain =
        Term.App (applied_meta core spine (ctx.Context.level + 1), Term.Var 0)
      in
      (Eval.eval core ctx.env (applied_meta core spine ctx.level), codomain)
    else
      let domain = Eval.eval core ctx.env (Session.fresh_meta e ctx) in
      (domain, Session.fresh_meta e (Session.bind e ctx "" binder domain))
  in
  Term.VPi (binder, domain, { Term.env = ctx.env; Term.body })

(* The type with a projected record opened, where a local type may wait. *)
let expose_head (e : Session.state) (binder : Term.binder) type_ =
  match Eval.force e.core type_ with
  | Term.VFlex (meta, Term.EProj (field, projection) :: _)
    when e.defer_local_types && (not e.shadowing)
         && Options.cubical e.options = `None
         && binder.visibility = Term.Explicit
         && expand_projected_type e meta field projection ->
      Eval.force e.core type_
  | head -> head

(* A lambda can refine its type at once. For an application the
   guarded equation must wait for independent evidence. Fresh parts
   over a pattern spine have exactly the original scope. A nested
   helper may finish before the enclosing call fixes that type. Keep
   those parts with the owner for the enclosing settlement. *)
let refine_to_function ?(guard = false) (e : Session.state) ctx token binder
    type_ =
  let core = e.core in
  match expose_head e binder type_ with
  | Term.VFlex (owner, spine)
    when List.for_all
           (function Term.EApp _ -> true | Term.EProj _ -> false)
           spine ->
      let pattern = is_pattern core spine in
      let first = Term.meta_count core in
      let function_type = fresh_function_type e ctx binder spine ~pattern in
      if
        guard && e.nesting > 0
        && Option.is_none e.generalizing
        && (not (Term.meta_frozen core owner || core.metas.(owner).kept))
        && (pattern || Term.meta_birth core owner < owner)
      then Term.adopt_metas core ~first owner;
      if guard then (
        Term.set_origin core token;
        Unify.postpone_guarded core ctx.Context.level type_ function_type)
      else Session.unify e ctx token type_ function_type;
      Some
        (match Eval.force core type_ with
        | Term.VPi _ as solved -> solved
        | _ -> function_type)
  | _ -> None
