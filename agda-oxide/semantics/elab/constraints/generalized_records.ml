(* Hidden record parameters that two families determine field by field. *)

(* The equation that two metavariables agree at one projection. *)
type field_equation = { left : int; right : int; field : int; projection : int }

(* The projection at the end of two spines that agree on the variables
   bound since the outer context. *)
let rec shared_projection core (ctx : Session.ctx) level left right =
  let applies_all = Generalized_terms.applies_context core ctx.level in
  Term.tick core;
  match (left, right) with
  | Term.EProj (i, p) :: xs, Term.EProj (j, q) :: ys
    when i = j && p = q && applies_all xs && applies_all ys ->
      Some (i, p)
  | Term.EApp a :: xs, Term.EApp b :: ys when level > ctx.level -> (
      match
        ( Eval.force core (Eval.force_operand core a),
          Eval.force core (Eval.force_operand core b) )
      with
      | Term.VRigid (x, []), Term.VRigid (y, [])
        when x >= ctx.level && x < level && x = y ->
          shared_projection core ctx x xs ys
      | _ -> None)
  | _ -> None

let field_equation core (g : Session.generalization) (equation : Term.postponed)
    =
  Term.tick core;
  if equation.guarded then None
  else
    match (Eval.force core equation.left, Eval.force core equation.right) with
    | Term.VFlex (m, xs), Term.VFlex (n, ys)
      when m <> n && m >= g.mark && n >= g.mark -> (
        match shared_projection core g.outer equation.level xs ys with
        | Some (field, projection) ->
            Some { left = min m n; right = max m n; field; projection }
        | None -> None)
    | _ -> None

(* The record type of a variable that the signature inherited. *)
let inherited_type core (g : Session.generalization) meta =
  List.find_map
    (fun (id, name, type_) ->
      Term.tick core;
      if id = meta && String.contains name '.' then
        match Eval.force core type_ with
        | Term.VDef (data, _) as type_ when data >= 0 -> Some (data, type_)
        | _ -> None
      else None)
    g.created

(* Whether there is an equation for every field of the record. *)
let covers core equations ~left ~right projections =
  let is_covered field projection =
    let expected = { left; right; field; projection } in
    Term.tick core;
    List.exists
      (fun equation ->
        Term.tick core;
        equation = expected)
      equations
  in
  let rec all field =
    field = Array.length projections
    || (is_covered field projections.(field) && all (field + 1))
  in
  all 0

let identify (e : Session.state) (g : Session.generalization) equations
    { left; right; _ } =
  let core = e.core and ctx = g.outer in
  match (inherited_type core g left, inherited_type core g right) with
  | Some (id, left_type), Some (other, right_type) when id = other -> (
      let id = Option.value ~default:id (Session.record_origin e id) in
      match Session.datatype_of e id with
      | Some
          {
            Term.record = true;
            eta = true;
            defined = true;
            projections;
            irrelevant;
            _;
          }
        when Array.length projections > 0
             && (not (Array.exists Fun.id irrelevant))
             && covers core equations ~left ~right projections ->
          Unify.trial ~commit:true core (fun () ->
              Unify.equate core ctx.level left_type right_type;
              let value meta =
                Session.eval e ctx (Context.meta_term ctx meta)
              in
              Unify.equate core ctx.level (value left) (value right))
          = Unify.Fits
      | _ -> false)
  | _ -> false

(* Comparing two families can expose just the projections of their
   hidden record parameters. If every field agrees on fresh variables,
   eta gives an equation between the parameters themselves. Recover it
   before generalizing their levels independently. *)
let projected_records (e : Session.state) (g : Session.generalization) =
  let core = e.core in
  if
    core.postponed <> []
    && core.operand_capture = None
    && not (Options.cumulativity e.options || Eval.rewriting_active core)
  then
    let equations = List.filter_map (field_equation core g) core.postponed in
    let is_identified equation =
      equation.field = 0 && identify e g equations equation
    in
    if List.exists is_identified equations then Metas.retry_equations e
