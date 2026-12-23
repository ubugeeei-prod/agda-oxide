(* Equations between indices solved on variables alone, before the actual
   endpoints are known. *)

let ( let* ) = Option.bind

(* Conversion here is a check on the proposed substitution. It cannot
   solve any metavariables in the declaration being split. *)
let rec checks_symbolic (e : Session.state) (ctx : Session.ctx) value expected =
  match (value, Eval.force e.core expected) with
  | Term.VLit (Term.Nat _ | Term.Wide_nat _), Term.VDef (data, []) ->
      Session.builtin e "NATURAL" = Some data
  | Term.VRigid (slot, []), expected ->
      Unify.convertible e.core ctx.level (Context.slot_type ctx slot) expected
  | Term.VCon (constructor, fields), (Term.VDef (data, spine) as expected) ->
      let info = Session.constructor_of e constructor in
      if info.Term.datatype <> data || List.length fields <> info.fields then
        false
      else
        let parameters =
          Context.take info.parameters (Session.arguments_of_spine e spine)
        in
        let type_ =
          List.fold_left (Session.instantiate_pi e)
            (Term.global e.core constructor).Term.type_value parameters
        in
        let rec check_fields type_ = function
          | [] -> Unify.convertible e.core ctx.level type_ expected
          | field :: rest -> (
              match Eval.force e.core type_ with
              | Term.VPi (binder, domain, closure)
                when not binder.Term.irrelevant ->
                  checks_symbolic e ctx field domain
                  && check_fields (Eval.instantiate e.core closure field) rest
              | _ -> false)
        in
        check_fields type_ (Eval.rev_values e.core fields [])
  | _ -> false

(* Whether [slot] can stand for [value] without a cycle, at its own type. *)
let can_solve e ctx slot value =
  (not (Session.mentions e ctx slot value))
  && checks_symbolic e ctx value (Context.slot_type ctx slot)

(* An empty eta record contributes no field equations. *)
let is_empty_record = function
  | {
      Term.defined = true;
      Term.indices = 0;
      Term.record = true;
      Term.eta = true;
      Term.projections = [||];
      _;
    } ->
      true
  | _ -> false

(* The equations between the fields of two values of the constructor [id],
   if they follow from the equation between the values. *)
let field_equations e id left right =
  let info = Session.constructor_of e id in
  let* data = Session.datatype_of e info.Term.datatype in
  if is_empty_record data && info.fields = 0 && left = [] && right = [] then
    Some []
  else if
    data.Term.indices = 0 && (not data.record)
    && List.length left = info.fields
    && List.length right = info.fields
  then Some (Eval.combine_values e.core left right)
  else None

(* A symbolic index can be solved by substituting another index or by
   inverting an ordinary constructor, as in first-order unification.
   Same-index equations remain stuck. *)
let rec solve_symbolic (e : Session.state) (ctx : Session.ctx) base = function
  | [] -> Some ctx
  | (left, right) :: rest -> (
      Term.tick e.core;
      let read value = Eval.force e.core (Session.refresh e ctx value) in
      let solve slot value =
        if can_solve e ctx slot value then
          solve_symbolic e
            (Session.refine e ctx ~flexible:base slot value)
            base rest
        else None
      in
      match (read left, read right) with
      | Term.VLit ((Term.Nat _ | Term.Wide_nat _) as x), Term.VLit y
        when Term.equal_literals x y ->
          (* Natural literals denote closed constructor trees. *)
          solve_symbolic e ctx base rest
      | Term.VRigid (x, []), Term.VRigid (y, []) when x = y -> None
      | Term.VRigid (x, []), Term.VRigid (y, []) when x >= base && y >= base ->
          if x > y then solve x (Term.VRigid (y, []))
          else solve y (Term.VRigid (x, []))
      | Term.VRigid (slot, []), value when slot >= base -> solve slot value
      | value, Term.VRigid (slot, []) when slot >= base -> solve slot value
      | Term.VCon (id, left), Term.VCon (other, right) when id = other ->
          let* fields = field_equations e id left right in
          solve_symbolic e ctx base (List.rev_append fields rest)
      | _ -> None)

type indexed_equation = { slot : int; left : Term.value; right : Term.value }

(* Variables from [base] to [limit] stand for the equations over
   [original]. *)
type telescope = {
  e : Session.state;
  original : Session.ctx;
  base : int;
  limit : int;
}

(* Bind a variable for each index of the datatype. *)
let rec open_indices ({ e; limit; _ } as telescope) ctx type_ indexed = function
  | [] -> Some (ctx, indexed)
  | (left, right) :: rest when ctx.Context.level < limit -> (
      match Eval.force e.core type_ with
      | Term.VPi (binder, domain, closure) when not binder.Term.irrelevant ->
          let slot = ctx.level in
          open_indices telescope
            (Session.bind e ctx "" binder domain)
            (Eval.instantiate e.core closure (Term.VRigid (slot, [])))
            ({ slot; left; right } :: indexed)
            rest
      | _ -> None)
  | _ -> None

(* The arguments of a type of the datatype [data]. *)
let arguments_of e data type_ =
  match Eval.force e.Session.core type_ with
  | Term.VDef (id, spine) when id = data ->
      Some (Session.arguments_of_spine e spine)
  | _ -> None

(* The constructor [id] applied to new variables, in a context where its
   type is the type of [slot]. *)
let symbolic_constructor { e; base; _ } ctx slot id =
  let data = (Session.constructor_of e id).Term.datatype in
  let* arguments = arguments_of e data (Context.slot_type ctx slot) in
  let* parameters, indices =
    match Session.datatype_of e data with
    | Some { Term.record = false; Term.parameters; Term.indices; _ } ->
        Some (parameters, indices)
    | _ -> None
  in
  let ctx, fields, target =
    Index_constructors.open_constructor e ctx id
      (Context.take parameters arguments)
  in
  let left = Context.drop parameters arguments in
  let* targets = arguments_of e data target in
  let right = Context.drop parameters targets in
  if List.length left <> indices || List.length right <> indices then None
  else
    let* ctx = solve_symbolic e ctx base (List.combine left right) in
    let refresh field =
      let field = Eval.force_operand e.core field in
      { Term.operand_raw = Session.refresh e ctx field }
    in
    Some (ctx, Term.VCon (id, List.map refresh fields))

(* Refine a variable whose two sides share a constructor, and relate its
   fields instead. *)
let expand ({ e; original; base; limit } as telescope) ctx { slot; left; right }
    =
  let read value = Eval.force e.core (Session.refresh e original value) in
  match (Context.slot_value e.core ctx slot, read left, read right) with
  | Term.VRigid (same, []), Term.VCon (id, left), Term.VCon (other, right)
    when same = slot && id = other ->
      let fields = (Session.constructor_of e id).Term.fields in
      if
        fields > limit - ctx.Context.level
        || List.length left <> fields
        || List.length right <> fields
      then None
      else
        let* ctx, value = symbolic_constructor telescope ctx slot id in
        if can_solve e ctx slot value then
          let equation position (left, right) =
            { slot = ctx.Context.level - 1 - position; left; right }
          in
          Some
            ( Session.refine e ctx ~flexible:base slot value,
              List.mapi equation (Eval.combine_values e.core left right) )
        else None
  | _ -> Some (ctx, [])

let rec expand_all telescope ctx all = function
  | [] -> Some (ctx, all)
  | equation :: rest ->
      Term.tick telescope.e.core;
      let* ctx, fields = expand telescope ctx equation in
      expand_all telescope ctx (fields @ all) (fields @ rest)

(* The equations on the variables that remain. They must give back both
   sides of every equation. *)
let remaining_equations { e; original; base; _ } (ctx : Session.ctx) all =
  let remaining = Array.make (ctx.level - base) None in
  List.iter
    (fun ({ slot; _ } as equation) ->
      if Context.slot_bound ctx slot then
        remaining.(slot - base) <- Some equation)
    all;
  let environment side =
    Array.fold_left
      (fun env equation ->
        let value =
          match equation with
          | Some equation -> side equation
          | None -> Term.VDef (Term.erased, [])
        in
        { Term.operand_raw = value } :: env)
      original.env remaining
  in
  let lefts = environment (fun equation -> equation.left) in
  let rights = environment (fun equation -> equation.right) in
  let is_restored { slot; left; right } =
    Term.tick e.core;
    let term = Session.quote e ctx (Context.slot_value e.core ctx slot) in
    let is_side env side =
      Unify.convertible e.core original.level (Eval.eval e.core env term) side
    in
    is_side lefts left && is_side rights right
  in
  if List.for_all is_restored all then
    Some
      (Array.to_list remaining
      |> List.filter_map
           (Option.map (fun equation -> (equation.left, equation.right))))
  else None

(* Match shared constructor shapes over a fresh dependent equation telescope.
   For example, equality of two [top refl] indices relates the symbolic list
   head to the symbolic element via [refl]. Substitution records this relation
   before the actual endpoints make it look like a reflexive equation. *)
let dependent_equations (e : Session.state) (original : Session.ctx) data
    parameters equations =
  let base = original.level in
  let telescope = { e; original; base; limit = base + 64 } in
  let type_ =
    List.fold_left (Session.instantiate_pi e)
      (Term.global e.core data).Term.type_value parameters
  in
  let* opened, initial = open_indices telescope original type_ [] equations in
  let* ctx, all = expand_all telescope opened initial initial in
  if ctx == opened then None else remaining_equations telescope ctx all
