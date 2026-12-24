(* First-order unification of datatype indices over the flexible slots. *)

let depends_through_types = Index_dependencies.depends_through_types

(* Shared by every step of one run. Slots from [flexible] on can be solved.
   A [strict] run deletes and decomposes equations even without K. *)
type solver = {
  state : Session.state;
  strict : bool;
  flexible : int;
  flat_pairs : (Term.value * Term.value) list ref;
      (** Equations between flat fields of a constructor. *)
}

type equation = {
  ctx : Session.ctx;
  left : Term.value;
  right : Term.value;
  left_call : Term.value;  (** [left] before its reduction. *)
  right_call : Term.value;
  domain : Term.value option;  (** The type of both sides, when known. *)
  flat : bool;  (** Whether the equation can solve a flat slot. *)
  fresh : int option;  (** The first slot that the current clause introduced. *)
  rest : (Term.value * Term.value) list;
}

(* A list of equations at the telescope of [family] after its parameters. *)
type telescope = {
  family : int;
  parameters : Term.value list;
  equations : (Term.value * Term.value) list;
  index_fields : bool array option;
  first_fresh : int option;
}

let needs_k solver =
  (not solver.strict) && Options.without_k solver.state.options

(* Project the result at the record telescope. Keep the head neutral. *)
let expand_neutral solver domain id fields neutral =
  let e = solver.state in
  let info = Session.constructor_of e id in
  let is_flexible = function
    | Term.VRigid (slot, []) -> slot >= solver.flexible
    | _ -> false
  in
  match Option.map (Eval.force e.core) domain with
  | Some (Term.VDef (data, _))
    when data = info.Term.datatype
         && Term.eta_record e.core data
         && info.fields > 0
         && List.length fields = info.fields
         && Eval.for_all_values e.core is_flexible fields ->
      let record = Term.datatype_info e.core data in
      let rec project index values =
        if index = info.fields then Term.VCon (id, values)
        else (
          Term.tick e.core;
          let projection = record.Term.projections.(index) in
          if
            Term.irrelevant_field record index
            || Session.Ids.mem e.session.erased projection
          then neutral
          else
            let field = Eval.project e.core neutral index projection in
            project (index + 1) ({ Term.operand_raw = field } :: values))
      in
      if Array.length record.projections = info.fields then project 0 []
      else neutral
  | _ -> neutral

let read_equation ?domain ?fresh solver ctx (left, right) rest =
  let e = solver.state in
  let flat =
    e.flat_equations
    || List.exists (fun (l, r) -> l == left && r == right) !(solver.flat_pairs)
  in
  let read value =
    let call = Index_parameters.refresh e ctx value in
    #(call, Index_constructors.eta_index_variable e ctx (Eval.force e.core call))
  in
  let #(left_call, left) = read left in
  let #(right_call, right) = read right in
  let neutral = Index_parameters.neutral ctx in
  let expand = expand_neutral solver domain in
  let #(left, right) =
    match (left, right) with
    | Term.VCon (id, fields), _ when neutral right ->
        #(left, expand id fields right)
    | _, Term.VCon (id, fields) when neutral left ->
        #(expand id fields left, right)
    | _ -> #(left, right)
  in
  { ctx; left; right; left_call; right_call; domain; flat; fresh; rest }

(* Between two flexible variables, prefer to solve an erased one, then the
   later one. *)
let prefers_left (e : Session.state) ctx ~flat:flat_equation left right =
  let flat slot = (Context.slot_binder ctx slot).Term.flat in
  let erased slot = (Context.slot_binder ctx slot).Term.erased in
  if
    Options.erasure e.options && e.compile_time = 0
    && erased left <> erased right
  then erased left
  else if (not flat_equation) && flat left <> flat right then flat right
  else left > right

let saturated e id fields =
  List.length fields = (Session.constructor_of e id).Term.fields

(* Agda's [StripSizeSuc]: [↑ u = ↑ v] is [u = v], and as
   [↑ ∞ = ∞], [↑ u = ∞] is [u = ∞]. *)
let strip_size_successors (e : Session.state) left right =
  let predecessor value =
    match (Session.builtin e "SIZESUC", value) with
    | Some successor, Term.VDef (id, [ Term.EApp argument ]) when id = successor
      ->
        Some (Eval.force_operand e.core argument)
    | _ -> None
  in
  let is_infinity value =
    match (Session.builtin e "SIZEINF", value) with
    | Some infinity, Term.VDef (id, []) -> id = infinity
    | _ -> false
  in
  if not (Options.sized_types e.options) then None
  else
    match (predecessor left, predecessor right) with
    | Some left, Some right -> Some (left, right)
    | Some left, None when is_infinity right -> Some (left, right)
    | None, Some right when is_infinity left -> Some (left, right)
    | _ -> None

let telescope_type (e : Session.state) telescope =
  List.fold_left (Session.instantiate_pi e)
    (Term.global e.core telescope.family).Term.type_value telescope.parameters

let telescope_domain (e : Session.state) ctx type_ =
  match Eval.force e.core type_ with
  | Term.VPi (_, domain, _) -> Index_parameters.refresh_domain e ctx domain
  | _ -> raise (Term.Internal "index telescope domain")

(* After a blocked equation, inspect later domains in the symbolic
   telescope. Distinct constructors of [D i] clash even with [i]
   unknown. At a variable type [B], neither endpoint determines the
   datatype of the equation. *)
let comparable_equations (e : Session.state) (ctx : Session.ctx) telescope
    ~solved =
  let has_datatype domain =
    match Eval.force e.core domain with
    | Term.VDef (id, _) -> Option.is_some (Session.datatype_of e id)
    | _ -> false
  in
  let rec collect index type_ pending = function
    | [] -> List.rev pending
    | ((left, _) as pair) :: rest -> (
        Term.tick e.core;
        match Eval.force e.core type_ with
        | Term.VPi (_, domain, body) ->
            let pending =
              if index > solved && has_datatype domain then pair :: pending
              else pending
            in
            let value =
              if index < solved then Session.refresh e ctx left
              else Term.VRigid (ctx.level + index - solved, [])
            in
            collect (index + 1)
              (Eval.instantiate e.core body value)
              pending rest
        | _ -> raise (Term.Internal "index telescope arity"))
  in
  collect 0 (telescope_type e telescope) [] telescope.equations

(* A final index independent of the blocked equation may
   determine a variable needed to reduce that equation.
   Keep both domain checks and the original split boundary. *)
let independent_final_type (e : Session.state) telescope type_ ~blocked ~left
    ~rest ~later =
  match (blocked, rest, later, type_, telescope.index_fields) with
  | Session.Stuck _, [ _ ], [ _ ], Some type_, None
    when not (Options.sized_types e.options) -> (
      match Eval.force e.core type_ with
      | Term.VPi (_, _, { Term.body = Term.Pi (_, next, _); _ })
        when not (Term.free_in 0 next) ->
          Some (Session.instantiate_pi e type_ left)
      | _ -> None)
  | _ -> None

let projected solver { ctx; domain; _ } slot (field, projection) replacement =
  {
    Index_projections.state = solver.state;
    ctx;
    domain;
    slot;
    field;
    projection;
    replacement;
  }

let rec unify_all solver ctx = function
  | [] -> Session.Unified ctx
  | pair :: rest -> unify_equation solver (read_equation solver ctx pair rest)

(* Rules for variables and long projection paths. A flexible variable is
   solved before any projection, unless its solution would be cyclic. *)
and unify_equation solver equation =
  let { state = e; flexible; _ } = solver in
  let { ctx; left; right; domain; _ } = equation in
  let fits = Index_parameters.fits e ctx domain in
  let solve_left slot =
    solve_variable solver equation slot ~value:right ~call:equation.right_call
  in
  let solve_right slot =
    solve_variable solver equation slot ~value:left ~call:equation.left_call
  in
  let solve_tail slot spine value =
    refine_record solver equation slot
      (Index_nested_fields.tail_field e ctx ~domain slot spine value)
  in
  match (left, right) with
  | Term.VRigid (x, []), Term.VRigid (y, []) when x = y ->
      delete_reflexive solver equation
  | Term.VRigid (x, []), Term.VRigid (y, []) when x >= flexible && y >= flexible
    ->
      if prefers_left e ctx ~flat:equation.flat x y && fits x then solve_left x
      else if fits y then solve_right y
      else if fits x then solve_left x
      else undecided solver equation
  | ( (Term.VRigid (x, []) as variable),
      Term.VRigid (slot, [ Term.EProj (field, projection) ]) )
  | ( Term.VRigid (slot, [ Term.EProj (field, projection) ]),
      (Term.VRigid (x, []) as variable) )
    when slot >= flexible && x <> slot
         && (x < flexible
            || depends_through_types e ctx x (Term.Var (ctx.level - 1 - slot)))
    ->
      solve_projection solver equation slot (field, projection) variable
  | Term.VRigid (x, xs), Term.VRigid (y, ys)
    when Index_parameters.paired_tails e ~flexible x xs y ys ->
      if x > y then solve_tail x xs right else solve_tail y ys left
  | ( Term.VRigid (slot, (_ :: _ :: _ as spine)),
      ((Term.VCon _ | Term.VBlocked _ | Term.VRigid (_, ([] | [ Term.EProj _ ])))
       as value) )
  | ( ((Term.VCon _ | Term.VBlocked _ | Term.VRigid (_, ([] | [ Term.EProj _ ])))
       as value),
      Term.VRigid (slot, (_ :: _ :: _ as spine)) )
    when slot >= flexible
         && Index_nested_fields.prefer_tail e ctx ~flexible slot spine value ->
      solve_tail slot spine value
  | Term.VRigid (x, []), _ when x >= flexible && fits x -> solve_left x
  | _, Term.VRigid (y, []) when y >= flexible && fits y -> solve_right y
  | _ -> unify_projections solver equation

(* Rules for one or two projections of a flexible slot. *)
and unify_projections solver equation =
  let { state = e; flexible; _ } = solver in
  let { ctx; left; right; domain; _ } = equation in
  let solve_nested slot ~outer ~inner value =
    refine_record solver equation slot
      (Index_nested_fields.nested_eta_refinement e ctx ~domain slot outer inner
         value)
  in
  let solve = solve_projection solver equation in
  match (left, right) with
  | ( Term.VRigid (slot, [ Term.EProj (0, inner); Term.EProj (later, parent) ]),
      (Term.VRigid (other, [ Term.EProj _ ]) as value) )
  | ( (Term.VRigid (other, [ Term.EProj _ ]) as value),
      Term.VRigid (slot, [ Term.EProj (0, inner); Term.EProj (later, parent) ])
    )
    when slot = other && slot >= flexible ->
      solve_nested slot ~outer:(later, parent) ~inner:(0, inner) value
  | ( Term.VRigid
        (slot, [ Term.EProj (field, inner); Term.EProj (later, parent) ]),
      (( Term.VCon _ | Term.VDef _ | Term.VLam _
       | Term.VLit (Term.Nat _ | Term.Wide_nat _) ) as value) )
  | ( (( Term.VCon _ | Term.VDef _ | Term.VLam _
       | Term.VLit (Term.Nat _ | Term.Wide_nat _) ) as value),
      Term.VRigid
        (slot, [ Term.EProj (field, inner); Term.EProj (later, parent) ]) )
    when slot >= flexible ->
      solve_nested slot ~outer:(later, parent) ~inner:(field, inner) value
  | ( Term.VRigid (x, [ Term.EProj (i, a); Term.EProj (j, b) ]),
      Term.VRigid (y, [ Term.EProj (k, c); Term.EProj (l, d) ]) )
    when x <> y && i = k && j = l
         && i + j = 1
         && a = c && b = d
         && max x y >= flexible ->
      let outer = (j, b) and inner = (i, a) in
      if x > y then solve_nested x ~outer ~inner right
      else solve_nested y ~outer ~inner left
  | ( Term.VRigid (x, [ Term.EProj (0, p) ]),
      (Term.VRigid (y, [ Term.EProj (1, q) ]) as value) )
  | ( (Term.VRigid (y, [ Term.EProj (1, q) ]) as value),
      Term.VRigid (x, [ Term.EProj (0, p) ]) )
    when x >= flexible && Index_parameters.earlier_second e ctx x p y q ->
      solve x (0, p) value
  | ( Term.VRigid (x, [ Term.EProj (i, p) ]),
      Term.VRigid (y, [ Term.EProj (j, q) ]) )
    when x <> y && max x y >= flexible ->
      let #(slot, field, other, (other_field, other_projection), value) =
        if x > y then #(x, (i, p), y, (j, q), right)
        else #(y, (j, q), x, (i, p), left)
      in
      refine_record solver equation slot
        (Index_projections.from_projection ~other ~other_field ~other_projection
           (projected solver equation slot field value))
  | ( Term.VRigid (slot, [ Term.EProj (1, point); Term.EProj (0, first) ]),
      (Term.VRigid (fn, [ Term.EApp argument ]) as value) )
  | ( (Term.VRigid (fn, [ Term.EApp argument ]) as value),
      Term.VRigid (slot, [ Term.EProj (1, point); Term.EProj (0, first) ]) )
    when slot >= flexible && slot <> fn ->
      refine_record solver equation slot
        (Index_projections.from_point ~point ~fn ~argument
           (projected solver equation slot (0, first) value))
  (* Keep the other record intact when solving a projected field. *)
  | ( Term.VRigid (slot, [ Term.EProj (field, projection) ]),
      (Term.VRigid (other, [ Term.EProj (_, p); Term.EProj (_, q) ]) as value) )
  | ( (Term.VRigid (other, [ Term.EProj (_, p); Term.EProj (_, q) ]) as value),
      Term.VRigid (slot, [ Term.EProj (field, projection) ]) )
    when slot >= flexible && slot <> other
         && Index_parameters.live_pair e ctx other p q ->
      solve slot (field, projection) value
  | Term.VRigid (slot, [ Term.EProj (0, first) ]), (Term.VCon (id, []) as value)
  | (Term.VCon (id, []) as value), Term.VRigid (slot, [ Term.EProj (0, first) ])
    when slot >= flexible -> (
      (* Only a constructor of an unindexed datatype is closed. An
         indexed one is checked like any other replacement. *)
      match
        Session.datatype_of e (Session.constructor_of e id).Term.datatype
      with
      | Some { Term.record = false; indices = 0; _ } ->
          refine_record solver equation slot
            (Index_projections.from_closed_constructor
               (projected solver equation slot (0, first) value)
               id)
      | _ -> solve slot (0, first) value)
  | ( Term.VRigid (slot, [ Term.EProj (field, projection) ]),
      (( Term.VBlocked _ | Term.VLit _ | Term.VDef _ | Term.VCon _ | Term.VLam _
       | Term.VRigid (_, Term.EApp _ :: _) ) as value) )
  | ( (( Term.VBlocked _ | Term.VLit _ | Term.VDef _ | Term.VCon _ | Term.VLam _
       | Term.VRigid (_, Term.EApp _ :: _) ) as value),
      Term.VRigid (slot, [ Term.EProj (field, projection) ]) )
    when slot >= flexible ->
      solve slot (field, projection) value
  | _ -> unify_heads solver equation

(* Rules that compare the two sides without solving a slot. *)
and unify_heads solver equation =
  let { state = e; _ } = solver in
  let { ctx; left; right; rest; _ } = equation in
  match (left, right) with
  (* A partial constructor is a function. Only use disjointness and
     injectivity after both constructors have received all fields. *)
  | Term.VCon (left, left_fields), Term.VCon (right, right_fields)
    when saturated e left left_fields && saturated e right right_fields ->
      if left <> right then Session.Impossible
      else unify_fields solver equation left left_fields right_fields
  | Term.VLit left, Term.VLit right -> (
      if
        (* A text literal can be a slice of a longer string, so equal
         literals need not be structurally equal. A natural is a
         constructor form and is decided by injectivity. Equal strings,
         characters, or words are deleted as Agda does, which needs K. *)
        not (Term.equal_literals left right)
      then Session.Impossible
      else
        match left with
        | Term.Nat _ | Term.Wide_nat _ -> unify_all solver ctx rest
        | Term.Text _ | Term.Character _ | Term.Word _ | Term.Float _
        | Term.Name _ | Term.Metavariable _ ->
            delete_reflexive solver equation)
  | ( Term.VLit ((Term.Nat _ | Term.Wide_nat _) as number),
      Term.VCon (constructor, fields) )
  | ( Term.VCon (constructor, fields),
      Term.VLit ((Term.Nat _ | Term.Wide_nat _) as number) ) ->
      unify_natural solver equation number constructor fields
  | _ -> (
      match strip_size_successors e left right with
      | Some pair -> unify_all solver ctx (pair :: rest)
      | None ->
          if Unify.convertible e.core ctx.level left right then
            delete_reflexive solver equation
          else undecided solver equation)

(* Later equations can still reveal a constructor clash. *)
and blocked solver equation outcome =
  match unify_all solver equation.ctx equation.rest with
  | Session.Impossible -> Session.Impossible
  | _ -> outcome

and undecided solver equation =
  let { ctx; left; right; left_call; right_call; _ } = equation in
  blocked solver equation
    (Index_parameters.stuck solver.state ctx left_call left right_call right)

and delete_reflexive solver equation =
  let { ctx; left; right; rest; _ } = equation in
  if needs_k solver then
    let show = Session.show solver.state ctx in
    blocked solver equation
      (Session.Needs_generalization
         (Printf.sprintf
            "cannot eliminate the reflexive equation %s = %s without K"
            (show left) (show right)))
  else unify_all solver ctx rest

and solve_variable solver equation slot ~value ~call =
  let { state = e; flexible; _ } = solver in
  let ctx =
    match equation.fresh with
    | None -> equation.ctx
    | Some first ->
        Index_forced_fields.bind_forced_fields e equation.ctx first slot value
  in
  let continue_with solution =
    unify_all solver
      (Session.refine e ctx ~flexible slot solution)
      equation.rest
  in
  let stuck reason = blocked solver equation (Session.Stuck reason) in
  let show = Session.show e ctx in
  let show_slot () = show (Term.VRigid (slot, [])) in
  let depends = depends_through_types e ctx slot in
  if Index_parameters.independent_call e ctx slot call depends then
    continue_with call
  else
    let term = Eval.quote e.core ctx.level value in
    if Term.free_in (ctx.level - 1 - slot) term then
      match Index_partial_eta.partial_eta e ctx slot value with
      | Some expanded ->
          unify_all solver ctx ((expanded, value) :: equation.rest)
      | None ->
          if Index_cycles.occurs_strongly_rigid e slot value then
            Session.Impossible
          else
            stuck (Printf.sprintf "%s occurs in %s" (show_slot ()) (show value))
    else if depends term then
      stuck
        (Printf.sprintf "%s depends on %s through a variable type" (show value)
           (show_slot ()))
    else if (not equation.flat) && (Context.slot_binder ctx slot).Term.flat then
      stuck
        (Printf.sprintf "%s is flat, but its equation with %s is not"
           (show_slot ()) (show value))
    else if not (Metas.usable_index_solution e ctx slot value) then
      stuck
        (Printf.sprintf "cannot use %s as a run-time solution for %s"
           (show value) (show_slot ()))
    else continue_with (Index_parameters.solution e ctx slot value call depends)

(* A fully determined slot is a definition for new metavariables. *)
and refine_record solver equation slot = function
  | None -> undecided solver equation
  | Some _
    when (not equation.flat)
         && (Context.slot_binder equation.ctx slot).Term.flat ->
      undecided solver equation
  | Some value ->
      let { state = e; flexible; _ } = solver in
      let ctx =
        Context.refine e.core equation.ctx
          ~keep_bound:(Session.mentions e equation.ctx slot value)
          ~flexible slot value
      in
      unify_all solver ctx equation.rest

and solve_projection solver equation slot field value =
  refine_record solver equation slot
    (Index_projections.from_value (projected solver equation slot field value))

(* The operands of a flat equation are flat, and so are those of any other
   whose binder is flat. [id] is the constructor or datatype applied. *)
and note_flat_fields { state = e; flat_pairs; _ } ~flat id parameters equations
    =
  let rec note pairs type_ =
    match (pairs, type_) with
    | pair :: pairs, Term.Pi (binder, _, body) ->
        Term.tick e.core;
        if flat || binder.flat then flat_pairs := pair :: !flat_pairs;
        note pairs body
    | _ -> ()
  in
  let rec fields count type_ =
    match type_ with
    | Term.Pi (_, _, body) when count > 0 -> fields (count - 1) body
    | _ -> type_
  in
  note equations (fields parameters (Term.global e.core id).Term.type_)

(* Both sides apply the constructor [id] to all its fields. *)
and unify_fields solver equation id left_fields right_fields =
  let { state = e; _ } = solver in
  let { ctx; domain; rest; _ } = equation in
  let info = Session.constructor_of e id in
  if Options.cohesion e.options then
    note_flat_fields solver ~flat:equation.flat id info.Term.parameters
      (List.rev (Eval.combine_values e.core left_fields right_fields));
  if not (needs_k solver) then
    unify_all solver ctx
      (List.rev_append
         (Eval.combine_values e.core left_fields right_fields)
         rest)
  else
    match
      ( Session.datatype_of e info.Term.datatype,
        Option.map (Eval.force e.core) domain )
    with
    | Some { Term.record; indices; _ }, Some (Term.VDef (data, spine))
      when data = info.datatype
           && (record
              || indices > 0 && Sizes.active e
                 && Option.is_some info.index_fields) -> (
        (* Keep dependent fields at their equation types to
           prevent solving a smaller size at a larger one. *)
        let telescope =
          {
            family = id;
            parameters =
              Context.take info.parameters (Session.arguments_of_spine e spine);
            equations =
              List.rev (Eval.combine_values e.core left_fields right_fields);
            index_fields = info.index_fields;
            first_fresh = None;
          }
        in
        match unify_dependent solver ctx telescope with
        | Session.Unified ctx -> unify_all solver ctx rest
        | Session.Impossible -> Session.Impossible
        | (Session.Stuck _ | Session.Needs_generalization _) as outcome ->
            blocked solver equation outcome)
    | datatype, _ -> (
        let outcome =
          unify_all solver ctx
            (Index_constructors.constructor_equations e ctx id left_fields
               right_fields rest)
        in
        match (datatype, outcome) with
        | Some { Term.indices; _ }, Session.Unified _
          when indices > 0 && Option.is_none info.index_fields ->
            (* Field equations can expose a clash, but success alone
               does not justify injectivity at a fixed index. Even a
               nullary constructor such as [refl] needs its indices
               checked in the dependent equation telescope. *)
            Session.Needs_generalization
              "cannot apply constructor injectivity without K"
        | _ -> outcome)

(* A natural literal stands for its tree of zero and successor. *)
and unify_natural solver { ctx; rest; _ } number constructor fields =
  let e = solver.state in
  let is_zero = Term.natural_zero number in
  match (Session.builtin e "ZERO", Session.builtin e "SUC", fields) with
  | Some zero, _, [] when constructor = zero && is_zero ->
      unify_all solver ctx rest
  | _, Some successor, [ field ] when constructor = successor && not is_zero ->
      let predecessor = Term.VLit (Term.natural_pred number) in
      unify_all solver ctx
        ((predecessor, Eval.force_operand e.core field) :: rest)
  | _ -> Session.Impossible

and unify_dependent solver ctx telescope =
  let e = solver.state in
  if Options.cohesion e.options then
    note_flat_fields solver ~flat:false telescope.family
      (List.length telescope.parameters)
      telescope.equations;
  (* Subtyping lets an endpoint inhabit a larger type than its own.
     Only a variable at the equation's exact type can be instantiated. *)
  let typed =
    telescope.equations <> []
    && (Options.sized_types e.options || needs_k solver)
  in
  let type_ = if typed then Some (telescope_type e telescope) else None in
  unify_from solver telescope ctx ~solved:0 type_ telescope.equations

(* Solve the equations after the first [solved] ones. [type_] is the
   remaining telescope when the equations are typed. *)
and unify_from solver telescope ctx ~solved type_ equations =
  let e = solver.state in
  match equations with
  | [] -> Session.Unified ctx
  | [ last ] when Option.is_none type_ ->
      unify_equation solver
        (read_equation ?fresh:telescope.first_fresh solver ctx last [])
  | ((left, _) as pair) :: rest -> (
      let domain = Option.map (telescope_domain e ctx) type_ in
      match unify_typed solver telescope ctx ~solved domain pair with
      | Session.Unified ctx ->
          let type_ =
            Option.map (fun type_ -> Session.instantiate_pi e type_ left) type_
          in
          unify_from solver telescope ctx ~solved:(solved + 1) type_ rest
      | Session.Impossible -> Session.Impossible
      | (Session.Stuck _ | Session.Needs_generalization _) as blocked -> (
          if rest = [] then blocked
          else
            let later = comparable_equations e ctx telescope ~solved in
            match
              independent_final_type e telescope type_ ~blocked ~left ~rest
                ~later
            with
            | None -> (
                match unify_all solver ctx later with
                | Session.Impossible -> Session.Impossible
                | _ -> blocked)
            | Some next -> (
                match
                  unify_from solver telescope ctx ~solved:(solved + 1)
                    (Some next) rest
                with
                | Session.Unified refined ->
                    unify_from solver telescope refined ~solved type_ [ pair ]
                | Session.Impossible -> Session.Impossible
                | _ -> blocked)))

(* The equation at position [solved] of the telescope. *)
and unify_typed solver { index_fields; first_fresh = fresh; _ } ctx ~solved
    domain pair =
  let { state = e; flexible; _ } = solver in
  let index_agrees left right =
    match index_fields with
    | None -> false
    | Some fields ->
        fields.(Array.length fields - 1 - solved)
        && Unify.convertible e.core ctx.level
             (Session.refresh e ctx left)
             (Session.refresh e ctx right)
  in
  let depends e ctx slot term = depends_through_types e ctx slot term in
  match pair with
  | Term.VDef (l, _), Term.VDef (r, _) when l = Term.erased && r = Term.erased
    ->
      Session.Unified ctx
  | left, right when index_agrees left right -> Session.Unified ctx
  | (Term.VCall _ as call), Term.VRigid (slot, [])
    when solved = 0
         && Option.is_none index_fields
         && Index_parameters.initial_field e ctx fresh flexible slot call
              depends ->
      Session.Unified (Session.refine e ctx ~flexible:ctx.level slot call)
  | _ -> unify_equation solver (read_equation ?domain ?fresh solver ctx pair [])

let unify_indices ~strict state ctx ~flexible equations =
  unify_all { state; strict; flexible; flat_pairs = ref [] } ctx equations

let unify_telescope ?fresh ~strict state ctx ~flexible family parameters
    equations =
  unify_dependent
    { state; strict; flexible; flat_pairs = ref [] }
    ctx
    { family; parameters; equations; index_fields = None; first_fresh = fresh }
