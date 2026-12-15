include Index_unification

let open_constructor e (outer : Session.ctx) constructor parameters =
  let fields = (Session.constructor_of e constructor).Core.fields in
  let rec open_fields ctx values type_ remaining =
    if remaining = 0 then (ctx, values, type_)
    else
      match Core.force e.Session.core type_ with
      | Core.VPi (binder, domain, closure) ->
          let ctx, field =
            (* A proof is bound like any field, so a clause into Prop can
               match on it in turn. Its uses are checked as proofs. *)
            if binder.Core.irrelevant && not (Session.proposition e ctx domain)
            then
              (* Keep the checked field as evidence under the erased head.
                 A later implicit irrelevant argument may need this witness. *)
              let field =
                Core.VDef
                  ( Core.erased,
                    [
                      Core.EApp
                        {
                          Core.operand_raw = Core.VRigid (ctx.Context.level, []);
                        };
                    ] )
              in
              (Session.bind e ctx "" binder domain, field)
            else
              (Session.bind e ctx "" binder domain, Core.VRigid (ctx.level, []))
          in
          let type_ = Core.instantiate e.core closure field in
          open_fields ctx
            ({ Core.operand_raw = field } :: values)
            type_ (remaining - 1)
      | _ -> raise (Core.Internal "constructor field telescope")
  in
  let type_ =
    List.fold_left (Session.instantiate_pi e)
      (Core.global e.core constructor).Core.type_value parameters
  in
  open_fields outer [] type_ fields

(* Conversion here is a check on the proposed substitution. It cannot
   solve any metavariables in the declaration being split. *)
let rec checks_symbolic e (ctx : Session.ctx) value expected =
  match (value, Core.force e.Session.core expected) with
  | Core.VLit (Core.Nat _ | Core.Wide_nat _), Core.VDef (data, []) ->
      Session.builtin e "NATURAL" = Some data
  | Core.VRigid (slot, []), expected ->
      Core.convertible e.core ctx.Context.level
        (Context.slot_type ctx slot)
        expected
  | Core.VCon (constructor, fields), (Core.VDef (data, spine) as expected) ->
      let info = Session.constructor_of e constructor in
      if info.Core.datatype <> data || List.length fields <> info.fields then
        false
      else
        let parameters =
          Context.take info.parameters (Session.arguments_of_spine e spine)
        in
        let type_ =
          List.fold_left (Session.instantiate_pi e)
            (Core.global e.core constructor).Core.type_value parameters
        in
        let rec check_fields type_ = function
          | [] -> Core.convertible e.core ctx.level type_ expected
          | field :: rest -> (
              match Core.force e.core type_ with
              | Core.VPi (binder, domain, closure)
                when not binder.Core.irrelevant ->
                  checks_symbolic e ctx field domain
                  && check_fields (Core.instantiate e.core closure field) rest
              | _ -> false)
        in
        check_fields type_ (Core.rev_values e.Session.core fields [])
  | _ -> false

(* A symbolic index can be solved by substituting another index or by
   inverting an ordinary constructor, as in first-order unification.
   Same-index equations remain stuck. *)
let rec solve_symbolic e (ctx : Session.ctx) base = function
  | [] -> Some ctx
  | (left, right) :: rest -> (
      Core.tick e.Session.core;
      let read value = Core.force e.core (Session.refresh e ctx value) in
      let solve slot value =
        if
          Session.mentions e ctx slot value
          || not (checks_symbolic e ctx value (Context.slot_type ctx slot))
        then None
        else
          solve_symbolic e
            (Session.refine e ctx ~flexible:base slot value)
            base rest
      in
      match (read left, read right) with
      | Core.VLit ((Core.Nat _ | Core.Wide_nat _) as x), Core.VLit y
        when Core.equal_literals x y ->
          (* Natural literals denote closed constructor trees. *)
          solve_symbolic e ctx base rest
      | Core.VRigid (x, []), Core.VRigid (y, []) when x = y -> None
      | Core.VRigid (x, []), Core.VRigid (y, []) when x >= base && y >= base ->
          if x > y then solve x (Core.VRigid (y, []))
          else solve y (Core.VRigid (x, []))
      | Core.VRigid (slot, []), value when slot >= base -> solve slot value
      | value, Core.VRigid (slot, []) when slot >= base -> solve slot value
      | Core.VCon (left, lhs), Core.VCon (right, rhs) when left = right -> (
          let info = Session.constructor_of e left in
          match Session.datatype_of e info.Core.datatype with
          | Some
              {
                Core.defined = true;
                Core.indices = 0;
                Core.record = true;
                Core.eta = true;
                Core.projections = [||];
                _;
              }
            when info.fields = 0 && lhs = [] && rhs = [] ->
              (* An empty eta record contributes no field equations.
                 Keep checking siblings, including rigid variables. *)
              solve_symbolic e ctx base rest
          | Some { Core.indices = 0; Core.record = false; _ }
            when List.length lhs = info.fields && List.length rhs = info.fields
            ->
              solve_symbolic e ctx base
                (List.rev_append
                   (Core.combine_values e.Session.core lhs rhs)
                   rest)
          | _ -> None)
      | _ -> None)

type indexed_equation = { slot : int; left : Core.value; right : Core.value }

(* Match shared constructor shapes over a fresh dependent equation telescope.
   For example, equality of two [top refl] indices relates the symbolic list
   head to the symbolic element via [refl]. Substitution records this relation
   before the actual endpoints make it look like a reflexive equation. *)
let dependent_equations e (original : Session.ctx) data parameters equations =
  let base = original.Context.level in
  let limit = base + 64 in
  let data_type =
    List.fold_left (Session.instantiate_pi e)
      (Core.global e.Session.core data).Core.type_value parameters
  in
  let rec open_indices ctx type_ indexed = function
    | [] -> Some (ctx, indexed)
    | (left, right) :: rest when ctx.Context.level < limit -> (
        match Core.force e.core type_ with
        | Core.VPi (binder, domain, closure) when not binder.Core.irrelevant ->
            let slot = ctx.level in
            let ctx = Session.bind e ctx "" binder domain in
            let type_ =
              Core.instantiate e.core closure (Core.VRigid (slot, []))
            in
            open_indices ctx type_ ({ slot; left; right } :: indexed) rest
        | _ -> None)
    | _ -> None
  in
  let expand ctx { slot; left; right } =
    let ( let* ) = Option.bind in
    let read value = Core.force e.core (Session.refresh e original value) in
    match
      (Context.slot_value e.Session.core ctx slot, read left, read right)
    with
    | Core.VRigid (same, []), Core.VCon (id, lhs), Core.VCon (other, rhs)
      when same = slot && id = other ->
        let info = Session.constructor_of e id in
        if
          info.Core.fields > limit - ctx.Context.level
          || List.length lhs <> info.fields
          || List.length rhs <> info.fields
        then None
        else
          let* data, arguments =
            match Core.force e.core (Context.slot_type ctx slot) with
            | Core.VDef (data, spine) when data = info.datatype ->
                Some (data, Session.arguments_of_spine e spine)
            | _ -> None
          in
          let* parameters, indices =
            match Session.datatype_of e data with
            | Some { Core.record = false; Core.parameters; Core.indices; _ } ->
                Some (parameters, indices)
            | _ -> None
          in
          let ctx, field_values, target =
            open_constructor e ctx id (Context.take parameters arguments)
          in
          let left = Context.drop parameters arguments in
          let* right =
            match Core.force e.core target with
            | Core.VDef (result, spine) when result = data ->
                Some
                  (Context.drop parameters (Session.arguments_of_spine e spine))
            | _ -> None
          in
          if List.length left <> indices || List.length right <> indices then
            None
          else
            let* ctx = solve_symbolic e ctx base (List.combine left right) in
            let value =
              Core.VCon
                ( id,
                  List.map
                    (fun value ->
                      let value = Core.force_operand e.Session.core value in
                      { Core.operand_raw = Session.refresh e ctx value })
                    field_values )
            in
            if
              Session.mentions e ctx slot value
              || not (checks_symbolic e ctx value (Context.slot_type ctx slot))
            then None
            else
              let fields =
                List.mapi
                  (fun i (left, right) ->
                    { slot = ctx.Context.level - 1 - i; left; right })
                  (Core.combine_values e.Session.core lhs rhs)
              in
              Some (Session.refine e ctx ~flexible:base slot value, fields)
    | _ -> Some (ctx, [])
  in
  let rec walk ctx all = function
    | [] -> Some (ctx, all)
    | equation :: rest -> (
        Core.tick e.core;
        match expand ctx equation with
        | None -> None
        | Some (ctx, fields) -> walk ctx (fields @ all) (fields @ rest))
  in
  match open_indices original data_type [] equations with
  | None -> None
  | Some (opened, initial) -> (
      match walk opened initial initial with
      | Some (ctx, all) when ctx != opened ->
          let residual = Array.make (ctx.Context.level - base) None in
          List.iter
            (fun ({ slot; _ } as equation) ->
              if Context.slot_bound ctx slot then
                residual.(slot - base) <- Some equation)
            all;
          let mapped right =
            Array.fold_left
              (fun env -> function
                | Some equation ->
                    {
                      Core.operand_raw =
                        (if right then equation.right else equation.left);
                    }
                    :: env
                | None ->
                    { Core.operand_raw = Core.VDef (Core.erased, []) } :: env)
              original.env residual
          in
          let lhs = mapped false and rhs = mapped true in
          let reconstructs { slot; left; right } =
            Core.tick e.core;
            let term =
              Session.quote e ctx (Context.slot_value e.Session.core ctx slot)
            in
            Core.convertible e.core original.level
              (Core.eval e.core lhs term)
              left
            && Core.convertible e.core original.level
                 (Core.eval e.core rhs term)
                 right
          in
          if List.for_all reconstructs all then
            Some
              (Array.to_list residual
              |> List.filter_map
                   (Option.map (fun equation -> (equation.left, equation.right)))
              )
          else None
      | _ -> None)

type outcome =
  | Excluded
  | Undecided of string
  | Refined of Session.ctx * Core.value
      (** The context after unification and the constructor applied to its fresh
          fields. *)

(* Parameters and indices can change the level, but the sort keeps its kind. *)
let datatype_sort_is e data matches =
  let rec sort level type_ =
    match Core.force e.Session.core type_ with
    | Core.VPi (_, _, closure) ->
        sort (level + 1)
          (Core.instantiate e.core closure (Core.VRigid (level, [])))
    | Core.VSort sort -> matches sort
    | _ -> false
  in
  sort 0 (Core.global e.core data).Core.type_value

(* What a split of [variable] would give for each constructor of its
   datatype: [None] when its type is not a defined datatype. This only
   unifies indices; it has no effect on the state. *)
let cases_of_type e (outer : Session.ctx) ~flexible type_ =
  match Core.force e.Session.core type_ with
  | Core.VDef (data, _) when Session.Ids.mem e.session.higher_inductive data ->
      None
  | Core.VDef (data, spine) -> (
      match Session.datatype_of e data with
      | Some info when info.Core.defined ->
          let arguments = Session.arguments_of_spine e spine in
          let parameters = Context.take info.parameters arguments in
          let indices = Context.drop info.parameters arguments in
          (* Agda's envSplitOnStrict permits deleting reflexive equations
             only while unifying the indices of this strict datatype. *)
          let strict =
            info.indices > 0
            && Options.two_level e.options
            && datatype_sort_is e data (function
                 | Core.VStrict _ | Core.VStrict_omega _ -> true
                 | _ -> false)
          in
          let case constructor =
            let fields = (Session.constructor_of e constructor).Core.fields in
            let ctx, values, type_ =
              open_constructor e outer constructor parameters
            in
            let outcome =
              match Core.force e.core type_ with
              | Core.VDef (_, spine) -> (
                  let targets =
                    Context.drop info.parameters
                      (Session.arguments_of_spine e spine)
                  in
                  let equations = List.combine indices targets in
                  let outcome =
                    (* An unindexed constructor needs no equation telescope. *)
                    match equations with
                    | [] -> Session.Unified ctx
                    | _ ->
                        unify_telescope ~fresh:outer.Context.level ~strict e ctx
                          ~flexible data parameters equations
                  in
                  let outcome =
                    match outcome with
                    | Session.Needs_generalization _ -> (
                        match
                          dependent_equations e ctx data parameters equations
                        with
                        | Some remaining -> (
                            match
                              unify_indices ~strict e ctx ~flexible remaining
                            with
                            | Session.Unified _ as solved -> solved
                            | _ -> outcome)
                        | None -> outcome)
                    | _ -> outcome
                  in
                  match
                    (* Any variable in scope may be determined by the
                       indices, also one bound around this definition: the
                       definition is a function of those as well. *)
                    outcome
                  with
                  | Session.Impossible -> Excluded
                  | Session.Stuck reason | Session.Needs_generalization reason
                    ->
                      Undecided reason
                  | Session.Unified ctx ->
                      let value =
                        List.fold_left (Core.apply e.core)
                          (Core.eval e.core [] (Core.Con constructor))
                          (Core.rev_values e.Session.core values [])
                      in
                      Refined (ctx, Session.refresh e ctx value))
              | _ -> raise (Core.Internal "constructor target")
            in
            (constructor, fields, outcome)
          in
          Some (data, Array.map case info.constructors)
      | _ -> None)
  | _ -> None

(* [IsOne i0] is empty: [i0] is never [i1]. Only that literal endpoint
   counts, since the algebra of the interval is not Boolean. *)
let is_one_empty e type_ =
  match Core.force e.Session.core type_ with
  | Core.VDef (id, [ Core.EApp face ]) when Session.builtin e "ISONE" = Some id
    -> (
      let face = Core.force_operand e.Session.core face in
      match Core.force e.core face with
      | Core.VDef (endpoint, []) -> Session.builtin e "IZERO" = Some endpoint
      | _ -> false)
  | _ -> false

let constructor_cases e (p : Session.problem) variable =
  cases_of_type e p.Session.ctx ~flexible:0 (Context.slot_type p.ctx variable)
