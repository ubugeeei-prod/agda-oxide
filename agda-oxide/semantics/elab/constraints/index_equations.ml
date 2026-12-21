include Index_unification

let open_constructor e (outer : Session.ctx) constructor parameters =
  let fields = (Session.constructor_of e constructor).Term.fields in
  let rec open_fields ctx values type_ remaining =
    if remaining = 0 then (ctx, values, type_)
    else
      match Eval.force e.Session.core type_ with
      | Term.VPi (binder, domain, closure) ->
          let ctx, field =
            (* A proof is bound like any field, so a clause into Prop can
               match on it in turn. Its uses are checked as proofs. *)
            if binder.Term.irrelevant && not (Session.proposition e ctx domain)
            then
              (* Keep the checked field as evidence under the erased head.
                 A later implicit irrelevant argument may need this witness. *)
              let field =
                Term.VDef
                  ( Term.erased,
                    [
                      Term.EApp
                        {
                          Term.operand_raw = Term.VRigid (ctx.Context.level, []);
                        };
                    ] )
              in
              (Session.bind e ctx "" binder domain, field)
            else
              (Session.bind e ctx "" binder domain, Term.VRigid (ctx.level, []))
          in
          let type_ = Eval.instantiate e.core closure field in
          open_fields ctx
            ({ Term.operand_raw = field } :: values)
            type_ (remaining - 1)
      | _ -> raise (Term.Internal "constructor field telescope")
  in
  let type_ =
    List.fold_left (Session.instantiate_pi e)
      (Term.global e.core constructor).Term.type_value parameters
  in
  open_fields outer [] type_ fields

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

(* A symbolic index can be solved by substituting another index or by
   inverting an ordinary constructor, as in first-order unification.
   Same-index equations remain stuck. *)
let rec solve_symbolic (e : Session.state) (ctx : Session.ctx) base = function
  | [] -> Some ctx
  | (left, right) :: rest -> (
      Term.tick e.core;
      let read value = Eval.force e.core (Session.refresh e ctx value) in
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
      | Term.VCon (left, lhs), Term.VCon (right, rhs) when left = right -> (
          let info = Session.constructor_of e left in
          match Session.datatype_of e info.Term.datatype with
          | Some
              {
                Term.defined = true;
                Term.indices = 0;
                Term.record = true;
                Term.eta = true;
                Term.projections = [||];
                _;
              }
            when info.fields = 0 && lhs = [] && rhs = [] ->
              (* An empty eta record contributes no field equations.
                 Keep checking siblings, including rigid variables. *)
              solve_symbolic e ctx base rest
          | Some { Term.indices = 0; Term.record = false; _ }
            when List.length lhs = info.fields && List.length rhs = info.fields
            ->
              solve_symbolic e ctx base
                (List.rev_append (Eval.combine_values e.core lhs rhs) rest)
          | _ -> None)
      | _ -> None)

type indexed_equation = { slot : int; left : Term.value; right : Term.value }

(* Match shared constructor shapes over a fresh dependent equation telescope.
   For example, equality of two [top refl] indices relates the symbolic list
   head to the symbolic element via [refl]. Substitution records this relation
   before the actual endpoints make it look like a reflexive equation. *)
let dependent_equations (e : Session.state) (original : Session.ctx) data
    parameters equations =
  let base = original.Context.level in
  let limit = base + 64 in
  let data_type =
    List.fold_left (Session.instantiate_pi e)
      (Term.global e.core data).Term.type_value parameters
  in
  let rec open_indices ctx type_ indexed = function
    | [] -> Some (ctx, indexed)
    | (left, right) :: rest when ctx.Context.level < limit -> (
        match Eval.force e.core type_ with
        | Term.VPi (binder, domain, closure) when not binder.Term.irrelevant ->
            let slot = ctx.level in
            let ctx = Session.bind e ctx "" binder domain in
            let type_ =
              Eval.instantiate e.core closure (Term.VRigid (slot, []))
            in
            open_indices ctx type_ ({ slot; left; right } :: indexed) rest
        | _ -> None)
    | _ -> None
  in
  let expand ctx { slot; left; right } =
    let ( let* ) = Option.bind in
    let read value = Eval.force e.core (Session.refresh e original value) in
    match (Context.slot_value e.core ctx slot, read left, read right) with
    | Term.VRigid (same, []), Term.VCon (id, lhs), Term.VCon (other, rhs)
      when same = slot && id = other ->
        let info = Session.constructor_of e id in
        if
          info.Term.fields > limit - ctx.Context.level
          || List.length lhs <> info.fields
          || List.length rhs <> info.fields
        then None
        else
          let* data, arguments =
            match Eval.force e.core (Context.slot_type ctx slot) with
            | Term.VDef (data, spine) when data = info.datatype ->
                Some (data, Session.arguments_of_spine e spine)
            | _ -> None
          in
          let* parameters, indices =
            match Session.datatype_of e data with
            | Some { Term.record = false; Term.parameters; Term.indices; _ } ->
                Some (parameters, indices)
            | _ -> None
          in
          let ctx, field_values, target =
            open_constructor e ctx id (Context.take parameters arguments)
          in
          let left = Context.drop parameters arguments in
          let* right =
            match Eval.force e.core target with
            | Term.VDef (result, spine) when result = data ->
                Some
                  (Context.drop parameters (Session.arguments_of_spine e spine))
            | _ -> None
          in
          if List.length left <> indices || List.length right <> indices then
            None
          else
            let* ctx = solve_symbolic e ctx base (List.combine left right) in
            let value =
              Term.VCon
                ( id,
                  List.map
                    (fun value ->
                      let value = Eval.force_operand e.core value in
                      { Term.operand_raw = Session.refresh e ctx value })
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
                  (Eval.combine_values e.core lhs rhs)
              in
              Some (Session.refine e ctx ~flexible:base slot value, fields)
    | _ -> Some (ctx, [])
  in
  let rec walk ctx all = function
    | [] -> Some (ctx, all)
    | equation :: rest -> (
        Term.tick e.core;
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
                      Term.operand_raw =
                        (if right then equation.right else equation.left);
                    }
                    :: env
                | None ->
                    { Term.operand_raw = Term.VDef (Term.erased, []) } :: env)
              original.env residual
          in
          let lhs = mapped false and rhs = mapped true in
          let reconstructs { slot; left; right } =
            Term.tick e.core;
            let term =
              Session.quote e ctx (Context.slot_value e.core ctx slot)
            in
            Unify.convertible e.core original.level
              (Eval.eval e.core lhs term)
              left
            && Unify.convertible e.core original.level
                 (Eval.eval e.core rhs term)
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
  | Refined of Session.ctx * Term.value
      (** The context after unification and the constructor applied to its fresh
          fields. *)

(* Parameters and indices can change the level, but the sort keeps its kind. *)
let datatype_sort_is e data matches =
  let rec sort level type_ =
    match Eval.force e.Session.core type_ with
    | Term.VPi (_, _, closure) ->
        sort (level + 1)
          (Eval.instantiate e.core closure (Term.VRigid (level, [])))
    | Term.VSort sort -> matches sort
    | _ -> false
  in
  sort 0 (Term.global e.core data).Term.type_value

(* What a split of [variable] would give for each constructor of its
   datatype: [None] when its type is not a defined datatype. This only
   unifies indices; it has no effect on the state. *)
let with_cases (e : Session.state) (outer : Session.ctx) ~flexible type_
    (visit @ local) =
  match Eval.force e.core type_ with
  | Term.VDef (data, _) when Session.Ids.mem e.session.higher_inductive data ->
      None
  | Term.VDef (data, spine) -> (
      match Session.datatype_of e data with
      | Some info when info.Term.defined ->
          let arguments = Session.arguments_of_spine e spine in
          let parameters = Context.take info.parameters arguments in
          let indices = Context.drop info.parameters arguments in
          (* Agda's envSplitOnStrict permits deleting reflexive equations
             only while unifying the indices of this strict datatype. *)
          let strict =
            info.indices > 0
            && Options.two_level e.options
            && datatype_sort_is e data (function
                 | Term.VStrict _ | Term.VStrict_omega _ -> true
                 | _ -> false)
          in
          let case constructor =
            let fields = (Session.constructor_of e constructor).Term.fields in
            let ctx, values, type_ =
              open_constructor e outer constructor parameters
            in
            let outcome =
              match Eval.force e.core type_ with
              | Term.VDef (_, spine) -> (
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
                        unify_telescope ~fresh:outer.level ~strict e ctx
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
                        List.fold_left (Eval.apply e.core)
                          (Eval.eval e.core [] (Term.Con constructor))
                          (Eval.rev_values e.core values [])
                      in
                      Refined (ctx, Session.refresh e ctx value))
              | _ -> raise (Term.Internal "constructor target")
            in
            (constructor, fields, outcome)
          in
          Some (visit data case info.constructors)
      | _ -> None)
  | _ -> None

let cases_of_type e outer ~flexible type_ =
  with_cases e outer ~flexible type_ @@ fun data case constructors ->
  (data, Array.map case constructors)

(* [IsOne i0] is empty: [i0] is never [i1]. Only that literal endpoint
   counts, since the algebra of the interval is not Boolean. *)
let is_one_empty (e : Session.state) type_ =
  match Eval.force e.core type_ with
  | Term.VDef (id, [ Term.EApp face ]) when Session.builtin e "ISONE" = Some id
    -> (
      let face = Eval.force_operand e.core face in
      match Eval.force e.core face with
      | Term.VDef (endpoint, []) -> Session.builtin e "IZERO" = Some endpoint
      | _ -> false)
  | _ -> false

let constructor_cases e (p : Session.problem) variable =
  cases_of_type e p.ctx ~flexible:0 (Context.slot_type p.ctx variable)
