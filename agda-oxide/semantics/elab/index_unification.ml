include Index_fields

(* First-order unification of datatype indices over the flexible slots. *)
let rec unify_indices ?domain ?fresh ~strict e ctx ~flexible equations =
  match equations with
  | [] -> Session.Unified ctx
  | (left, right) :: rest -> (
      let read value =
        eta_index_variable e ctx
          (Core.force e.Session.core (Session.refresh e ctx value))
      in
      let left = read left in
      let right = read right in
      (* A stuck computation of an eta record can still determine a
         constructor's flexible fields. Compare its projections in the
         existing dependent field telescope. Never invert the computation. *)
      let expand id fields neutral =
        let info = Session.constructor_of e id in
        match Option.map (Core.force e.core) domain with
        | Some (Core.VDef (data, _))
          when data = info.Core.datatype
               && Core.eta_record e.core data
               && info.fields > 0
               && List.length fields = info.fields
               && Core.for_all_values e.Session.core
                    (function
                      | Core.VRigid (slot, []) -> slot >= flexible | _ -> false)
                    fields ->
            let record = Core.datatype_info e.core data in
            let rec project index values =
              if index = info.fields then Core.VCon (id, values)
              else (
                Core.tick e.core;
                let projection = record.Core.projections.(index) in
                if
                  Core.irrelevant_field record index
                  || Session.Ids.mem e.session.erased projection
                then neutral
                else
                  let field = Core.project e.core neutral index projection in
                  project (index + 1) ({ Core.operand_raw = field } :: values))
            in
            if Array.length record.projections = info.fields then project 0 []
            else neutral
        | _ -> neutral
      in
      let #(left, right) =
        match (left, right) with
        | Core.VCon (id, fields), Core.VBlocked (_, _, blocker)
          when blocker = Core.rigid ->
            #(left, expand id fields right)
        | Core.VBlocked (_, _, blocker), Core.VCon (id, fields)
          when blocker = Core.rigid ->
            #(expand id fields left, right)
        | _ -> #(left, right)
      in
      (* An equation that cannot be solved yet does not end the search: as
         Agda's unifier tries the later equations, a constructor clash
         among them still makes the constructor inapplicable. *)
      let blocked outcome =
        match unify_indices ~strict e ctx ~flexible rest with
        | Session.Impossible -> Session.Impossible
        | _ -> outcome
      in
      let undecided () =
        blocked
        @@ Session.Stuck
             (Printf.sprintf "%s ≟ %s" (Session.show e ctx left)
                (Session.show e ctx right))
      in
      let fits slot =
        match domain with
        | None -> true
        | Some expected when Options.sized_types e.options ->
            Core.convertible e.core ctx.Context.level
              (Context.slot_type ctx slot)
              expected
        | Some _ -> true
      in
      let solve slot value =
        let ctx =
          match fresh with
          | None -> ctx
          | Some first -> bind_forced_fields e ctx first slot value
        in
        let term = Core.quote e.core ctx.Context.level value in
        if Core.free_in (ctx.level - 1 - slot) term then
          if occurs_strongly_rigid e slot value then Session.Impossible
          else
            blocked
            @@ Session.Stuck
                 (Printf.sprintf "%s occurs in %s"
                    (Session.show e ctx (Core.VRigid (slot, [])))
                    (Session.show e ctx value))
        else if depends_through_types e ctx slot term then
          blocked
          @@ Session.Stuck
               (Printf.sprintf "%s depends on %s through a variable type"
                  (Session.show e ctx value)
                  (Session.show e ctx (Core.VRigid (slot, []))))
        else if not (Metas.usable_index_solution e ctx slot value) then
          blocked
          @@ Session.Stuck
               (Printf.sprintf "cannot use %s as a run-time solution for %s"
                  (Session.show e ctx value)
                  (Session.show e ctx (Core.VRigid (slot, []))))
        else
          unify_indices ~strict e
            (Session.refine e ctx ~flexible slot value)
            ~flexible rest
      in
      let refine_field slot field projection replacement compatible =
        let type_ = Core.force e.core (Context.slot_type ctx slot) in
        match type_ with
        | Core.VDef (data, _) -> (
            match Session.datatype_of e data with
            | Some
                {
                  Core.record = true;
                  Core.eta = true;
                  Core.projections;
                  Core.constructors;
                  Core.irrelevant;
                  _;
                }
              when field < Array.length projections
                   && projections.(field) = projection
                   && (not irrelevant.(field))
                   && compatible type_ ->
                let value = Context.slot_value e.Session.core ctx slot in
                let rec fields index reversed =
                  if index = Array.length projections then reversed
                  else (
                    Core.tick e.core;
                    let field_value =
                      if index = field then replacement
                      else if irrelevant.(index) then Core.VDef (Core.erased, [])
                      else Core.project e.core value index projections.(index)
                    in
                    fields (index + 1)
                      ({ Core.operand_raw = field_value } :: reversed))
                in
                let constructor = constructors.(0) in
                let rec replace remaining reversed = function
                  | head :: rest when remaining > 0 ->
                      Core.tick e.core;
                      replace (remaining - 1) (head :: reversed) rest
                  | _ :: rest ->
                      List.rev_append reversed
                        ({ Core.operand_raw = replacement } :: rest)
                  | [] -> raise (Core.Internal "refined record field")
                in
                let values =
                  match value with
                  | Core.VCon (id, current) when id = constructor ->
                      replace (Array.length projections - 1 - field) [] current
                  | _ -> fields 0 []
                in
                let value = Core.VCon (constructor, values) in
                (* Once every field is determined, the slot is a definition
                   and no longer an argument of new metavariables. *)
                let ctx =
                  Context.refine e.core ctx
                    ~keep_bound:(Session.mentions e ctx slot value)
                    ~flexible slot value
                in
                unify_indices ~strict e ctx ~flexible rest
            | _ -> undecided ())
        | _ -> undecided ()
      in
      let solve_field slot other field projection other_field other_projection
          replacement =
        refine_field slot field projection replacement @@ fun type_ ->
        if field = other_field && projection = other_projection then
          let other_type = Context.slot_type ctx other in
          Core.convertible e.core ctx.level type_ other_type
          || field = 0
             && same_first_field e ctx ~domain slot other projection type_
                  other_type
        else
          match product_field e ctx slot field projection with
          | None -> false
          | Some id ->
              product_field e ctx other other_field other_projection = Some id
      in
      (* A closed constructor fixes the first field independently of the
         remaining telescope. Rebuild the eta record so later projections
         retain their values at the refined types. *)
      let solve_first slot projection id replacement =
        refine_field slot 0 projection replacement @@ fun type_ ->
        let binder = Context.slot_binder ctx slot in
        let info = Session.constructor_of e id in
        (not
           (binder.Core.irrelevant || binder.erased
           || Session.Ids.mem e.session.erased projection
           || Session.Ids.mem e.session.erased id))
        && info.Core.fields = 0
        &&
        match Session.datatype_of e info.datatype with
        | Some { Core.record = false; Core.indices = 0; _ } -> (
            match
              Session.spine_type e type_
                (Context.slot_value e.Session.core ctx slot)
                [ Core.EProj (0, projection) ]
            with
            | Some field_type -> (
                match Core.force e.core field_type with
                | Core.VDef (data, _) when data = info.datatype ->
                    Option.fold ~none:true
                      ~some:(Core.convertible e.core ctx.level field_type)
                      domain
                | _ -> false)
            | None -> false)
        | _ -> false
      in
      (* An equation can determine a projection of an eta record without
         determining its other fields. Earlier projections may occur both
         in the solution and in the types of its free variables. *)
      let solve_projection slot field projection replacement =
        refine_field slot field projection replacement @@ fun type_ ->
        let binder = Context.slot_binder ctx slot in
        (not
           (binder.Core.erased || binder.irrelevant
           || Session.Ids.mem e.session.erased projection))
        &&
        match
          Session.spine_type e type_
            (Context.slot_value e.Session.core ctx slot)
            [ Core.EProj (field, projection) ]
        with
        | None -> false
        | Some expected ->
            let agrees = Core.convertible e.core ctx.level expected in
            Option.fold ~none:true ~some:agrees domain
            && (match (replacement, Core.force e.core expected) with
               | Core.VCon (id, fields), Core.VDef (data, spine) ->
                   let info = Session.constructor_of e id in
                   info.Core.datatype = data
                   && info.fields = List.length fields
                   && (not (Session.Ids.mem e.session.erased id))
                   && (not (Session.Ids.mem e.session.higher_inductive data))
                   &&
                   let arguments =
                     Context.take info.parameters
                       (Session.arguments_of_spine e spine)
                   in
                   List.length arguments = info.parameters
                   && agrees
                        (List.fold_left (Session.instantiate_pi e)
                           (Core.global e.core id).Core.type_value
                           (arguments @ Core.rev_values e.Session.core fields []))
               | _ ->
                   Option.fold ~none:false ~some:agrees
                     (Session.type_of e ctx replacement))
            &&
            let term = Core.quote e.core ctx.level replacement in
            (not
               (Session.term_has_meta e term
               || depends_through_types ~before_field:field e ctx slot term))
            && Metas.usable_index_solution ~expected e ctx slot replacement
      in
      (* In [point (base n) = f x], the type of [f] may end in
         [Carrier (base n)]. This projection precedes the point in
         the inner eta telescope. Check the codomain under a fresh
         variable and require both input and argument to be independent
         of [n]. Rebuild [base n] with its original carrier, then let
         [refine_field] retain the outer structure at the new point. *)
      let solve_point slot first second fn argument value =
        let live id =
          not
            (Session.Ids.mem e.session.erased id
            || Session.Ids.mem e.session.irrelevant id)
        in
        let accessible x =
          let b = Context.slot_binder ctx x in
          not (b.Core.erased || b.irrelevant)
        in
        let independent v =
          let t = Core.quote e.core ctx.level v in
          not (Session.term_has_meta e t || depends_through_types e ctx slot t)
        in
        let compatible carrier expected =
          match Core.force e.core (Context.slot_type ctx fn) with
          | Core.VPi
              ({ Core.erased = false; irrelevant = false; _ }, input, closure)
            ->
              let codomain =
                Core.instantiate e.core closure (Core.VRigid (ctx.level, []))
              in
              (match Core.force e.core codomain with
              | Core.VRigid (s, [ Core.EProj (0, c); Core.EProj (0, f) ]) ->
                  s = slot && c = carrier && f = first
              | _ -> false)
              && Core.convertible e.core (ctx.level + 1) expected codomain
              && Option.fold ~none:true
                   ~some:(Core.convertible e.core ctx.level expected)
                   domain
              && independent input
              && independent (Core.force_operand e.core argument)
              && Metas.usable_index_solution ~expected e ctx slot value
          | _ -> false
        in
        let parent = Context.slot_type ctx slot in
        let old = Context.slot_value e.core ctx slot in
        match
          ( old,
            Option.map (Core.force e.core)
              (Session.spine_type e parent old [ Core.EProj (0, first) ]) )
        with
        | Core.VRigid (owner, []), Some (Core.VDef (data, _) as ty)
          when owner = slot && accessible slot && accessible fn && live first
               && live second -> (
            match Session.datatype_of e data with
            | Some
                {
                  Core.record = true;
                  Core.eta = true;
                  Core.defined = true;
                  Core.projections = [| carrier; point |];
                  Core.constructors = [| pack |];
                  Core.irrelevant = [| false; false |];
                  _;
                }
              when point = second && live carrier && live pack ->
                let nested = Core.project e.core old 0 first in
                let saved = Core.project e.core nested 0 carrier in
                let base =
                  Core.VCon
                    ( pack,
                      [
                        { Core.operand_raw = value };
                        { Core.operand_raw = saved };
                      ] )
                in
                refine_field slot 0 first base (fun _ ->
                    Option.fold ~none:false ~some:(compatible carrier)
                      (Session.spine_type e ty nested [ Core.EProj (1, point) ]))
            | _ -> undecided ())
        | _ -> undecided ()
      in
      let reflexive () =
        if (not strict) && Options.without_k e.options then
          blocked
          @@ Session.Needs_generalization
               (Printf.sprintf
                  "cannot eliminate the reflexive equation %s = %s without K"
                  (Session.show e ctx left) (Session.show e ctx right))
        else unify_indices ~strict e ctx ~flexible rest
      in
      match (left, right) with
      | Core.VRigid (x, []), Core.VRigid (y, []) when x = y -> reflexive ()
      | Core.VRigid (x, []), Core.VRigid (y, [])
        when x >= flexible && y >= flexible ->
          let solve_left =
            if
              Options.erasure e.options && e.compile_time = 0
              && (Context.slot_binder ctx x).Core.erased
                 <> (Context.slot_binder ctx y).Core.erased
            then (Context.slot_binder ctx x).Core.erased
            else x > y
          in
          if solve_left && fits x then solve x right
          else if fits y then solve y left
          else if fits x then solve x right
          else undecided ()
      | ( (Core.VRigid (x, []) as variable),
          Core.VRigid (slot, [ Core.EProj (field, projection) ]) )
      | ( Core.VRigid (slot, [ Core.EProj (field, projection) ]),
          (Core.VRigid (x, []) as variable) )
        when slot >= flexible && x <> slot
             && (x < flexible
                || depends_through_types e ctx x
                     (Core.Var (ctx.level - 1 - slot))) ->
          solve_projection slot field projection variable
      | Core.VRigid (x, []), _ when x >= flexible && fits x -> solve x right
      | _, Core.VRigid (y, []) when y >= flexible && fits y -> solve y left
      | ( Core.VRigid (x, [ Core.EProj (field, projection) ]),
          Core.VRigid (y, [ Core.EProj (other_field, other_projection) ]) )
        when x <> y && max x y >= flexible ->
          if x > y then
            solve_field x y field projection other_field other_projection right
          else
            solve_field y x other_field other_projection field projection left
      | ( Core.VRigid (slot, [ Core.EProj (1, second); Core.EProj (0, first) ]),
          (Core.VRigid (fn, [ Core.EApp argument ]) as value) )
      | ( (Core.VRigid (fn, [ Core.EApp argument ]) as value),
          Core.VRigid (slot, [ Core.EProj (1, second); Core.EProj (0, first) ])
        )
        when slot >= flexible && slot <> fn ->
          solve_point slot first second fn argument value
      (* A field of a flexible eta record may be determined by two
         projections from a different slot. Keep the other record intact.
         [solve_projection] checks the field type and dependencies. *)
      | ( Core.VRigid (slot, [ Core.EProj (field, projection) ]),
          (Core.VRigid (other, [ Core.EProj (_, p); Core.EProj (_, q) ]) as
           value) )
      | ( (Core.VRigid (other, [ Core.EProj (_, p); Core.EProj (_, q) ]) as value),
          Core.VRigid (slot, [ Core.EProj (field, projection) ]) )
        when slot >= flexible && slot <> other
             &&
             let binder = Context.slot_binder ctx other in
             not
               (binder.Core.erased || binder.irrelevant
               || Session.Ids.mem e.session.erased p
               || Session.Ids.mem e.session.erased q
               || Session.Ids.mem e.session.irrelevant p
               || Session.Ids.mem e.session.irrelevant q) ->
          solve_projection slot field projection value
      | ( Core.VRigid (x, [ Core.EProj (0, projection) ]),
          (Core.VCon (id, []) as value) )
      | ( (Core.VCon (id, []) as value),
          Core.VRigid (x, [ Core.EProj (0, projection) ]) )
        when x >= flexible ->
          solve_first x projection id value
      | ( Core.VRigid (x, [ Core.EProj (field, projection) ]),
          (( Core.VBlocked _ | Core.VLit _ | Core.VDef _ | Core.VCon _
           | Core.VRigid (_, Core.EApp _ :: _) ) as value) )
      | ( (( Core.VBlocked _ | Core.VLit _ | Core.VDef _ | Core.VCon _
           | Core.VRigid (_, Core.EApp _ :: _) ) as value),
          Core.VRigid (x, [ Core.EProj (field, projection) ]) )
        when x >= flexible ->
          solve_projection x field projection value
      (* A partial constructor is a function. Only use disjointness and
         injectivity after both constructors have received all fields. *)
      | Core.VCon (left, left_fields), Core.VCon (right, right_fields)
        when List.length left_fields
             = (Session.constructor_of e left).Core.fields
             && List.length right_fields
                = (Session.constructor_of e right).Core.fields -> (
          if left <> right then Session.Impossible
          else if strict || not (Options.without_k e.options) then
            unify_indices ~strict e ctx ~flexible
              (List.rev_append
                 (Core.combine_values e.Session.core left_fields right_fields)
                 rest)
          else
            let info = Session.constructor_of e left in
            match
              ( Session.datatype_of e info.Core.datatype,
                Option.map (Core.force e.core) domain )
            with
            | ( Some { Core.record; Core.indices; _ },
                Some (Core.VDef (id, spine)) )
              when id = info.datatype
                   && (record
                      || indices > 0 && Sizes.active e
                         && Option.is_some info.index_fields) -> (
                (* Keep dependent record fields and sized constructor
                   fields at their equation types. A variable living at
                   a smaller size cannot be solved at a larger one. *)
                let parameters =
                  Context.take info.parameters
                    (Session.arguments_of_spine e spine)
                in
                let fields =
                  List.rev
                    (Core.combine_values e.Session.core left_fields right_fields)
                in
                match
                  unify_telescope ?index_fields:info.index_fields ~strict e ctx
                    ~flexible left parameters fields
                with
                | Session.Unified ctx ->
                    unify_indices ~strict e ctx ~flexible rest
                | Session.Impossible -> Session.Impossible
                | (Session.Stuck _ | Session.Needs_generalization _) as outcome
                  ->
                    blocked outcome)
            | Some { Core.indices; _ }, _
              when indices > 0 && Option.is_none info.index_fields -> (
                (* Field equations can expose a clash, but success alone
                   does not justify injectivity at a fixed index. Even a
                   nullary constructor such as [refl] needs its indices
                   checked in the dependent equation telescope. *)
                let equations =
                  constructor_equations e ctx left left_fields right_fields rest
                in
                match unify_indices ~strict e ctx ~flexible equations with
                | Session.Unified _ ->
                    Session.Needs_generalization
                      "cannot apply constructor injectivity without K"
                | outcome -> outcome)
            | _ ->
                unify_indices ~strict e ctx ~flexible
                  (constructor_equations e ctx left left_fields right_fields
                     rest))
      | Core.VLit left, Core.VLit right -> (
          if
            (* A text literal can be a slice of a longer string, so equal
             literals need not be structurally equal. A natural is a
             constructor form and is decided by injectivity. Equal strings,
             characters, or words are deleted as Agda does, which needs K. *)
            not (Core.equal_literals left right)
          then Session.Impossible
          else
            match left with
            | Core.Nat _ | Core.Wide_nat _ ->
                unify_indices ~strict e ctx ~flexible rest
            | Core.Text _ | Core.Character _ | Core.Word _ | Core.Float _
            | Core.Name _ | Core.Metavariable _ ->
                reflexive ())
      | ( Core.VLit ((Core.Nat _ | Core.Wide_nat _) as number),
          Core.VCon (constructor, fields) )
      | ( Core.VCon (constructor, fields),
          Core.VLit ((Core.Nat _ | Core.Wide_nat _) as number) ) -> (
          match (Session.builtin e "ZERO", Session.builtin e "SUC", fields) with
          | Some zero, _, [] when constructor = zero ->
              if Core.natural_zero number then
                unify_indices ~strict e ctx ~flexible rest
              else Session.Impossible
          | _, Some suc, [ field ] when constructor = suc ->
              if Core.natural_zero number then Session.Impossible
              else
                unify_indices ~strict e ctx ~flexible
                  (( Core.VLit (Core.natural_pred number),
                     Core.force_operand e.Session.core field )
                  :: rest)
          | _ -> Session.Impossible)
      | _ -> (
          let fallback () =
            if Core.convertible e.core ctx.level left right then reflexive ()
            else undecided ()
          in
          (* Agda's [StripSizeSuc]: [↑ u = ↑ v] is [u = v], and as
             [↑ ∞ = ∞], [↑ u = ∞] is [u = ∞]. *)
          let successor value =
            match (Session.builtin e "SIZESUC", value) with
            | Some suc, Core.VDef (id, [ Core.EApp argument ]) when id = suc ->
                let argument = Core.force_operand e.Session.core argument in
                Some argument
            | _ -> None
          in
          let infinity value =
            match (Session.builtin e "SIZEINF", value) with
            | Some inf, Core.VDef (id, []) -> id = inf
            | _ -> false
          in
          if not (Options.sized_types e.options) then fallback ()
          else
            match (successor left, successor right) with
            | Some left, Some right ->
                unify_indices ~strict e ctx ~flexible ((left, right) :: rest)
            | Some left, None when infinity right ->
                unify_indices ~strict e ctx ~flexible ((left, right) :: rest)
            | None, Some right when infinity left ->
                unify_indices ~strict e ctx ~flexible ((left, right) :: rest)
            | _ -> fallback ()))

(* After a blocked equation, inspect later domains in the symbolic
   telescope. Distinct constructors of [D i] clash even with [i]
   unknown. At a variable type [B], neither endpoint determines the
   datatype of the equation. *)
and unify_telescope ?fresh ?index_fields ~strict e ctx ~flexible data parameters
    equations =
  let rec comparable (ctx : Session.ctx) index solved type_ pending = function
    | [] -> List.rev pending
    | ((left, _) as pair) :: rest -> (
        Core.tick e.Session.core;
        match Core.force e.core type_ with
        | Core.VPi (_, domain, body) ->
            let pending =
              if index <= solved then pending
              else
                match Core.force e.core domain with
                | Core.VDef (id, _)
                  when Option.is_some (Session.datatype_of e id) ->
                    pair :: pending
                | _ -> pending
            in
            let value =
              if index < solved then Session.refresh e ctx left
              else Core.VRigid (ctx.Context.level + index - solved, [])
            in
            comparable ctx (index + 1) solved
              (Core.instantiate e.core body value)
              pending rest
        | _ -> raise (Core.Internal "index telescope arity"))
  in
  let telescope () =
    List.fold_left (Session.instantiate_pi e)
      (Core.global e.core data).Core.type_value parameters
  in
  let rec loop ctx solved type_ = function
    | [] -> Session.Unified ctx
    | [ _ ] as last when Option.is_none type_ ->
        unify_indices ?fresh ~strict e ctx ~flexible last
    | ((left, _) as pair) :: rest -> (
        let domain =
          Option.map
            (fun type_ ->
              match Core.force e.core type_ with
              | Core.VPi (_, domain, _) -> Session.refresh e ctx domain
              | _ -> raise (Core.Internal "index telescope domain"))
            type_
        in
        let outcome =
          match pair with
          | Core.VDef (l, _), Core.VDef (r, _)
            when l = Core.erased && r = Core.erased ->
              Session.Unified ctx
          | l, r
            when match index_fields with
                 | Some fields ->
                     fields.(Array.length fields - 1 - solved)
                     && Core.convertible e.core ctx.Context.level
                          (Session.refresh e ctx l) (Session.refresh e ctx r)
                 | None -> false ->
              Session.Unified ctx
          | _ -> unify_indices ?fresh ?domain ~strict e ctx ~flexible [ pair ]
        in
        match outcome with
        | Session.Unified ctx ->
            let type_ =
              Option.map
                (fun type_ -> Session.instantiate_pi e type_ left)
                type_
            in
            loop ctx (solved + 1) type_ rest
        | Session.Impossible -> Session.Impossible
        | (Session.Stuck _ | Session.Needs_generalization _) as blocked
          when rest = [] ->
            blocked
        | (Session.Stuck _ | Session.Needs_generalization _) as blocked -> (
            let later = comparable ctx 0 solved (telescope ()) [] equations in
            (* A final index independent of the blocked equation may
               determine a variable needed to reduce that equation.
               Keep both domain checks and the original split boundary. *)
            let retry =
              match (blocked, rest, later, type_, index_fields) with
              | Session.Stuck _, [ _ ], [ _ ], Some type_, None
                when not (Options.sized_types e.options) -> (
                  match Core.force e.core type_ with
                  | Core.VPi (_, _, { Core.body = Core.Pi (_, next, _); _ })
                    when not (Core.free_in 0 next) ->
                      Some (Session.instantiate_pi e type_ left)
                  | _ -> None)
              | _ -> None
            in
            match retry with
            | Some next -> (
                match loop ctx (solved + 1) (Some next) rest with
                | Session.Unified refined -> loop refined solved type_ [ pair ]
                | Session.Impossible -> Session.Impossible
                | _ -> blocked)
            | None -> (
                match unify_indices ~strict e ctx ~flexible later with
                | Session.Impossible -> Session.Impossible
                | _ -> blocked)))
  in
  (* Subtyping lets an endpoint inhabit a larger type than its own.
     Only a variable at the equation's exact type can be instantiated. *)
  let type_ =
    if
      equations <> []
      && (Options.sized_types e.options
         || ((not strict) && Options.without_k e.options))
    then Some (telescope ())
    else None
  in
  loop ctx 0 type_ equations
