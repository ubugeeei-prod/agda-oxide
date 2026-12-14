let constructor_equations e ctx id left right rest =
  let index_fields =
    Option.value ~default:[||] (Session.constructor_of e id).Core.index_fields
  in
  let fields = Array.length index_fields in
  let certified =
    fields > 0 && List.length left = fields && List.length right = fields
  in
  let rec equations index pending left right =
    match (left, right) with
    | [], [] -> pending
    | ( { Core.operand_raw = Core.VDef (l, _) } :: ls,
        { Core.operand_raw = Core.VDef (r, _) } :: rs )
      when l = Core.erased && r = Core.erased ->
        (* Irrelevant evidence contributes no index equation. Retain
           relevant fields even when they are definitionally equal. *)
        equations (index + 1) pending ls rs
    | l :: ls, r :: rs ->
        let l = Core.force_operand e.Session.core l in
        let r = Core.force_operand e.Session.core r in
        let pending =
          if
            certified && index_fields.(index)
            && Core.convertible e.Session.core ctx.Context.level
                 (Session.refresh e ctx l) (Session.refresh e ctx r)
          then pending
          else (l, r) :: pending
        in
        equations (index + 1) pending ls rs
    | _ -> raise (Core.Internal "constructor equation arity")
  in
  equations 0 rest
    (Core.observed_fields e.Session.core left)
    (Core.observed_fields e.Session.core right)

(* [λ x → F x] is the same index as [F]. Contract only a variable whose
   entire spine applies it to the fresh binders in their original order. *)
let eta_index_variable e ctx value =
  let rec binders level = function
    | Core.EApp { Core.operand_raw = Core.VRigid (slot, []) } :: rest
      when level > ctx.Context.level && slot = level - 1 ->
        Core.tick e.Session.core;
        binders (level - 1) rest
    | [] -> level = ctx.level
    | _ -> false
  in
  let rec open_lambdas level = function
    (* Contracting an erased binder could hide an unrestricted use of
       the argument before checking the proposed solution. *)
    | Core.VLam ({ Core.erased = false; _ }, closure) ->
        Core.tick e.core;
        let body = Core.instantiate e.core closure (Core.VRigid (level, [])) in
        open_lambdas (level + 1) (Core.force e.core body)
    | Core.VRigid (slot, spine)
      when slot < ctx.level
           && binders level (Core.observed_spine e.Session.core spine) ->
        Core.VRigid (slot, [])
    | _ -> value
  in
  match value with Core.VLam _ -> open_lambdas ctx.level value | _ -> value

(* Whether [slot] occurs strongly rigidly in a constructor-headed [value]:
   reached from the root through fully applied constructors of inductive
   datatypes alone. Only such an occurrence makes [x = c …] a cycle, since a
   solution would then be a proper part of itself. An occurrence under a
   stuck application, a projection, a lambda, or a metavariable can vanish
   once that part computes: [n = suc (pred n)] holds for [n = 1]. Record
   constructors are not followed, so an equation through one stays
   undecided. Irrelevant fields are the erased value and mention no slot.
   [force] puts each value in weak-head normal form first, like Agda's
   [forceNotFree] before its cycle rule. This is [rigid?] of [Occurs] in
   indices.agda, whose [true] answers [decided-cycle] proves sound. *)
let occurs_strongly_rigid e slot value =
  let under_constructor value =
    match Core.force e.Session.core value with
    | Core.VCon (id, fields) -> (
        let info = Session.constructor_of e id in
        match Session.datatype_of e info.Core.datatype with
        | Some { Core.record = false; _ } when List.length fields = info.fields
          ->
            Some fields
        | _ -> None)
    | _ -> None
  in
  let rec rigid value =
    Core.tick e.core;
    match Core.force e.core value with
    | Core.VRigid (x, []) -> x = slot
    | value -> (
        match under_constructor value with
        | Some fields -> Core.exists_value e.Session.core rigid fields
        | None -> false)
  in
  match under_constructor value with
  | Some fields -> Core.exists_value e.Session.core rigid fields
  | None -> false

(* A different projection can supply a field of a simple product. Check the
   whole constructor telescope so replacing that field cannot change a later
   field's type. Restrict this case to relevant, unerased global field types
   and parameterless records with eta. *)
let product_field e ctx slot field projection =
  let binder = Context.slot_binder ctx slot in
  if binder.Core.irrelevant || binder.erased then None
  else
    match Core.force e.Session.core (Context.slot_type ctx slot) with
    | Core.VDef (data, []) -> (
        match Session.datatype_of e data with
        | Some
            {
              Core.record = true;
              Core.eta = true;
              Core.projections;
              Core.constructors = [| constructor |];
              _;
            }
          when field < Array.length projections
               && projections.(field) = projection ->
            let rec domain i selected = function
              | Core.Pi
                  ( { Core.irrelevant = false; Core.erased = false; _ },
                    Core.Def id,
                    rest ) ->
                  Core.tick e.core;
                  domain (i + 1) (if i = field then Some id else selected) rest
              | Core.Def result
                when result = data && i = Array.length projections ->
                  selected
              | _ -> None
            in
            domain 0 None (Core.global e.core constructor).Core.type_
        | _ -> None)
    | _ -> None

(* Substitution must leave a telescope that can be put in dependency
   order. For example, solving [A := F x] is circular when [x : A].
   Follow the current types, since earlier refinements may already
   have changed dependencies. Queue each level at most once. *)
let depends_through_types ?(before_field = 0) e (ctx : Session.ctx) slot term =
  match term with
  | Core.Con _ | Core.Def _ | Core.Lit _ | Core.Meta _ -> false
  | _ ->
      let seen = Array.make ctx.Context.level false in
      let pending = Stack.create () in
      let enqueue level =
        if not seen.(level) then (
          seen.(level) <- true;
          Stack.push level pending)
      in
      let visit term =
        Context.iter_free_levels ~record_slot:slot ~before_field ctx.level
          enqueue term
      in
      visit term;
      let types = Array.of_list ctx.types in
      while (not seen.(slot)) && not (Stack.is_empty pending) do
        Core.tick e.Session.core;
        let level = Stack.pop pending in
        visit (Core.quote e.core ctx.level types.(ctx.level - 1 - level))
      done;
      seen.(slot)

(* Two instances of an eta record can have the same first field type
   and different families for the remaining fields. Project each type
   at its own parameters. No earlier field is needed for this domain. *)
let same_first_field e ctx ~domain slot other projection left right =
  let relevant slot =
    let binder = Context.slot_binder ctx slot in
    not (binder.Core.irrelevant || binder.erased)
  in
  match (left, Core.force e.Session.core right) with
  | Core.VDef (data, _), Core.VDef (other_data, _)
    when data = other_data && relevant slot && relevant other
         && not (Session.Ids.mem e.session.erased projection) -> (
      let field_type slot type_ =
        Session.spine_type e type_
          (Context.slot_value e.Session.core ctx slot)
          [ Core.EProj (0, projection) ]
      in
      match (field_type slot left, field_type other right) with
      | Some a, Some b ->
          Core.convertible e.core ctx.Context.level a b
          && Option.fold ~none:true
               ~some:(Core.convertible e.core ctx.level a)
               domain
          && not
               (depends_through_types e ctx slot
                  (Core.Var (ctx.level - 1 - other)))
      | _ -> false)
  | _ -> false

(* A fresh constructor field may be bound by the pattern of a run-time
   index instead of its erased declaration. For both data and record
   constructors, only a full application exposes its run-time fields.
   Record eta does not affect a field supplied by a constructor. *)
let bind_forced_fields e (ctx : Session.ctx) fresh slot solution =
  let rec erased_field count (binders : Core.binder list) =
    match binders with
    | binder :: rest when count > 0 ->
        binder.Core.erased || erased_field (count - 1) rest
    | _ -> false
  in
  if
    slot >= fresh
    || (not (Options.erasure e.Session.options))
    || e.compile_time > 0 || (Context.slot_binder ctx slot).Core.erased
    || not (erased_field (ctx.Context.level - fresh) ctx.binders)
  then ctx
  else
    let forced = Array.make (ctx.level - fresh) false in
    let changed = ref false in
    let rec visit value =
      Core.tick e.core;
      match Core.force e.core value with
      | Core.VRigid (level, [])
        when level >= fresh && (Context.slot_binder ctx level).Core.erased ->
          forced.(level - fresh) <- true;
          changed := true
      | Core.VCon (id, values) ->
          let info = Session.constructor_of e id in
          if
            List.length values = info.Core.fields
            && (not (Session.Ids.mem e.session.higher_inductive info.datatype))
            && not (Session.Ids.mem e.session.erased id)
          then
            fields info.parameters (Core.global e.core id).Core.type_
              (List.rev values)
      | _ -> ()
    and fields skip type_ values =
      match (type_, values) with
      | Core.Pi (_, _, body), _ when skip > 0 -> fields (skip - 1) body values
      | Core.Pi (binder, _, body), value :: rest ->
          if not (binder.Core.erased || binder.irrelevant) then
            visit (Core.force_operand e.Session.core value);
          fields 0 body rest
      | _ -> ()
    in
    visit solution;
    if not !changed then ctx
    else
      let binders =
        List.mapi
          (fun i (binder : Core.binder) ->
            let level = ctx.level - i - 1 in
            if level >= fresh && forced.(level - fresh) then
              { binder with Core.erased = false }
            else binder)
          ctx.binders
      in
      { ctx with Context.binders }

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

let direct_argument (p : Session.problem) variable =
  match p.Session.exposed with
  | latest :: _ ->
      variable = latest.Session.exposed_slot && variable = p.ctx.level - 1
  | [] -> false

(* Restrict every earlier coordinate independently. A function path
   exposes its interval directly. A constructor coordinate stays inside
   an exposed argument, including a field of a pair or of a line. *)
let compatible_boundaries e (p : Session.problem) variable =
  let exposed slot arg =
    Core.tick e.Session.core;
    arg.Session.exposed_slot = slot
    || Session.mentions e p.Session.ctx slot
         (Context.slot_value e.Session.core p.ctx arg.exposed_slot)
  in
  match p.boundaries with
  | [] -> true
  | [ { Session.interval_slot; Session.abstracted_at = None; _ } ]
    when direct_argument p variable ->
      List.exists (exposed interval_slot) p.exposed
  | [ _ ] | [ _; _ ] -> (
      match p.exposed with
      | latest :: _ when variable > latest.Session.exposed_slot ->
          List.for_all
            (fun boundary ->
              boundary.Session.abstracted_at = None
              && exposed boundary.interval_slot latest)
            p.boundaries
      | _ -> false)
  | _ -> false

(* An ordinary line can apply a projected function field. Keep
   square corners restricted to unprojected fields. *)
let field_access ~corner = function
  | [] -> true
  | [ Core.EProj _ ] -> not corner
  | _ -> false

(* Check the same rigid boundary at declaration time and on a
   direct split. Coordinates start at [limit] and are never fields.
   A corner can map its argument through an earlier parameter. *)
let applied_field e ~corner ~first ~limit slot arg =
  let field = function
    | Core.VRigid (k, []) -> first <= k && k < limit
    | _ -> false
  in
  first <= slot && slot < limit
  &&
  match arg with
  | Core.VRigid (param, (_ :: _ as args)) when corner && param < first ->
      List.for_all
        (function
          | Core.EApp v ->
              let v = Core.force_operand e.Session.core v in
              Core.tick e.Session.core;
              field v
          | Core.EProj _ -> false)
        args
  | _ -> field arg

(* A corner inside a square family may only use the fields of the
   square itself, never applications, parameters or coordinates. *)
let square_fields e ~first ~limit args =
  Core.for_all_values e.Session.core
    (fun arg ->
      Core.tick e.Session.core;
      match Core.force e.core arg with
      | Core.VRigid (slot, []) -> first <= slot && slot < limit
      | _ -> false)
    args

(* A moving side uses an earlier line at the fresh coordinate of
   the square, in either direction. *)
let line_side e data ~first ~limit value =
  match Core.path_constructor e.Session.core (Core.force e.core value) with
  | Some (id, point :: args, Core.Line_faces _) -> (
      let line = Session.constructor_of e id in
      line.Core.datatype = data
      && List.compare_length_with args line.fields = 0
      && square_fields e ~first ~limit args
      &&
      match Core.force e.core (Core.force_operand e.Session.core point) with
      | Core.VRigid (i, []) -> i = limit
      | point -> (
          match Core.interval_view e.core point with
          | Core.Interval_complement (Core.VRigid (i, [])) -> i = limit
          | _ -> false))
  | _ -> false

(* Use the same point and path arguments to build a split and to
   replay its branches at the boundary of a function-valued field. *)
let path_cases e (outer : Session.ctx) token ~direct data spine =
  let info = Core.datatype_info e.Session.core data in
  let arguments = Session.arguments_of_spine e spine in
  let parameters, indices =
    if info.Core.indices = 0 then (arguments, [])
    else
      ( Context.take info.parameters arguments,
        Context.drop info.parameters arguments )
  in
  (* The point and every open cell must refine the same scrutinee.
     Open coordinates before refreshing the path, so its endpoint
     applications also see the substitution for the indices. *)
  let refine_case constructor (inner : Session.ctx) value target =
    let outcome =
      if info.indices = 0 then Refined (inner, value)
      else
        match Core.force e.core target with
        | Core.VDef (id, spine) when id = data -> (
            let targets =
              Context.drop info.parameters (Session.arguments_of_spine e spine)
            in
            let equations = List.combine indices targets in
            match
              unify_telescope ~fresh:outer.Context.level ~strict:false e inner
                ~flexible:0 data parameters equations
            with
            | Session.Impossible -> Excluded
            | Session.Stuck reason | Session.Needs_generalization reason ->
                Undecided reason
            | Session.Unified ctx -> Refined (ctx, Session.refresh e ctx value))
        | _ -> raise (Core.Internal "indexed path target")
    in
    (constructor, inner.Context.level - outer.level, outcome)
  in
  let case constructor =
    let fields = (Session.constructor_of e constructor).Core.fields in
    let ctx, values, result = open_constructor e outer constructor parameters in
    let value = Core.VCon (constructor, values) in
    match Session.path_type e result with
    | None -> refine_case constructor ctx value result
    | Some (level, family, x, y) -> (
        let fresh = function
          | Core.VRigid (slot, []) ->
              slot >= outer.level && slot < ctx.Context.level
          | _ -> false
        in
        (* A closed cell's faces have already been restricted to
               earlier constructors at declaration time. *)
        let closed = direct && fields = 0 && parameters = [] in
        let face value = closed || fresh value in
        let endpoint ~corner value =
          match Core.observed e.Session.core value with
          | Core.VCon (id, values) ->
              (direct || (not corner)
              || (fields = 0 && parameters = [] && values = []))
              && (Session.constructor_of e id).Core.datatype = data
          (* A parameter mapping a field to a nullary constructor
             can specialize a previously checked square corner. *)
          | Core.VRigid
              (slot, [ Core.EApp { Core.operand_raw = Core.VCon (_, []) } ])
            when direct && corner ->
              outer.level <= slot && slot < ctx.level
          | Core.VRigid (slot, Core.EApp arg :: projections)
            when direct && field_access ~corner projections ->
              let arg = Core.force_operand e.Session.core arg in
              applied_field e ~corner ~first:outer.level ~limit:ctx.level slot
                arg
          | value ->
              face value
              || direct && corner
                 && line_side e data ~first:outer.level ~limit:ctx.level value
        in
        let refuse () =
          Session.unsupported e token
            "pattern matching on higher inductive types"
        in
        let apply =
          match Session.builtin e "PATHAPPLY" with
          | Some id -> id
          | None -> raise (Core.Internal "missing path application")
        in
        let open_path (ctx : Session.ctx) value level family x y =
          let point = Core.VRigid (ctx.Context.level, []) in
          let ctx =
            Session.bind e ctx "" (Core.explicit "")
              (Session.interval_type e token)
          in
          let value =
            Core.apply_global e.core apply [ level; family; x; y; value; point ]
          in
          (ctx, value, Core.force e.core (Core.apply e.core family point))
        in
        let inner, value, target = open_path ctx value level family x y in
        let finish (inner : Session.ctx) value = function
          | Core.VDef (id, _) as target when id = data ->
              refine_case constructor inner value target
          | _ -> refuse ()
        in
        match target with
        | Core.VPi (binder, domain, body) when direct ->
            let arg = Core.VRigid (inner.Context.level, []) in
            let ctx = Session.bind e inner binder.Core.name binder domain in
            finish ctx
              (Core.apply e.core value arg)
              (Core.force e.core (Core.instantiate e.core body arg))
        | _ -> (
            match Session.path_type e target with
            | None ->
                if not (endpoint ~corner:false x && endpoint ~corner:false y)
                then refuse ();
                finish inner value target
            | Some (level, family, a, b) -> (
                let inner, value, target =
                  open_path inner value level family a b
                in
                match Session.path_type e target with
                | Some (level, family, c, d)
                  when direct && fields = 0 && parameters <> []
                       && info.indices = 0 ->
                    (* Fieldless cubes with parameters were checked against
                       earlier constructors at declaration. Replay just the
                       third coordinate and demand the datatype immediately.
                       The split checks both boundaries of all three axes. *)
                    let inner, value, target =
                      open_path inner value level family c d
                    in
                    finish inner value target
                | None
                  when (not direct) && info.indices = 0 && fresh x && fresh y
                       && fresh a && fresh b ->
                    (* A homogeneous square inside a constructor field.
                       All four sides come from this split's own fields.
                       Restricting either coordinate rebuilds the outer
                       constructor before the owner checks that face. *)
                    finish inner value target
                | other
                  when (direct || (fields = 0 && parameters = []))
                       && endpoint ~corner:true a && endpoint ~corner:true b
                  -> (
                    match other with
                    | None -> finish inner value target
                    | Some _ ->
                        if not (face x && face y && face a && face b) then
                          refuse ();
                        (* Further faces come from fields or closed constant paths. *)
                        let rec higher inner value target =
                          Core.tick e.core;
                          match Session.path_type e target with
                          | None -> finish inner value target
                          | Some (level, family, c, d) ->
                              if not (face c && face d) then refuse ();
                              let inner, value, target =
                                open_path inner value level family c d
                              in
                              higher inner value target
                        in
                        higher inner value target)
                | None when info.indices > 0 -> (
                    (* A square above a different index contributes no
                       boundaries to this split. Refuse every other outcome,
                       including a blocked index comparison. *)
                    match finish inner value target with
                    | (_, _, Excluded) as impossible -> impossible
                    | _ -> refuse ())
                | _ -> refuse ())))
  in
  Array.map case info.constructors

(* Split the newest argument or a field of its refined constructor.
   Keep the path application so that restricting an interval computes
   its face. Index unification and emptiness never use this split. *)
let recursive_path_cases e (p : Session.problem) variable token =
  match
    Core.force e.Session.core (Context.slot_type p.Session.ctx variable)
  with
  | Core.VDef (data, spine)
    when Session.Ids.mem e.session.higher_inductive data
         && Options.cubical e.options = `Full
         && compatible_boundaries e p variable
         && (direct_argument p variable
            ||
            match p.exposed with
            | latest :: _ when variable > latest.Session.exposed_slot -> (
                match
                  Context.slot_value e.Session.core p.ctx latest.exposed_slot
                with
                | Core.VCon _ as point ->
                    Session.mentions e p.ctx variable point
                | value -> (
                    match Core.path_constructor e.core value with
                    | Some (_, _, Core.Line_faces _) ->
                        Session.mentions e p.ctx variable value
                    | _ -> false))
            | _ -> false) ->
      Some
        ( data,
          path_cases e p.ctx token
            ~direct:(direct_argument p variable)
            data spine )
  | _ -> None

(* Whether a constructor gives no value of the type it is tried for. Either
   its indices cannot be those of the type, or it is the constructor of a
   record with eta-equality one of whose fields has no value: a value of the
   record would give a value of that field. *)
let rec excluded ?(depth = 0) e (p : Session.problem) data (_, fields, outcome)
    =
  match outcome with
  | Excluded -> true
  | Undecided _ -> false
  | Refined (ctx, _) -> (
      match Session.datatype_of e data with
      | Some info when info.Core.record && info.eta ->
          (* An unfinished field search cannot refute an absurd pattern.
             A fieldless record needs no further descent. *)
          if depth >= 32 && fields > 0 then
            raise (Core.Resource_exhausted Core.Depth);
          let rec any slot =
            slot < p.Session.ctx.level + fields
            && (uninhabited ~depth:(depth + 1) e { p with Session.ctx } slot
               || any (slot + 1))
          in
          any p.ctx.level
      | _ -> false)

and uninhabited ?(depth = 0) e (p : Session.problem) variable =
  match constructor_cases e p variable with
  | None -> is_one_empty e (Context.slot_type p.Session.ctx variable)
  | Some (data, cases) -> Array.for_all (excluded ~depth e p data) cases
