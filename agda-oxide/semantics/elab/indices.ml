open Core
open Context
open Session

let constructor_equations e ctx id left right rest =
  let index_fields =
    Option.value ~default:[||] (constructor_of e id).index_fields
  in
  let fields = Array.length index_fields in
  let certified =
    fields > 0 && List.length left = fields && List.length right = fields
  in
  let rec equations index pending left right =
    match (left, right) with
    | [], [] -> pending
    | VDef (l, _) :: ls, VDef (r, _) :: rs
      when l = Core.erased && r = Core.erased ->
        (* Irrelevant evidence contributes no index equation. Retain
           relevant fields even when they are definitionally equal. *)
        equations (index + 1) pending ls rs
    | l :: ls, r :: rs ->
        let pending =
          if
            certified && index_fields.(index)
            && Core.convertible e.core ctx.level (refresh e ctx l)
                 (refresh e ctx r)
          then pending
          else (l, r) :: pending
        in
        equations (index + 1) pending ls rs
    | _ -> raise (Internal "constructor equation arity")
  in
  equations 0 rest left right

(* [λ x → F x] is the same index as [F]. Contract only a variable whose
   entire spine applies it to the fresh binders in their original order. *)
let eta_index_variable e ctx value =
  let rec binders level = function
    | EApp (VRigid (slot, [])) :: rest
      when level > ctx.level && slot = level - 1 ->
        Core.tick e.core;
        binders (level - 1) rest
    | [] -> level = ctx.level
    | _ -> false
  in
  let rec open_lambdas level = function
    (* Contracting an erased binder could hide an unrestricted use of
       the argument before checking the proposed solution. *)
    | VLam ({ erased = false; _ }, closure) ->
        Core.tick e.core;
        let body = Core.instantiate e.core closure (VRigid (level, [])) in
        open_lambdas (level + 1) (Core.force e.core body)
    | VRigid (slot, spine) when slot < ctx.level && binders level spine ->
        VRigid (slot, [])
    | _ -> value
  in
  match value with VLam _ -> open_lambdas ctx.level value | _ -> value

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
    match Core.force e.core value with
    | VCon (id, fields) -> (
        let info = constructor_of e id in
        match datatype_of e info.datatype with
        | Some { record = false; _ } when List.length fields = info.fields ->
            Some fields
        | _ -> None)
    | _ -> None
  in
  let rec rigid value =
    Core.tick e.core;
    match Core.force e.core value with
    | VRigid (x, []) -> x = slot
    | value -> (
        match under_constructor value with
        | Some fields -> List.exists rigid fields
        | None -> false)
  in
  match under_constructor value with
  | Some fields -> List.exists rigid fields
  | None -> false

(* A different projection can supply a field of a simple product. Check the
   whole constructor telescope so replacing that field cannot change a later
   field's type. Restrict this case to relevant, unerased global field types
   and parameterless records with eta. *)
let product_field e ctx slot field projection =
  let binder = slot_binder ctx slot in
  if binder.irrelevant || binder.erased then None
  else
    match Core.force e.core (slot_type ctx slot) with
    | VDef (data, []) -> (
        match datatype_of e data with
        | Some
            {
              record = true;
              eta = true;
              projections;
              constructors = [| constructor |];
              _;
            }
          when field < Array.length projections
               && projections.(field) = projection ->
            let rec domain i selected = function
              | Pi ({ irrelevant = false; erased = false; _ }, Def id, rest) ->
                  Core.tick e.core;
                  domain (i + 1) (if i = field then Some id else selected) rest
              | Def result when result = data && i = Array.length projections ->
                  selected
              | _ -> None
            in
            domain 0 None (Core.global e.core constructor).type_
        | _ -> None)
    | _ -> None

(* Substitution must leave a telescope that can be put in dependency
   order. For example, solving [A := F x] is circular when [x : A].
   Follow the current types, since earlier refinements may already
   have changed dependencies. Queue each level at most once. *)
let depends_through_types ?(before_field = 0) e (ctx : ctx) slot term =
  match term with
  | Con _ | Def _ | Lit _ | Meta _ -> false
  | _ ->
      let seen = Array.make ctx.level false in
      let pending = Stack.create () in
      let enqueue level =
        if not seen.(level) then (
          seen.(level) <- true;
          Stack.push level pending)
      in
      let visit term =
        iter_free_levels ~record_slot:slot ~before_field ctx.level enqueue term
      in
      visit term;
      let types = Array.of_list ctx.types in
      while (not seen.(slot)) && not (Stack.is_empty pending) do
        Core.tick e.core;
        let level = Stack.pop pending in
        visit (Core.quote e.core ctx.level types.(ctx.level - 1 - level))
      done;
      seen.(slot)

(* Two instances of an eta record can have the same first field type
   and different families for the remaining fields. Project each type
   at its own parameters. No earlier field is needed for this domain. *)
let same_first_field e ctx ~domain slot other projection left right =
  let relevant slot =
    let binder = slot_binder ctx slot in
    not (binder.irrelevant || binder.erased)
  in
  match (left, Core.force e.core right) with
  | VDef (data, _), VDef (other_data, _)
    when data = other_data && relevant slot && relevant other
         && not (Ids.mem e.session.erased projection) -> (
      let field_type slot type_ =
        Session.spine_type e type_ (slot_value ctx slot)
          [ EProj (0, projection) ]
      in
      match (field_type slot left, field_type other right) with
      | Some a, Some b ->
          Core.convertible e.core ctx.level a b
          && Option.fold ~none:true
               ~some:(Core.convertible e.core ctx.level a)
               domain
          && not
               (depends_through_types e ctx slot (Var (ctx.level - 1 - other)))
      | _ -> false)
  | _ -> false

(* A fresh constructor field may be bound by the pattern of a run-time
   index instead of its erased declaration. For both data and record
   constructors, only a full application exposes its run-time fields.
   Record eta does not affect a field supplied by a constructor. *)
let bind_forced_fields e (ctx : ctx) fresh slot solution =
  let rec erased_field count (binders : binder list) =
    match binders with
    | binder :: rest when count > 0 ->
        binder.erased || erased_field (count - 1) rest
    | _ -> false
  in
  if
    slot >= fresh
    || (not (Options.erasure e.options))
    || e.compile_time > 0 || (slot_binder ctx slot).erased
    || not (erased_field (ctx.level - fresh) ctx.binders)
  then ctx
  else
    let forced = Array.make (ctx.level - fresh) false in
    let changed = ref false in
    let rec visit value =
      Core.tick e.core;
      match Core.force e.core value with
      | VRigid (level, []) when level >= fresh && (slot_binder ctx level).erased
        ->
          forced.(level - fresh) <- true;
          changed := true
      | VCon (id, values) ->
          let info = constructor_of e id in
          if
            List.length values = info.fields
            && (not (Ids.mem e.session.higher_inductive info.datatype))
            && not (Ids.mem e.session.erased id)
          then
            fields info.parameters (Core.global e.core id).type_
              (List.rev values)
      | _ -> ()
    and fields skip type_ values =
      match (type_, values) with
      | Pi (_, _, body), _ when skip > 0 -> fields (skip - 1) body values
      | Pi (binder, _, body), value :: rest ->
          if not (binder.erased || binder.irrelevant) then visit value;
          fields 0 body rest
      | _ -> ()
    in
    visit solution;
    if not !changed then ctx
    else
      let binders =
        List.mapi
          (fun i (binder : binder) ->
            let level = ctx.level - i - 1 in
            if level >= fresh && forced.(level - fresh) then
              { binder with erased = false }
            else binder)
          ctx.binders
      in
      { ctx with binders }

(* First-order unification of datatype indices over the flexible slots. *)
let rec unify_indices ?domain ?fresh ~strict e ctx ~flexible equations =
  match equations with
  | [] -> Unified ctx
  | (left, right) :: rest -> (
      let read value =
        eta_index_variable e ctx (Core.force e.core (refresh e ctx value))
      in
      let left = read left in
      let right = read right in
      (* A stuck computation of an eta record can still determine a
         constructor's flexible fields. Compare its projections in the
         existing dependent field telescope. Never invert the computation. *)
      let expand id fields neutral =
        let info = constructor_of e id in
        match Option.map (Core.force e.core) domain with
        | Some (VDef (data, _))
          when data = info.datatype
               && Core.eta_record e.core data
               && info.fields > 0
               && List.length fields = info.fields
               && List.for_all
                    (function
                      | VRigid (slot, []) -> slot >= flexible | _ -> false)
                    fields ->
            let record = Core.datatype_info e.core data in
            let rec project index values =
              if index = info.fields then VCon (id, values)
              else (
                Core.tick e.core;
                let projection = record.projections.(index) in
                if
                  Core.irrelevant_field record index
                  || Ids.mem e.session.erased projection
                then neutral
                else
                  let field = Core.project e.core neutral index projection in
                  project (index + 1) (field :: values))
            in
            if Array.length record.projections = info.fields then project 0 []
            else neutral
        | _ -> neutral
      in
      let #(left, right) =
        match (left, right) with
        | VCon (id, fields), VBlocked (_, _, blocker) when blocker = Core.rigid
          ->
            #(left, expand id fields right)
        | VBlocked (_, _, blocker), VCon (id, fields) when blocker = Core.rigid
          ->
            #(expand id fields left, right)
        | _ -> #(left, right)
      in
      (* An equation that cannot be solved yet does not end the search: as
         Agda's unifier tries the later equations, a constructor clash
         among them still makes the constructor inapplicable. *)
      let blocked outcome =
        match unify_indices ~strict e ctx ~flexible rest with
        | Impossible -> Impossible
        | _ -> outcome
      in
      let undecided () =
        blocked
        @@ Stuck (Printf.sprintf "%s ≟ %s" (show e ctx left) (show e ctx right))
      in
      let fits slot =
        match domain with
        | None -> true
        | Some expected when Options.sized_types e.options ->
            Core.convertible e.core ctx.level (slot_type ctx slot) expected
        | Some _ -> true
      in
      let solve slot value =
        let ctx =
          match fresh with
          | None -> ctx
          | Some first -> bind_forced_fields e ctx first slot value
        in
        let term = Core.quote e.core ctx.level value in
        if Core.free_in (ctx.level - 1 - slot) term then
          if occurs_strongly_rigid e slot value then Impossible
          else
            blocked
            @@ Stuck
                 (Printf.sprintf "%s occurs in %s"
                    (show e ctx (VRigid (slot, [])))
                    (show e ctx value))
        else if depends_through_types e ctx slot term then
          blocked
          @@ Stuck
               (Printf.sprintf "%s depends on %s through a variable type"
                  (show e ctx value)
                  (show e ctx (VRigid (slot, []))))
        else if not (Metas.usable_index_solution e ctx slot value) then
          blocked
          @@ Stuck
               (Printf.sprintf "cannot use %s as a run-time solution for %s"
                  (show e ctx value)
                  (show e ctx (VRigid (slot, []))))
        else
          unify_indices ~strict e
            (refine e ctx ~flexible slot value)
            ~flexible rest
      in
      let refine_field slot field projection replacement compatible =
        let type_ = Core.force e.core (slot_type ctx slot) in
        match type_ with
        | VDef (data, _) -> (
            match datatype_of e data with
            | Some
                {
                  record = true;
                  eta = true;
                  projections;
                  constructors;
                  irrelevant;
                  _;
                }
              when field < Array.length projections
                   && projections.(field) = projection
                   && (not irrelevant.(field))
                   && compatible type_ ->
                let value = slot_value ctx slot in
                let rec fields index reversed =
                  if index = Array.length projections then reversed
                  else (
                    Core.tick e.core;
                    let field_value =
                      if index = field then replacement
                      else if irrelevant.(index) then VDef (Core.erased, [])
                      else Core.project e.core value index projections.(index)
                    in
                    fields (index + 1) (field_value :: reversed))
                in
                let constructor = constructors.(0) in
                let rec replace remaining reversed = function
                  | head :: rest when remaining > 0 ->
                      Core.tick e.core;
                      replace (remaining - 1) (head :: reversed) rest
                  | _ :: rest -> List.rev_append reversed (replacement :: rest)
                  | [] -> raise (Internal "refined record field")
                in
                let values =
                  match value with
                  | VCon (id, current) when id = constructor ->
                      replace (Array.length projections - 1 - field) [] current
                  | _ -> fields 0 []
                in
                let value = VCon (constructor, values) in
                (* Once every field is determined, the slot is a definition
                   and no longer an argument of new metavariables. *)
                let ctx =
                  Context.refine e.core ctx
                    ~keep_bound:(mentions e ctx slot value)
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
          let other_type = slot_type ctx other in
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
        let binder = slot_binder ctx slot in
        let info = constructor_of e id in
        (not
           (binder.irrelevant || binder.erased
           || Ids.mem e.session.erased projection
           || Ids.mem e.session.erased id))
        && info.fields = 0
        &&
        match datatype_of e info.datatype with
        | Some { record = false; indices = 0; _ } -> (
            match
              Session.spine_type e type_ (slot_value ctx slot)
                [ EProj (0, projection) ]
            with
            | Some field_type -> (
                match Core.force e.core field_type with
                | VDef (data, _) when data = info.datatype ->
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
        let binder = slot_binder ctx slot in
        (not
           (binder.erased || binder.irrelevant
           || Ids.mem e.session.erased projection))
        &&
        match
          Session.spine_type e type_ (slot_value ctx slot)
            [ EProj (field, projection) ]
        with
        | None -> false
        | Some expected ->
            let agrees = Core.convertible e.core ctx.level expected in
            Option.fold ~none:true ~some:agrees domain
            && (match (replacement, Core.force e.core expected) with
               | VCon (id, fields), VDef (data, spine) ->
                   let info = constructor_of e id in
                   info.datatype = data
                   && info.fields = List.length fields
                   && (not (Ids.mem e.session.erased id))
                   && (not (Ids.mem e.session.higher_inductive data))
                   &&
                   let arguments =
                     take info.parameters (arguments_of_spine spine)
                   in
                   List.length arguments = info.parameters
                   && agrees
                        (List.fold_left (instantiate_pi e)
                           (Core.global e.core id).type_value
                           (arguments @ List.rev fields))
               | _ ->
                   Option.fold ~none:false ~some:agrees
                     (Session.type_of e ctx replacement))
            &&
            let term = Core.quote e.core ctx.level replacement in
            (not
               (term_has_meta e term
               || depends_through_types ~before_field:field e ctx slot term))
            && Metas.usable_index_solution ~expected e ctx slot replacement
      in
      let reflexive () =
        if (not strict) && Options.without_k e.options then
          blocked
          @@ Needs_generalization
               (Printf.sprintf
                  "cannot eliminate the reflexive equation %s = %s without K"
                  (show e ctx left) (show e ctx right))
        else unify_indices ~strict e ctx ~flexible rest
      in
      match (left, right) with
      | VRigid (x, []), VRigid (y, []) when x = y -> reflexive ()
      | VRigid (x, []), VRigid (y, []) when x >= flexible && y >= flexible ->
          let solve_left =
            if
              Options.erasure e.options && e.compile_time = 0
              && (slot_binder ctx x).erased <> (slot_binder ctx y).erased
            then (slot_binder ctx x).erased
            else x > y
          in
          if solve_left && fits x then solve x right
          else if fits y then solve y left
          else if fits x then solve x right
          else undecided ()
      | ( (VRigid (x, []) as variable),
          VRigid (slot, [ EProj (field, projection) ]) )
      | ( VRigid (slot, [ EProj (field, projection) ]),
          (VRigid (x, []) as variable) )
        when slot >= flexible && x <> slot
             && (x < flexible
                || depends_through_types e ctx x (Var (ctx.level - 1 - slot)))
        ->
          solve_projection slot field projection variable
      | VRigid (x, []), _ when x >= flexible && fits x -> solve x right
      | _, VRigid (y, []) when y >= flexible && fits y -> solve y left
      | ( VRigid (x, [ EProj (field, projection) ]),
          VRigid (y, [ EProj (other_field, other_projection) ]) )
        when x <> y && max x y >= flexible ->
          if x > y then
            solve_field x y field projection other_field other_projection right
          else
            solve_field y x other_field other_projection field projection left
      | VRigid (x, [ EProj (0, projection) ]), (VCon (id, []) as value)
      | (VCon (id, []) as value), VRigid (x, [ EProj (0, projection) ])
        when x >= flexible ->
          solve_first x projection id value
      | ( VRigid (x, [ EProj (field, projection) ]),
          ((VBlocked _ | VLit _ | VDef _ | VCon _ | VRigid (_, EApp _ :: _)) as
           value) )
      | ( ((VBlocked _ | VLit _ | VDef _ | VCon _ | VRigid (_, EApp _ :: _)) as
           value),
          VRigid (x, [ EProj (field, projection) ]) )
        when x >= flexible ->
          solve_projection x field projection value
      (* A partial constructor is a function. Only use disjointness and
         injectivity after both constructors have received all fields. *)
      | VCon (left, left_fields), VCon (right, right_fields)
        when List.length left_fields = (constructor_of e left).fields
             && List.length right_fields = (constructor_of e right).fields -> (
          if left <> right then Impossible
          else if strict || not (Options.without_k e.options) then
            unify_indices ~strict e ctx ~flexible
              (List.rev_append (List.combine left_fields right_fields) rest)
          else
            let info = constructor_of e left in
            match
              ( datatype_of e info.datatype,
                Option.map (Core.force e.core) domain )
            with
            | Some { record; indices; _ }, Some (VDef (id, spine))
              when id = info.datatype
                   && (record
                      || indices > 0 && Sizes.active e
                         && Option.is_some info.index_fields) -> (
                (* Keep dependent record fields and sized constructor
                   fields at their equation types. A variable living at
                   a smaller size cannot be solved at a larger one. *)
                let parameters =
                  take info.parameters (arguments_of_spine spine)
                in
                let fields = List.rev (List.combine left_fields right_fields) in
                match
                  unify_telescope ?index_fields:info.index_fields ~strict e ctx
                    ~flexible left parameters fields
                with
                | Unified ctx -> unify_indices ~strict e ctx ~flexible rest
                | Impossible -> Impossible
                | (Stuck _ | Needs_generalization _) as outcome ->
                    blocked outcome)
            | Some { indices; _ }, _
              when indices > 0 && Option.is_none info.index_fields -> (
                (* Field equations can expose a clash, but success alone
                   does not justify injectivity at a fixed index. Even a
                   nullary constructor such as [refl] needs its indices
                   checked in the dependent equation telescope. *)
                let equations =
                  constructor_equations e ctx left left_fields right_fields rest
                in
                match unify_indices ~strict e ctx ~flexible equations with
                | Unified _ ->
                    Needs_generalization
                      "cannot apply constructor injectivity without K"
                | outcome -> outcome)
            | _ ->
                unify_indices ~strict e ctx ~flexible
                  (constructor_equations e ctx left left_fields right_fields
                     rest))
      | VLit left, VLit right -> (
          if
            (* A text literal can be a slice of a longer string, so equal
             literals need not be structurally equal. A natural is a
             constructor form and is decided by injectivity. Equal strings,
             characters, or words are deleted as Agda does, which needs K. *)
            not (Core.equal_literals left right)
          then Impossible
          else
            match left with
            | Nat _ | Wide_nat _ -> unify_indices ~strict e ctx ~flexible rest
            | Text _ | Character _ | Word _ | Float _ | Name _ | Metavariable _
              ->
                reflexive ())
      | VLit ((Nat _ | Wide_nat _) as number), VCon (constructor, fields)
      | VCon (constructor, fields), VLit ((Nat _ | Wide_nat _) as number) -> (
          match (builtin e "ZERO", builtin e "SUC", fields) with
          | Some zero, _, [] when constructor = zero ->
              if natural_zero number then
                unify_indices ~strict e ctx ~flexible rest
              else Impossible
          | _, Some suc, [ field ] when constructor = suc ->
              if natural_zero number then Impossible
              else
                unify_indices ~strict e ctx ~flexible
                  ((VLit (natural_pred number), field) :: rest)
          | _ -> Impossible)
      | _ -> (
          let fallback () =
            if Core.convertible e.core ctx.level left right then reflexive ()
            else undecided ()
          in
          (* Agda's [StripSizeSuc]: [↑ u = ↑ v] is [u = v], and as
             [↑ ∞ = ∞], [↑ u = ∞] is [u = ∞]. *)
          let successor value =
            match (builtin e "SIZESUC", value) with
            | Some suc, VDef (id, [ EApp argument ]) when id = suc ->
                Some argument
            | _ -> None
          in
          let infinity value =
            match (builtin e "SIZEINF", value) with
            | Some inf, VDef (id, []) -> id = inf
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
  let rec comparable (ctx : ctx) index solved type_ pending = function
    | [] -> List.rev pending
    | ((left, _) as pair) :: rest -> (
        Core.tick e.core;
        match Core.force e.core type_ with
        | VPi (_, domain, body) ->
            let pending =
              if index <= solved then pending
              else
                match Core.force e.core domain with
                | VDef (id, _) when Option.is_some (datatype_of e id) ->
                    pair :: pending
                | _ -> pending
            in
            let value =
              if index < solved then refresh e ctx left
              else VRigid (ctx.level + index - solved, [])
            in
            comparable ctx (index + 1) solved
              (Core.instantiate e.core body value)
              pending rest
        | _ -> raise (Internal "index telescope arity"))
  in
  let telescope () =
    List.fold_left (instantiate_pi e) (Core.global e.core data).type_value
      parameters
  in
  let rec loop ctx solved type_ = function
    | [] -> Unified ctx
    | [ _ ] as last when Option.is_none type_ ->
        unify_indices ?fresh ~strict e ctx ~flexible last
    | ((left, _) as pair) :: rest -> (
        let domain =
          Option.map
            (fun type_ ->
              match Core.force e.core type_ with
              | VPi (_, domain, _) -> refresh e ctx domain
              | _ -> raise (Internal "index telescope domain"))
            type_
        in
        let outcome =
          match pair with
          | VDef (l, _), VDef (r, _) when l = Core.erased && r = Core.erased ->
              Unified ctx
          | l, r
            when match index_fields with
                 | Some fields ->
                     fields.(Array.length fields - 1 - solved)
                     && Core.convertible e.core ctx.level (refresh e ctx l)
                          (refresh e ctx r)
                 | None -> false ->
              Unified ctx
          | _ -> unify_indices ?fresh ?domain ~strict e ctx ~flexible [ pair ]
        in
        match outcome with
        | Unified ctx ->
            let type_ =
              Option.map (fun type_ -> instantiate_pi e type_ left) type_
            in
            loop ctx (solved + 1) type_ rest
        | Impossible -> Impossible
        | (Stuck _ | Needs_generalization _) as blocked when rest = [] ->
            blocked
        | (Stuck _ | Needs_generalization _) as blocked -> (
            let later = comparable ctx 0 solved (telescope ()) [] equations in
            (* A final index independent of the blocked equation may
               determine a variable needed to reduce that equation.
               Keep both domain checks and the original split boundary. *)
            let retry =
              match (blocked, rest, later, type_, index_fields) with
              | Stuck _, [ _ ], [ _ ], Some type_, None
                when not (Options.sized_types e.options) -> (
                  match Core.force e.core type_ with
                  | VPi (_, _, { body = Pi (_, next, _); _ })
                    when not (Core.free_in 0 next) ->
                      Some (instantiate_pi e type_ left)
                  | _ -> None)
              | _ -> None
            in
            match retry with
            | Some next -> (
                match loop ctx (solved + 1) (Some next) rest with
                | Unified refined -> loop refined solved type_ [ pair ]
                | Impossible -> Impossible
                | _ -> blocked)
            | None -> (
                match unify_indices ~strict e ctx ~flexible later with
                | Impossible -> Impossible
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

let open_constructor e (outer : ctx) constructor parameters =
  let fields = (constructor_of e constructor).fields in
  let rec open_fields ctx values type_ remaining =
    if remaining = 0 then (ctx, values, type_)
    else
      match Core.force e.core type_ with
      | VPi (binder, domain, closure) ->
          let ctx, field =
            (* A proof is bound like any field, so a clause into Prop can
               match on it in turn. Its uses are checked as proofs. *)
            if binder.irrelevant && not (proposition e ctx domain) then
              (* Keep the checked field as evidence under the erased head.
                 A later implicit irrelevant argument may need this witness. *)
              let field =
                VDef (Core.erased, [ EApp (VRigid (ctx.level, [])) ])
              in
              (bind e ctx "" binder domain, field)
            else (bind e ctx "" binder domain, VRigid (ctx.level, []))
          in
          let type_ = Core.instantiate e.core closure field in
          open_fields ctx (field :: values) type_ (remaining - 1)
      | _ -> raise (Internal "constructor field telescope")
  in
  let type_ =
    List.fold_left (instantiate_pi e)
      (Core.global e.core constructor).type_value parameters
  in
  open_fields outer [] type_ fields

(* Conversion here is a check on the proposed substitution. It cannot
   solve any metavariables in the declaration being split. *)
let rec checks_symbolic e (ctx : ctx) value expected =
  match (value, Core.force e.core expected) with
  | VLit (Nat _ | Wide_nat _), VDef (data, []) ->
      builtin e "NATURAL" = Some data
  | VRigid (slot, []), expected ->
      Core.convertible e.core ctx.level (slot_type ctx slot) expected
  | VCon (constructor, fields), (VDef (data, spine) as expected) ->
      let info = constructor_of e constructor in
      if info.datatype <> data || List.length fields <> info.fields then false
      else
        let parameters = take info.parameters (arguments_of_spine spine) in
        let type_ =
          List.fold_left (instantiate_pi e)
            (Core.global e.core constructor).type_value parameters
        in
        let rec check_fields type_ = function
          | [] -> Core.convertible e.core ctx.level type_ expected
          | field :: rest -> (
              match Core.force e.core type_ with
              | VPi (binder, domain, closure) when not binder.irrelevant ->
                  checks_symbolic e ctx field domain
                  && check_fields (Core.instantiate e.core closure field) rest
              | _ -> false)
        in
        check_fields type_ (List.rev fields)
  | _ -> false

(* A symbolic index can be solved by substituting another index or by
   inverting an ordinary constructor, as in first-order unification.
   Same-index equations remain stuck. *)
let rec solve_symbolic e (ctx : ctx) base = function
  | [] -> Some ctx
  | (left, right) :: rest -> (
      Core.tick e.core;
      let read value = Core.force e.core (refresh e ctx value) in
      let solve slot value =
        if
          mentions e ctx slot value
          || not (checks_symbolic e ctx value (slot_type ctx slot))
        then None
        else solve_symbolic e (refine e ctx ~flexible:base slot value) base rest
      in
      match (read left, read right) with
      | VLit ((Nat _ | Wide_nat _) as x), VLit y when Core.equal_literals x y ->
          (* Natural literals denote closed constructor trees. *)
          solve_symbolic e ctx base rest
      | VRigid (x, []), VRigid (y, []) when x = y -> None
      | VRigid (x, []), VRigid (y, []) when x >= base && y >= base ->
          if x > y then solve x (VRigid (y, [])) else solve y (VRigid (x, []))
      | VRigid (slot, []), value when slot >= base -> solve slot value
      | value, VRigid (slot, []) when slot >= base -> solve slot value
      | VCon (left, lhs), VCon (right, rhs) when left = right -> (
          let info = constructor_of e left in
          match datatype_of e info.datatype with
          | Some
              {
                defined = true;
                indices = 0;
                record = true;
                eta = true;
                projections = [||];
                _;
              }
            when info.fields = 0 && lhs = [] && rhs = [] ->
              (* An empty eta record contributes no field equations.
                 Keep checking siblings, including rigid variables. *)
              solve_symbolic e ctx base rest
          | Some { indices = 0; record = false; _ }
            when List.length lhs = info.fields && List.length rhs = info.fields
            ->
              solve_symbolic e ctx base
                (List.rev_append (List.combine lhs rhs) rest)
          | _ -> None)
      | _ -> None)

type indexed_equation = { slot : int; left : value; right : value }

(* Match shared constructor shapes over a fresh dependent equation telescope.
   For example, equality of two [top refl] indices relates the symbolic list
   head to the symbolic element via [refl]. Substitution records this relation
   before the actual endpoints make it look like a reflexive equation. *)
let dependent_equations e (original : ctx) data parameters equations =
  let base = original.level in
  let limit = base + 64 in
  let data_type =
    List.fold_left (instantiate_pi e) (Core.global e.core data).type_value
      parameters
  in
  let rec open_indices ctx type_ indexed = function
    | [] -> Some (ctx, indexed)
    | (left, right) :: rest when ctx.level < limit -> (
        match Core.force e.core type_ with
        | VPi (binder, domain, closure) when not binder.irrelevant ->
            let slot = ctx.level in
            let ctx = bind e ctx "" binder domain in
            let type_ = Core.instantiate e.core closure (VRigid (slot, [])) in
            open_indices ctx type_ ({ slot; left; right } :: indexed) rest
        | _ -> None)
    | _ -> None
  in
  let expand ctx { slot; left; right } =
    let ( let* ) = Option.bind in
    let read value = Core.force e.core (refresh e original value) in
    match (slot_value ctx slot, read left, read right) with
    | VRigid (same, []), VCon (id, lhs), VCon (other, rhs)
      when same = slot && id = other ->
        let info = constructor_of e id in
        if
          info.fields > limit - ctx.level
          || List.length lhs <> info.fields
          || List.length rhs <> info.fields
        then None
        else
          let* data, arguments =
            match Core.force e.core (slot_type ctx slot) with
            | VDef (data, spine) when data = info.datatype ->
                Some (data, arguments_of_spine spine)
            | _ -> None
          in
          let* parameters, indices =
            match datatype_of e data with
            | Some { record = false; parameters; indices; _ } ->
                Some (parameters, indices)
            | _ -> None
          in
          let ctx, field_values, target =
            open_constructor e ctx id (take parameters arguments)
          in
          let left = drop parameters arguments in
          let* right =
            match Core.force e.core target with
            | VDef (result, spine) when result = data ->
                Some (drop parameters (arguments_of_spine spine))
            | _ -> None
          in
          if List.length left <> indices || List.length right <> indices then
            None
          else
            let* ctx = solve_symbolic e ctx base (List.combine left right) in
            let value = VCon (id, List.map (refresh e ctx) field_values) in
            if
              mentions e ctx slot value
              || not (checks_symbolic e ctx value (slot_type ctx slot))
            then None
            else
              let fields =
                List.mapi
                  (fun i (left, right) ->
                    { slot = ctx.level - 1 - i; left; right })
                  (List.combine lhs rhs)
              in
              Some (refine e ctx ~flexible:base slot value, fields)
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
          let residual = Array.make (ctx.level - base) None in
          List.iter
            (fun ({ slot; _ } as equation) ->
              if slot_bound ctx slot then
                residual.(slot - base) <- Some equation)
            all;
          let mapped right =
            Array.fold_left
              (fun env -> function
                | Some equation ->
                    (if right then equation.right else equation.left) :: env
                | None -> VDef (Core.erased, []) :: env)
              original.env residual
          in
          let lhs = mapped false and rhs = mapped true in
          let reconstructs { slot; left; right } =
            Core.tick e.core;
            let term = quote e ctx (slot_value ctx slot) in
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
  | Refined of ctx * value
      (** The context after unification and the constructor applied to its fresh
          fields. *)

(* Parameters and indices can change the level, but the sort keeps its kind. *)
let datatype_sort_is e data matches =
  let rec sort level type_ =
    match Core.force e.core type_ with
    | VPi (_, _, closure) ->
        sort (level + 1) (Core.instantiate e.core closure (VRigid (level, [])))
    | VSort sort -> matches sort
    | _ -> false
  in
  sort 0 (Core.global e.core data).type_value

(* What a split of [variable] would give for each constructor of its
   datatype: [None] when its type is not a defined datatype. This only
   unifies indices; it has no effect on the state. *)
let cases_of_type e (outer : ctx) ~flexible type_ =
  match Core.force e.core type_ with
  | VDef (data, _) when Ids.mem e.session.higher_inductive data -> None
  | VDef (data, spine) -> (
      match datatype_of e data with
      | Some info when info.defined ->
          let arguments = arguments_of_spine spine in
          let parameters = take info.parameters arguments in
          let indices = drop info.parameters arguments in
          (* Agda's envSplitOnStrict permits deleting reflexive equations
             only while unifying the indices of this strict datatype. *)
          let strict =
            info.indices > 0
            && Options.two_level e.options
            && datatype_sort_is e data (function
                 | VStrict _ | VStrict_omega _ -> true
                 | _ -> false)
          in
          let case constructor =
            let fields = (constructor_of e constructor).fields in
            let ctx, values, type_ =
              open_constructor e outer constructor parameters
            in
            let outcome =
              match Core.force e.core type_ with
              | VDef (_, spine) -> (
                  let targets =
                    drop info.parameters (arguments_of_spine spine)
                  in
                  let equations = List.combine indices targets in
                  let outcome =
                    unify_telescope ~fresh:outer.level ~strict e ctx ~flexible
                      data parameters equations
                  in
                  let outcome =
                    match outcome with
                    | Needs_generalization _ -> (
                        match
                          dependent_equations e ctx data parameters equations
                        with
                        | Some remaining -> (
                            match
                              unify_indices ~strict e ctx ~flexible remaining
                            with
                            | Unified _ as solved -> solved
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
                  | Impossible -> Excluded
                  | Stuck reason | Needs_generalization reason ->
                      Undecided reason
                  | Unified ctx ->
                      let value =
                        List.fold_left (Core.apply e.core)
                          (Core.eval e.core [] (Con constructor))
                          (List.rev values)
                      in
                      Refined (ctx, refresh e ctx value))
              | _ -> raise (Internal "constructor target")
            in
            (constructor, fields, outcome)
          in
          Some (data, Array.map case info.constructors)
      | _ -> None)
  | _ -> None

(* [IsOne i0] is empty: [i0] is never [i1]. Only that literal endpoint
   counts, since the algebra of the interval is not Boolean. *)
let is_one_empty e type_ =
  match Core.force e.core type_ with
  | VDef (id, [ EApp face ]) when Session.builtin e "ISONE" = Some id -> (
      match Core.force e.core face with
      | VDef (endpoint, []) -> Session.builtin e "IZERO" = Some endpoint
      | _ -> false)
  | _ -> false

let constructor_cases e (p : problem) variable =
  cases_of_type e p.ctx ~flexible:0 (slot_type p.ctx variable)

let direct_argument (p : problem) variable =
  match p.exposed with
  | latest :: _ -> variable = latest.exposed_slot && variable = p.ctx.level - 1
  | [] -> false

(* Restrict every earlier coordinate independently. A function path
   exposes its interval directly. A constructor coordinate stays inside
   an exposed argument, including a field of a pair or of a line. *)
let compatible_boundaries e (p : problem) variable =
  let exposed slot arg =
    Core.tick e.core;
    arg.exposed_slot = slot
    || mentions e p.ctx slot (slot_value p.ctx arg.exposed_slot)
  in
  match p.boundaries with
  | [] -> true
  | [ { interval_slot; abstracted_at = None; _ } ]
    when direct_argument p variable ->
      List.exists (exposed interval_slot) p.exposed
  | [ _ ] | [ _; _ ] -> (
      match p.exposed with
      | latest :: _ when variable > latest.exposed_slot ->
          List.for_all
            (fun boundary ->
              boundary.abstracted_at = None
              && exposed boundary.interval_slot latest)
            p.boundaries
      | _ -> false)
  | _ -> false

(* An ordinary line can apply a projected function field. Keep
   square corners restricted to unprojected fields. *)
let field_access ~corner = function
  | [] -> true
  | [ EProj _ ] -> not corner
  | _ -> false

(* Check the same rigid boundary at declaration time and on a
   direct split. Coordinates start at [limit] and are never fields.
   A corner can map its argument through an earlier parameter. *)
let applied_field e ~corner ~first ~limit slot arg =
  let field = function
    | VRigid (k, []) -> first <= k && k < limit
    | _ -> false
  in
  first <= slot && slot < limit
  &&
  match arg with
  | VRigid (param, (_ :: _ as args)) when corner && param < first ->
      List.for_all
        (function
          | EApp v ->
              Core.tick e.core;
              field v
          | EProj _ -> false)
        args
  | _ -> field arg

(* A corner inside a square family may only use the fields of the
   square itself, never applications, parameters or coordinates. *)
let square_fields e ~first ~limit args =
  List.for_all
    (fun arg ->
      Core.tick e.core;
      match Core.force e.core arg with
      | VRigid (slot, []) -> first <= slot && slot < limit
      | _ -> false)
    args

(* A moving side uses an earlier line at the fresh coordinate of
   the square, in either direction. *)
let line_side e data ~first ~limit value =
  match Core.path_constructor e.core (Core.force e.core value) with
  | Some (id, point :: args, Line_faces _) -> (
      let line = constructor_of e id in
      line.datatype = data
      && List.compare_length_with args line.fields = 0
      && square_fields e ~first ~limit args
      &&
      match Core.force e.core point with
      | VRigid (i, []) -> i = limit
      | point -> (
          match Core.interval_view e.core point with
          | Interval_complement (VRigid (i, [])) -> i = limit
          | _ -> false))
  | _ -> false

(* Use the same point and path arguments to build a split and to
   replay its branches at the boundary of a function-valued field. *)
let path_cases e (outer : ctx) token ~direct data spine =
  let info = Core.datatype_info e.core data in
  let arguments = arguments_of_spine spine in
  let parameters, indices =
    if info.indices = 0 then (arguments, [])
    else (take info.parameters arguments, drop info.parameters arguments)
  in
  (* The point and every open cell must refine the same scrutinee.
     Open coordinates before refreshing the path, so its endpoint
     applications also see the substitution for the indices. *)
  let refine_case constructor (inner : ctx) value target =
    let outcome =
      if info.indices = 0 then Refined (inner, value)
      else
        match Core.force e.core target with
        | VDef (id, spine) when id = data -> (
            let targets = drop info.parameters (arguments_of_spine spine) in
            let equations = List.combine indices targets in
            match
              unify_telescope ~fresh:outer.level ~strict:false e inner
                ~flexible:0 data parameters equations
            with
            | Impossible -> Excluded
            | Stuck reason | Needs_generalization reason -> Undecided reason
            | Unified ctx -> Refined (ctx, refresh e ctx value))
        | _ -> raise (Internal "indexed path target")
    in
    (constructor, inner.level - outer.level, outcome)
  in
  let case constructor =
    let fields = (constructor_of e constructor).fields in
    let ctx, values, result = open_constructor e outer constructor parameters in
    let value = VCon (constructor, values) in
    match path_type e result with
    | None -> refine_case constructor ctx value result
    | Some (level, family, x, y) -> (
        let fresh = function
          | VRigid (slot, []) -> slot >= outer.level && slot < ctx.level
          | _ -> false
        in
        (* A closed cell's faces have already been restricted to
               earlier constructors at declaration time. *)
        let closed = direct && fields = 0 && parameters = [] in
        let face value = closed || fresh value in
        let endpoint ~corner = function
          | VCon (id, values) ->
              (direct || (not corner)
              || (fields = 0 && parameters = [] && values = []))
              && (constructor_of e id).datatype = data
          (* A parameter mapping a field to a nullary constructor
             can specialize a previously checked square corner. *)
          | VRigid (slot, [ EApp (VCon (_, [])) ]) when direct && corner ->
              outer.level <= slot && slot < ctx.level
          | VRigid (slot, EApp arg :: projections)
            when direct && field_access ~corner projections ->
              applied_field e ~corner ~first:outer.level ~limit:ctx.level slot
                arg
          | value ->
              face value
              || direct && corner
                 && line_side e data ~first:outer.level ~limit:ctx.level value
        in
        let refuse () =
          unsupported e token "pattern matching on higher inductive types"
        in
        let apply =
          match builtin e "PATHAPPLY" with
          | Some id -> id
          | None -> raise (Internal "missing path application")
        in
        let open_path (ctx : ctx) value level family x y =
          let point = VRigid (ctx.level, []) in
          let ctx = bind e ctx "" (Core.explicit "") (interval_type e token) in
          let value =
            Core.apply_global e.core apply [ level; family; x; y; value; point ]
          in
          (ctx, value, Core.force e.core (Core.apply e.core family point))
        in
        let inner, value, target = open_path ctx value level family x y in
        let finish (inner : ctx) value = function
          | VDef (id, _) as target when id = data ->
              refine_case constructor inner value target
          | _ -> refuse ()
        in
        match target with
        | VPi (binder, domain, body) when direct ->
            let arg = VRigid (inner.level, []) in
            let ctx = bind e inner binder.name binder domain in
            finish ctx
              (Core.apply e.core value arg)
              (Core.force e.core (Core.instantiate e.core body arg))
        | _ -> (
            match path_type e target with
            | None ->
                if not (endpoint ~corner:false x && endpoint ~corner:false y)
                then refuse ();
                finish inner value target
            | Some (level, family, a, b) -> (
                let inner, value, target =
                  open_path inner value level family a b
                in
                match path_type e target with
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
                | other -> (
                    if
                      not
                        ((direct || (fields = 0 && parameters = []))
                        && endpoint ~corner:true a && endpoint ~corner:true b)
                    then refuse ();
                    match other with
                    | None -> finish inner value target
                    | Some _ ->
                        if not (face x && face y && face a && face b) then
                          refuse ();
                        (* Further faces come from fields or closed constant paths. *)
                        let rec higher inner value target =
                          Core.tick e.core;
                          match path_type e target with
                          | None -> finish inner value target
                          | Some (level, family, c, d) ->
                              if not (face c && face d) then refuse ();
                              let inner, value, target =
                                open_path inner value level family c d
                              in
                              higher inner value target
                        in
                        higher inner value target))))
  in
  Array.map case info.constructors

(* Split the newest argument or a field of its refined constructor.
   Keep the path application so that restricting an interval computes
   its face. Index unification and emptiness never use this split. *)
let recursive_path_cases e (p : problem) variable token =
  match Core.force e.core (slot_type p.ctx variable) with
  | VDef (data, spine)
    when Ids.mem e.session.higher_inductive data
         && Options.cubical e.options = `Full
         && compatible_boundaries e p variable
         && (direct_argument p variable
            ||
            match p.exposed with
            | latest :: _ when variable > latest.exposed_slot -> (
                match slot_value p.ctx latest.exposed_slot with
                | VCon _ as point -> mentions e p.ctx variable point
                | value -> (
                    match Core.path_constructor e.core value with
                    | Some (_, _, Line_faces _) ->
                        mentions e p.ctx variable value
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
let rec excluded ?(depth = 0) e (p : problem) data (_, fields, outcome) =
  match outcome with
  | Excluded -> true
  | Undecided _ -> false
  | Refined (ctx, _) -> (
      match datatype_of e data with
      | Some info when info.record && info.eta ->
          (* An unfinished field search cannot refute an absurd pattern.
             A fieldless record needs no further descent. *)
          if depth >= 32 && fields > 0 then raise (Resource_exhausted Depth);
          let rec any slot =
            slot < p.ctx.level + fields
            && (uninhabited ~depth:(depth + 1) e { p with ctx } slot
               || any (slot + 1))
          in
          any p.ctx.level
      | _ -> false)

and uninhabited ?(depth = 0) e (p : problem) variable =
  match constructor_cases e p variable with
  | None -> is_one_empty e (slot_type p.ctx variable)
  | Some (data, cases) -> Array.for_all (excluded ~depth e p data) cases
