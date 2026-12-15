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
  match value with
  | Core.VLam _ ->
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
            let body =
              Core.instantiate e.core closure (Core.VRigid (level, []))
            in
            open_lambdas (level + 1) (Core.force e.core body)
        | Core.VRigid (slot, spine)
          when slot < ctx.level
               && binders level (Core.observed_spine e.Session.core spine) ->
            Core.VRigid (slot, [])
        | _ -> value
      in
      open_lambdas ctx.level value
  | _ -> value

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
