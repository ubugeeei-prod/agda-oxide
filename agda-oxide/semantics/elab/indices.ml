include Index_equations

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
              match equations with
              | [] -> Session.Unified inner
              | _ ->
                  unify_telescope ~fresh:outer.Context.level ~strict:false e
                    inner ~flexible:0 data parameters equations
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
