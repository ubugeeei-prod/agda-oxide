(* Whether a pattern of a row at [slot] stands at the split [variable],
   directly or through a variable it was unified with. *)
let at_split e ctx variable slot =
  slot = variable
  ||
  match
    Core.force e.Session.core (Context.slot_value e.Session.core ctx slot)
  with
  | Core.VRigid (other, []) -> other = variable
  | _ -> false

(* The rows of a branch of a split on [variable]. A row that has no
   constructor, literal, or dot pattern there is not exact in the branch
   (Agda's [isTrivialPattern] at the leaf). *)
let mark_inexact e ctx variable (rows : Session.row list) =
  let at = at_split e ctx variable in
  List.map
    (fun (row : Session.row) ->
      if
        row.Session.inexact
        || List.exists (fun (_, slot) -> at slot) row.active
        || List.exists (fun (_, slot) -> at slot) row.dots
      then row
      else { row with Session.inexact = true })
    rows

(* A split demanded only by erased clauses is a compile-time operation.
   A later run-time row can still demand this split independently. *)
let erased_split e (p : Session.problem) variable =
  List.for_all
    (fun (row : Session.row) ->
      row.Session.erased_pattern
      || not
           (List.exists
              (fun (_, slot) -> at_split e p.Session.ctx variable slot)
              row.active))
    p.rows

(* Agda's [CoverageNoExactSplit], for a clause used at a leaf where it is not
   exact. *)
let inexact_clause e (p : Session.problem) (row : Session.row) =
  let node = row.Session.rhs.node in
  match node.Session.catchall with
  | _ when not row.inexact -> ()
  | Session.Needed _ -> ()
  | Session.Marked token -> node.catchall <- Session.Needed token
  | Session.Unmarked ->
      (* A clause of a pattern-matching lambda starts at its first pattern. *)
      let token =
        match node.patterns with
        | first :: _ when Lex.kind e.Session.tokens node.token = Lex.Lambda ->
            first.Session.origin
        | _ -> node.token
      in
      (* Agda reports the clauses of a definition together, once. *)
      let message =
        "Exact splitting is enabled, but the following clauses could not be \
         preserved as definitional equalities in the translation to a case tree\n\
         when checking the definition of "
        ^ Core.short_name (Core.global e.core p.Session.owner).Core.name
      in
      if
        not
          (List.exists
             (fun (report : Warnings.report) ->
               report.warning = CoverageNoExactSplit
               && String.equal report.message message)
             e.warnings)
      then Session.warn e token CoverageNoExactSplit message

exception Undecided_split of int * string

(* No split of a clause could be decided. A definition whose signature still
   has open metavariables may wait for them, as upstream postpones checking
   it. *)
exception Stuck_split of int * string

(* A pattern lambda can split a constructor field whose type is a
   projection from a postponed instance. Resolve that receiver in its
   original scope before inspecting the datatype. A pattern must never
   determine the instance by the constructor it names. *)
let rec resolve_split_domain e domain =
  match Heads.force_indexed_type e domain with
  | Core.VFlex (meta, spine)
    when List.exists
           (function Core.EProj _ -> true | Core.EApp _ -> false)
           spine
         && Instances.resolve_blocker e meta ->
      Core.tick e.Session.core;
      resolve_split_domain e domain
  | _ -> ()

(* Agda checks both the motive and the telescope after the scrutinee.
   A pending argument is still part of the motive's function type. *)
let check_fibrant_split e (p : Session.problem) variable data token =
  if
    Options.two_level e.Session.options
    && (match Session.datatype_of e data with
       | Some { Core.record = false; _ } -> true
       | _ -> false)
    && Indices.datatype_sort_is e data (function
         | Core.VUniverse _ | Core.VOmega _ -> true
         | _ -> false)
  then (
    let permitted ctx ~domain type_ =
      match Option.map (Core.force e.core) (Session.type_of e ctx type_) with
      | Some
          (Core.VSort
            ( Core.VUniverse _ | Core.VOmega _ | Core.VProposition _
            | Core.VProposition_omega _ )) ->
          true
      | Some (Core.VSort Core.VInterval_universe) -> domain
      | _ -> false
    in
    (* A trailing unannotated binder can have a known sort before its
       domain is solved. Its own outstanding universe obligation still
       checks the solution. The interval exception for these binders is
       also a permitted domain. Inspect the codomain under a fresh slot. *)
    let pending_binder () =
      match Core.force e.core p.target with
      | Core.VPi (binder, domain, body) when e.defer_local_types -> (
          match Core.force e.core domain with
          | Core.VFlex (meta, args)
            when List.exists
                   (fun obligation ->
                     Core.tick e.core;
                     match
                       ( obligation.Session.obligation_meta,
                         obligation.obligation_type )
                     with
                     | Core.VFlex (id, original), Core.VSort (Core.VUniverse _)
                       ->
                         obligation.obligation_binder && id = meta
                         && List.equal
                              (fun a b ->
                                Core.tick e.core;
                                match (a, b) with
                                | Core.EApp _, Core.EApp _ -> true
                                | _ -> false)
                              original args
                     | _ -> false)
                   e.obligations -> (
              let inner = Session.bind e p.ctx "" binder domain in
              let result =
                Core.instantiate e.core body (Core.VRigid (p.ctx.level, []))
              in
              match
                Option.map (Core.force e.core) (Session.type_of e inner result)
              with
              | Some (Core.VSort (Core.VUniverse _ | Core.VOmega _)) -> true
              | _ -> false)
          | _ -> false)
      | _ -> false
    in
    let reject target =
      raise
        (Undecided_split
           ( token,
             "Cannot eliminate fibrant type "
             ^ Session.show e p.ctx (Context.slot_type p.ctx variable)
             ^ " unless " ^ target ^ " is also fibrant" ))
    in
    (* A level metavariable in the codomain can block the exact sort of
       a Pi. Two ordinary fibrant sorts still form a fibrant function
       type at every level, including a dependent omega. The interval
       domain exception does not extend to an unknown codomain level. *)
    let fibrant_function () =
      match Core.force e.core p.target with
      | Core.VPi (binder, domain, body)
        when permitted p.ctx ~domain:false domain ->
          let inner = Session.bind e p.ctx "" binder domain in
          permitted inner ~domain:false
            (Core.instantiate e.core body (Core.VRigid (p.ctx.level, [])))
      | _ -> false
    in
    if
      not
        (permitted p.ctx ~domain:false p.target
        || pending_binder () || fibrant_function ())
    then reject "target type";
    let rec check count = function
      | ty :: rest when count > 0 ->
          Core.tick e.core;
          if not (permitted p.ctx ~domain:true ty) then
            reject ("context type " ^ Session.show e p.ctx ty);
          check (count - 1) rest
      | _ -> ()
    in
    check (p.ctx.level - variable - 1) p.ctx.types)

let proposition_datatype e data =
  Indices.datatype_sort_is e data (function
    | Core.VProposition _ | Core.VProposition_omega _ -> true
    | _ -> false)

(* Agda builds an indexed transport clause when a split can solve its index
   by substitution. This recognizes one bare-variable equation in Set with
   a nullary constructor and a Set context after the solved variable. *)
let has_variable_index_transport e (p : Session.problem) variable data cases =
  match
    ( Session.datatype_of e data,
      Core.force e.Session.core (Context.slot_type p.Session.ctx variable) )
  with
  | ( Some { Core.record = false; Core.indices = 1; _ },
      Core.VDef (_, Core.EApp index :: _) )
    when Indices.datatype_sort_is e data (function
           | Core.VUniverse _ -> true
           | _ -> false) -> (
      let index = Core.force_operand e.Session.core index in
      match Core.force e.core index with
      | Core.VRigid (index, [])
        when index < variable && Context.slot_bound p.ctx index ->
          let rec in_set remaining = function
            | _ when remaining = 0 -> true
            | domain :: rest -> (
                Core.tick e.core;
                match
                  Option.map (Core.force e.core)
                    (Session.type_of e p.ctx domain)
                with
                | Some (Core.VSort (Core.VUniverse _)) ->
                    in_set (remaining - 1) rest
                | _ -> false)
            | [] -> false
          in
          in_set (variable - index)
            (Context.drop (p.ctx.level - variable) p.ctx.types)
          && Array.exists
               (function
                 | _, 0, Indices.Refined (ctx, _) ->
                     not (Context.slot_bound ctx index)
                 | _ -> false)
               cases
      | _ -> false)
  | _ -> false

(* The transport fills arguments after the split, including trailing
   arguments that the case compiler has yet to introduce. Agda's telescope
   filler refuses Prop and Propω even when the family of types is constant. *)
let check_prop_transport e (p : Session.problem) (row : Session.row) variable
    data cases =
  if
    Options.prop e.Session.options
    && (Options.cubical_compatible e.options
       || Options.cubical e.options <> `None)
  then
    let prop_domain ctx domain =
      Core.tick e.core;
      match Option.map (Core.force e.core) (Session.type_of e ctx domain) with
      | Some
          (Core.VSort
            ((Core.VProposition _ | Core.VProposition_omega _) as sort)) ->
          Some (ctx, domain, sort)
      | _ -> None
    in
    let rec check_tail ctx type_ =
      match type_ with
      | Core.VPi (binder, domain, closure) -> (
          match prop_domain ctx domain with
          | Some _ as found -> found
          | None -> (
              let body =
                Core.instantiate e.core closure
                  (Core.VRigid (ctx.Context.level, []))
              in
              match Core.force e.core body with
              | Core.VPi _ as tail ->
                  check_tail (Session.bind e ctx "" binder domain) tail
              | _ -> None))
      | _ -> None
    in
    let suffix =
      List.rev (Context.take (p.Session.ctx.level - variable - 1) p.ctx.types)
    in
    let proof =
      match List.find_map (prop_domain p.ctx) suffix with
      | Some _ as found -> found
      | None -> check_tail p.ctx (Core.force e.core p.target)
    in
    match proof with
    | Some (ctx, domain, sort)
      when has_variable_index_transport e p variable data cases ->
        let function_name =
          Core.short_name (Core.global e.core p.owner).Core.name
        in
        Session.fail e row.Session.rhs.node.token
          ("cannot generate a transport clause for " ^ function_name
         ^ ": a later argument has type " ^ Session.show e ctx domain ^ " in "
          ^ Session.show e ctx (Core.VSort sort))
    | _ -> ()

(* Whether [slot] is [variable] or an alias that a decomposed constructor
   introduced for it. *)
let aliases e (p : Session.problem) variable slot =
  slot = variable
  ||
  match Context.slot_value e.Session.core p.Session.ctx slot with
  | Core.VRigid (other, []) -> other = variable
  | _ -> false

(* A decomposed irrelevant field can carry evidence for unification, but
   its erased alias is never a variable to split. *)
let erased_field e (p : Session.problem) slot =
  (not (Context.slot_bound p.Session.ctx slot))
  && (Context.slot_binder p.ctx slot).Core.irrelevant
  &&
  match Context.slot_value e.Session.core p.ctx slot with
  | Core.VDef (erased, _) -> erased = Core.erased
  | _ -> false

let empty_argument e (p : Session.problem) =
  let rec find slot =
    if slot >= p.Session.ctx.level then None
    else if Context.slot_bound p.ctx slot && Indices.uninhabited e p slot then
      match Core.force e.Session.core (Context.slot_type p.ctx slot) with
      | Core.VDef (data, _) ->
          let info = Option.get (Session.datatype_of e data) in
          Some
            (Core.Split
               {
                 slot;
                 data;
                 branches =
                   Iarray.init (Array.length info.Core.constructors) (fun _ ->
                       None);
                 index_refinements = None;
               })
      | _ -> raise (Core.Internal "empty slot type")
    else if erased_field e p slot && Indices.uninhabited e p slot then
      (* An irrelevant field cannot be split, but its empty type still
         leaves no value for this case. *)
      Some Core.Unreachable
    else find (slot + 1)
  in
  find p.flexible

(* Keep data shapes and variables determined by index equations on variables
   that were already in scope. Newly introduced fields have their own branch
   slots. *)
let index_refinements e (before : Session.ctx) split (after : Session.ctx) =
  let fields = after.Context.level - before.Context.level in
  (* Under --sized-types the successor of sizes is a constructor here, as
     in Agda's termination checker ([termToPattern]). *)
  let successor =
    match Session.builtin e "SIZESUC" with
    | Some id when Options.sized_types e.Session.options -> id
    | _ -> -1
  in
  let rec structural value =
    Core.tick e.core;
    match Core.force e.core value with
    | Core.VLit (Core.Nat _ | Core.Wide_nat _) | Core.VRigid (_, []) -> true
    | Core.VDef (id, [ Core.EApp inner ]) when id = successor ->
        let inner = Core.force_operand e.Session.core inner in
        structural inner
    | Core.VCon (id, args) -> (
        let constructor = Session.constructor_of e id in
        match Session.datatype_of e constructor.Core.datatype with
        | Some { Core.record = false; _ } ->
            List.length args = constructor.fields
            && Core.for_all_values e.Session.core structural args
        | _ -> false)
    | _ -> false
  in
  let rec collect index found before_bound after_bound values =
    match (before_bound, after_bound, values) with
    | [], [], [] -> List.rev found
    | was_bound :: before, bound :: after_bound, value :: values ->
        let value = Core.force_operand e.Session.core value in
        Core.tick e.core;
        let found =
          if was_bound && (not bound) && index <> split then
            match Core.force e.core value with
            | ( Core.VLit (Core.Nat _ | Core.Wide_nat _)
              | Core.VCon _ | Core.VDef _ ) as shape
              when structural shape ->
                (index, Session.quote e after shape) :: found
            (* An index equation can also identify two variables. *)
            | Core.VRigid (_, []) as alias ->
                (index, Session.quote e after alias) :: found
            | _ -> found
          else found
        in
        collect (index + 1) found before after_bound values
    | _ -> raise (Core.Internal "index refinement context")
  in
  let after_bound = Context.drop fields after.bound in
  if after_bound == before.bound then []
  else
    collect fields [] before.bound after_bound (Context.drop fields after.env)

(* The branch environment also contains fields from earlier splits.
   Keep their refined constructors in the owner's argument slots, but
   do not pass the fields themselves as additional arguments. *)
let owner_arguments e (p : Session.problem) env =
  let rec collect slot exposed args = function
    | [] -> (
        match exposed with
        | [] -> args
        | _ -> raise (Core.Internal "missing path owner argument"))
    | (value as cell) :: rest -> (
        let value = Core.force_operand e.Session.core value in
        Core.tick e.Session.core;
        match exposed with
        | arg :: tail when arg.Session.exposed_slot = slot ->
            collect (slot - 1) tail (value :: args) rest
        | _ when slot < p.Session.flexible ->
            Core.rev_values e.Session.core (cell :: rest) args
        | _ -> collect (slot - 1) exposed args rest)
  in
  collect (p.ctx.level - 1) p.exposed [] env

(* The owner is still under construction. A direct face can already
   run a checked point or line branch, even at a generic position. *)
let boundary_call e (p : Session.problem) token data points variable env =
  let args = owner_arguments e p env in
  let earlier id fields =
    let info = Session.constructor_of e id in
    if info.Core.datatype <> data then
      Session.unsupported e token "a foreign path endpoint";
    match points.(info.ordinal) with
    | Some (count, tree) when List.compare_length_with fields count = 0 ->
        Core.run e.Session.core p.Session.owner tree
          (Core.push_fields fields env)
          (p.ctx.level + count) [] args
    | _ -> Session.unsupported e token "a forward path endpoint"
  in
  match
    Core.force_operand e.Session.core
      (List.nth env (p.ctx.level - 1 - variable))
  with
  | Core.VCon (id, fields) -> earlier id fields
  | value -> (
      match Core.path_constructor e.core value with
      | Some (id, fields, _) -> earlier id fields
      | None -> Core.apply_global e.core p.owner args)

let path_boundary slot at_zero at_one =
  {
    Session.interval_slot = slot;
    Session.abstracted_at = None;
    Session.at_zero;
    Session.at_one;
  }

let apply_endpoint e p ctx boundary endpoint =
  let first =
    Option.value boundary.Session.abstracted_at
      ~default:(boundary.interval_slot + 1)
  in
  let rec later reversed = function
    | [] -> reversed
    | arg :: rest ->
        Core.tick e.Session.core;
        let slot = arg.Session.exposed_slot in
        later
          (if slot >= first then
             Context.slot_value e.Session.core ctx slot :: reversed
           else reversed)
          rest
  in
  List.fold_left (Core.apply e.core)
    (Session.refresh e ctx endpoint)
    (later [] p.Session.exposed)

(* Restrict one coordinate, leaving every other coordinate generic.
   A field split rebuilds the surrounding constructors first. *)
let recursive_boundary e (p : Session.problem) ctx fields slot call =
  let face name =
    let point =
      match Session.builtin e name with
      | Some id -> Core.VDef (id, [])
      | None -> raise (Core.Internal "a path split without its endpoints")
    in
    let at = Session.refine e ctx ~flexible:p.Session.flexible slot point in
    call (Context.drop fields at.Context.env)
  in
  path_boundary slot (face "IZERO") (face "IONE")

let public_owner e owner =
  let definition = Core.global e.Session.core owner in
  match Scope.find e.exports (Core.short_name definition.Core.name) with
  | Some { entity = Session.Global { id; _ }; _ } -> id = owner
  | _ -> false

(* An interval in a missing branch must be a path argument of the
   declaration itself. Refining an earlier constructor can expose a
   path in just this branch, where no clause ever bound its interval. *)
let declared_path_argument e (p : Session.problem) =
  let arity = p.Session.flexible + List.length p.exposed in
  let rec reach slot type_ =
    Core.tick e.Session.core;
    if slot = arity then Option.is_some (Session.path_type e type_)
    else
      let arg = Core.VRigid (slot, []) in
      match Core.force e.core type_ with
      | Core.VPi (_, _, closure) ->
          reach (slot + 1) (Core.instantiate e.core closure arg)
      | other -> (
          match Session.path_type e other with
          | Some (_, family, _, _) ->
              reach (slot + 1) (Core.apply e.core family arg)
          | None -> false)
  in
  reach 0 (Core.global e.core p.owner).Core.type_value

(* A split substitutes in the remaining telescope. Preserve calls that
   later arguments can use for lossy inference, just as in the slot types. *)
let refresh_target e ctx target =
  Core.eval e.Session.core ctx.Context.env
    (Core.quote_signature e.core ctx.level target)

(* An indexed constructor split can generate a transport of the result.
   A runtime transport cannot use an erased variable as its type family.
   Check on both sides of refinement, which can replace an erased index
   with a relevant one. *)
let check_indexed_motive e (row : Session.row) token before target after result
    =
  if
    Options.erasure e.Session.options
    && e.compile_time = 0 && (not row.erased_pattern)
    && (Options.without_k e.options || Options.cubical_compatible e.options)
  then (
    let rec erased_head ctx type_ =
      Core.tick e.core;
      match Core.force e.core type_ with
      | (Core.VRigid (slot, []) | Core.VRigid (slot, Core.EApp _ :: _))
        when slot >= 0 && slot < ctx.Context.level ->
          (Context.slot_binder ctx slot).erased
      | Core.VPi (binder, domain, _) ->
          (not binder.erased) && erased_head ctx domain
      | _ -> false
    in
    let rec check ctx type_ patterns =
      Core.tick e.core;
      match (patterns, Core.force e.core type_) with
      | pattern :: rest, Core.VPi (binder, domain, body) ->
          let patterns =
            if
              Patterns.matches_argument binder pattern.Session.visibility
                pattern.argument
            then rest
            else patterns
          in
          let slot = ctx.Context.level in
          let ctx = Session.bind e ctx binder.name binder domain in
          check ctx
            (Core.instantiate e.core body (Core.VRigid (slot, [])))
            patterns
      | [], _ when erased_head ctx type_ ->
          Session.fail e token
            ("This clause has target type " ^ Session.show e ctx type_
           ^ " which is not usable at the required modality")
      | _ -> ()
    in
    check after result row.rest;
    check before target row.rest)

(* Agda's coverage checker tries strict patterns before lazy ones. A
   constructor inferred by index unification in one row makes that
   column lazy across rows. Recognize a direct index followed by a
   constructor column before splitting the index from the first row. *)
let lazy_index e (p : Session.problem) slot =
  let forced (_, _, outcome) =
    Core.tick e.Session.core;
    match outcome with
    | Indices.Refined (ctx, _) -> Option.is_some (Patterns.canonical e ctx slot)
    | Indices.Undecided _ | Indices.Excluded -> false
  in
  let rec candidates inferred = function
    | [] -> inferred
    | (row : Session.row) :: rows -> (
        Core.tick e.Session.core;
        match row.rest with
        | {
            Session.pattern = Session.P_con _;
            visibility = Core.Explicit;
            argument = None;
            _;
          }
          :: _ ->
            candidates (inferred || row.active = []) rows
        | _ -> false)
  in
  slot >= p.flexible
  && Indices.direct_argument p slot
  && candidates false p.rows
  && (let binder = Context.slot_binder p.ctx slot in
      not (binder.Core.erased || binder.irrelevant))
  &&
  match Core.force e.core p.target with
  | Core.VPi
      ( { visibility = Core.Explicit; erased = false; irrelevant = false; _ },
        domain,
        _ ) -> (
      match Core.observed e.core (Core.force e.core domain) with
      | Core.VDef
          (data, Core.EApp { Core.operand_raw = Core.VRigid (index, []) } :: _)
        when index = slot -> (
          match Session.datatype_of e data with
          | Some { Core.indices = 1; _ } -> (
              match Indices.cases_of_type e p.ctx ~flexible:0 domain with
              | Some (_, cases) ->
                  Array.length cases > 0 && Array.for_all forced cases
              | None -> false)
          | _ -> false)
      | _ -> false)
  | _ -> false
