module Literal_cases = Map.MakePortable (struct
  type t = Core.literal

  let compare = Core.compare_literals
end)

let require_literal_type e ctx slot literal token =
  let domain = Context.slot_type ctx slot in
  match Session.type_of e ctx (Core.VLit literal) with
  | Some actual
    when Core.convertible e.Session.core ctx.Context.level domain actual ->
      ()
  | _ ->
      Session.fail e token
        ("a literal pattern cannot match " ^ Session.show e ctx domain)

let select_literal e (p : Session.problem) slot literal =
  List.filter_map
    (fun row ->
      let rec retain remaining = function
        | [] -> Some { row with Session.active = List.rev remaining }
        | (Session.P_literal (expected, token), other) :: rest when slot = other
          ->
            require_literal_type e p.Session.ctx slot expected token;
            if Core.equal_literals literal expected then retain remaining rest
            else None
        | pattern :: rest -> retain (pattern :: remaining) rest
      in
      Core.tick e.Session.core;
      retain [] row.Session.active)
    p.rows

(* Decompose constructor patterns against slots whose value is already a
   constructor: bind each field to a defined slot and drop rows that name
   another constructor. Returns the terms of the new slots in creation order. *)
(* Agda's rule for a match on an erased argument at run time: at most one
   case may be possible. Without K, the datatype must not be indexed, and
   unless it is a record with eta-equality, --erased-matches must be on. *)
let erased_match e ctx variable token data ~possible =
  let datatype = Session.show e ctx (Context.slot_type ctx variable) in
  let cannot tag reason =
    Session.fail e token
      (Printf.sprintf
         "[SplitError.ErasedDatatype.%s] Cannot branch on erased argument of \
          datatype %s%s"
         tag datatype reason)
  in
  let info = Option.get (Session.datatype_of e data) in
  if possible > 1 then cannot "SeveralConstructors" ""
  else if Options.without_k e.Session.options then
    if info.Core.indices > 0 then
      cannot "NoK" " because the K rule is turned off"
    else if
      (not (info.record && info.eta)) && not (Options.erased_matches e.options)
    then
      cannot "NoErasedMatches"
        " because the option --erased-matches is not active"

let erased_match_cases e (p : Session.problem) variable token data cases =
  let possible =
    Array.fold_left
      (fun count (_, _, outcome) ->
        match outcome with
        | Indices.Refined _ -> count + 1
        | Indices.Excluded | Indices.Undecided _ -> count)
      0 cases
  in
  erased_match e p.Session.ctx variable token data ~possible

let rec normalize e (p : Session.problem) bounds =
  let found =
    List.find_map
      (fun row ->
        List.find_map
          (fun (pattern, slot) ->
            match pattern with
            | Session.P_con (_, _, token) | Session.P_forced (_, _, token) ->
                Option.map
                  (fun (constructor, fields) ->
                    (slot, constructor, fields, token))
                  (Patterns.canonical e p.Session.ctx slot)
            | _ -> None)
          row.Session.active)
      p.rows
  in
  match found with
  | None -> (p, List.rev bounds)
  | Some (slot, constructor, fields, token) ->
      let info = Session.constructor_of e constructor in
      (* A match on an erased argument has one case here. *)
      let erased_slot =
        (Context.slot_binder p.ctx slot).Core.erased
        && e.Session.compile_time = 0
      in
      if erased_slot then
        erased_match e p.ctx slot token info.Core.datatype ~possible:1;
      let parameters =
        match Core.force e.core (Context.slot_type p.ctx slot) with
        | Core.VDef (_, spine) ->
            Context.take info.parameters (Session.arguments_of_spine e spine)
        | _ -> raise (Core.Internal "constructor value without a datatype type")
      in
      let type_ =
        ref
          (List.fold_left (Session.instantiate_pi e)
             (Core.global e.core constructor).Core.type_value parameters)
      in
      let ctx = ref p.ctx in
      let bounds = ref bounds in
      let intervals = ref [] in
      let slots =
        List.map
          (fun field ->
            let field = Core.force_operand e.Session.core field in
            match Core.force e.core !type_ with
            | Core.VPi (binder, domain, closure) ->
                (* A function-valued line has one ordinary field after
                   its interval, outside the initial constructor Pi spine. *)
                if !intervals <> [] then intervals := !intervals @ [ binder ];
                let slot = !ctx.Context.level in
                let #(pattern_value, binder) =
                  (* The constructor telescope keeps irrelevant evidence
                     under an erased head. Replay the parent's known
                     constructor and the relevance of its bound variables
                     in a with-child. Fresh fields retain their own binder.
                     Instantiate dependent types with the wrapped value. *)
                  match field with
                  | Core.VDef (head, [ Core.EApp evidence ])
                    when head = Core.erased && binder.Core.irrelevant
                         && (e.erasing > 0
                            || e.irrelevant_body && e.active_copatterns <> []
                               && Session.Ids.mem e.with_parents p.owner) -> (
                      match Core.force_operand e.core evidence with
                      | Core.VCon _ as evidence when e.erasing = 0 ->
                          #(evidence, binder)
                      | Core.VRigid (variable, []) as evidence
                        when variable < slot && Context.slot_bound !ctx variable
                        ->
                          let bound = Context.slot_binder !ctx variable in
                          if bound.Core.irrelevant then #(evidence, binder)
                          else if e.erasing = 0 then
                            #(evidence, { binder with Core.irrelevant = false })
                          else #(field, binder)
                      | _ -> #(field, binder))
                  | _ -> #(field, binder)
                in
                bounds := Session.quote e !ctx pattern_value :: !bounds;
                (* A field that is a pattern variable is that variable at
                   its own type. Under with-abstraction the constructor
                   telescope still names the abstracted value, but the
                   variable's type does not. A field forced to an argument
                   keeps the type of its position. *)
                let domain, binder =
                  match Core.force e.core pattern_value with
                  | Core.VRigid (variable, [])
                    when Context.slot_bound !ctx variable
                         && not
                              (List.exists
                                 (fun exposed ->
                                   exposed.Session.exposed_slot = variable)
                                 p.exposed) ->
                      let bound = Context.slot_binder !ctx variable in
                      ( Context.slot_type !ctx variable,
                        { binder with Core.erased = bound.Core.erased } )
                  | _ -> (domain, binder)
                in
                let binder =
                  if erased_slot then { binder with Core.erased = true }
                  else binder
                in
                ctx := Session.define e !ctx "" binder domain pattern_value;
                type_ := Core.instantiate e.core closure field;
                slot
            | path
              when Session.Ids.mem e.session.higher_inductive info.datatype
                   && Option.is_some (Session.path_type e path) ->
                let _, family, _, _ = Option.get (Session.path_type e path) in
                type_ := Core.apply e.core family field;
                intervals := Core.explicit "" :: !intervals;
                let slot = !ctx.Context.level in
                bounds := Session.quote e !ctx field :: !bounds;
                ctx :=
                  Session.define e !ctx "" (Core.explicit "")
                    (Session.interval_type e token)
                    field;
                slot
            | _ -> raise (Core.Internal "constructor field telescope"))
          fields
      in
      let binders = Patterns.field_binders e constructor in
      let binders =
        match !intervals with [] -> binders | extra -> binders @ extra
      in
      let rows =
        List.filter_map
          (fun row ->
            (* The field patterns take the place of the constructor pattern,
               so the next split is chosen from left to right as in Agda:
               the fields of an earlier argument come before a later one. *)
            let rec before earlier = function
              | (_, other) :: _ as rest when other = slot ->
                  (List.rev earlier, rest)
              | entry :: rest -> before (entry :: earlier) rest
              | [] -> (List.rev earlier, [])
            in
            let earlier, rest = before [] row.Session.active in
            let here, later =
              List.partition (fun (_, other) -> other = slot) rest
            in
            Option.map (fun row ->
                { row with Session.active = row.Session.active @ later })
            @@ List.fold_left
                 (fun row (pattern, _) ->
                   match (row, pattern) with
                   | None, _ -> None
                   | ( Some row,
                       ( Session.P_con (ids, arguments, token)
                       | Session.P_forced (ids, arguments, token) ) ) ->
                       if List.exists (Int.equal constructor) ids then (
                         Session.note_global e token constructor;
                         Session.warn_overloaded_constructor e token ids
                           constructor;
                         (* A copy of the constructor fixes parameters. *)
                         Heads.check_fixed_parameters e p.ctx token
                           (Heads.pattern_parameters e p.ctx token constructor)
                           parameters;
                         (* Only a run-time position excludes this constructor
                            at run time. A quantity-zero argument can have
                            any constructor (Agda issue 4638). *)
                         let row =
                           if
                             (not erased_slot)
                             && Session.Ids.mem e.session.erased constructor
                           then { row with Session.erased_pattern = true }
                           else row
                         in
                         Some
                           (List.fold_left Patterns.absorb row
                              (List.combine
                                 (Patterns.align e token binders arguments)
                                 slots)))
                       else None
                   | Some _, Session.P_absurd _ -> None
                   | Some _, Session.P_literal (literal, token) ->
                       require_literal_type e p.ctx slot literal token;
                       None
                   | Some row, _ -> Some row)
                 (Some { row with Session.active = earlier })
                 here)
          p.rows
      in
      normalize e { p with Session.ctx = !ctx; Session.rows } !bounds

(* [env] is observed: its cells are matched as values. *)
let[@zero_alloc strict] rec bare_rigid_at index (env @ local) =
  match env with
  | { Core.operand_raw = Core.VRigid (slot, []) } :: _ when index = 0 -> slot
  | _ :: rest when index > 0 -> bare_rigid_at (index - 1) rest
  | _ -> -1

(* Agda's checkPatternLinearity compares the types before the values in
   the refined telescope. This check cannot solve a metavariable or add
   an equation to make the pattern linear. *)
let same_refinement e ctx left right =
  let core = e.Session.core and level = ctx.Context.level in
  let relevant slot =
    let binder = Context.slot_binder ctx slot in
    not (binder.Core.irrelevant || binder.erased)
  in
  let settled value =
    not (Session.term_has_meta e (Core.quote core level value))
  in
  left <> right && relevant left && relevant right
  &&
  let a = Context.slot_type ctx left and b = Context.slot_type ctx right in
  Core.convertible core level a b
  && settled a && settled b
  &&
  let x = Context.slot_value core ctx left
  and y = Context.slot_value core ctx right in
  (Core.convertible core level x y || Core.eta_unit_type core level a)
  && settled x && settled y

(* A pattern variable can be a slot defined as a constructor field, as [a]
   in [f (a ∷ b)] stands for the field [x] of [_∷_]. Values mention the
   field, so its binder takes the written name for display. Lookup still
   finds the pattern variable's own slot. Only slots that the split bound,
   from [flexible] on, are renamed. *)
let fields_take_names core ctx ~flexible (written : string or_null array) last =
  let renamed = Array.make ctx.Context.level Null in
  let any = ref false in
  for index = 0 to last do
    match written.(index) with
    | Null -> ()
    | This name -> (
        let slot = ctx.level - 1 - index in
        match Context.slot_value core ctx slot with
        | Core.VRigid (target, []) when target <> slot && target >= flexible
          -> (
            let target_index = ctx.level - 1 - target in
            match (written.(target_index), renamed.(target_index)) with
            | Null, Null ->
                renamed.(target_index) <- This name;
                any := true
            | _ -> ())
        | _ -> ())
  done;
  if not !any then ctx
  else
    {
      ctx with
      Context.binders =
        List.mapi
          (fun index (binder : Core.binder) ->
            match renamed.(index) with
            | This name -> { binder with Core.name }
            | Null -> binder)
          ctx.binders;
    }

(* Ellipses retain the source tokens of the inherited patterns. Names
   written in the clause take precedence over those inherited from earlier
   clauses, regardless of how the auxiliary telescope orders their slots.
   Names inherited from an earlier abstraction yield to pattern variables. *)
let name_slots e (p : Session.problem) (row : Session.row) =
  let ctx = p.Session.ctx in
  match row.Session.bindings with
  | [] -> ctx
  | bindings ->
      let written : string or_null array = Array.make ctx.Context.level Null in
      let clause = row.rhs.node.token in
      let env = Core.observed_fields e.Session.core ctx.env in
      let[@zero_alloc strict] same_forced_variable left right =
        left <> right
        &&
        let from_left = bare_rigid_at (ctx.level - 1 - left) env in
        from_left >= 0 && from_left = bare_rigid_at (ctx.level - 1 - right) env
      in
      (* Return both list cursors when a repeated name needs conversion.
         Resume just past that pair so later repeats are still checked. *)
      let[@zero_alloc] rec record last pending candidates =
        match pending with
        | [] -> #(last, [], [])
        | (binding : Session.binding) :: rest -> (
            match candidates with
            | [] ->
                let index = ctx.level - 1 - binding.Session.slot in
                written.(index) <- This binding.name;
                record (max last index) rest bindings
            | other :: tail
              when other != binding
                   && String.equal binding.Session.name other.Session.name ->
                let inherited = List.memq binding p.inherited in
                let other_inherited = List.memq other p.inherited in
                if inherited <> other_inherited then
                  if inherited then record last rest bindings
                  else record last pending tail
                else if
                  binding.token = other.token
                  || (not inherited) && binding.token >= clause
                     && other.token >= clause
                then
                  if same_forced_variable binding.slot other.slot then
                    record last pending tail
                  else #(last, pending, candidates)
                else if other.token > binding.token then
                  record last rest bindings
                else record last pending tail
            | _ :: tail -> record last pending tail)
      in
      let rec resume last pending candidates =
        match record last pending candidates with
        | #(last, _, []) -> last
        | #(last, (binding :: _ as pending), other :: tail) ->
            if same_refinement e ctx binding.slot other.slot then
              resume last pending tail
            else
              Session.fail e binding.Session.token
                ("repeated pattern variable: " ^ binding.name)
        | #(_, [], _ :: _) -> assert false
      in
      let last = resume (-1) bindings bindings in
      (* Only the written prefix needs new list cells. The same replacements
         update lookup names and binders without changing telescope identity. *)
      let[@tail_mod_cons] rec names index original =
        if index > last then original
        else
          match original with
          | [] -> raise (Core.Internal "missing context name")
          | name :: rest ->
              let name =
                match written.(index) with Null -> name | This name -> name
              in
              name :: names (index + 1) rest
      in
      let[@tail_mod_cons] rec binders index (original : Core.binder list) =
        if index > last then original
        else
          match original with
          | [] -> raise (Core.Internal "missing context binder")
          | binder :: rest ->
              let binder =
                match written.(index) with
                | Null -> binder
                | This name when String.equal name binder.Core.name -> binder
                | This name -> { binder with Core.name }
              in
              binder :: binders (index + 1) rest
      in
      let ctx = Context.with_names ctx (names 0 ctx.names) in
      let ctx = { ctx with Context.binders = binders 0 ctx.Context.binders } in
      fields_take_names e.Session.core ctx ~flexible:p.flexible written last

(* Agda's check in [bindLHSVars]: a variable written in the clause whose type
   is a datatype, or a record that allows matching, with a constructor of the
   same name. The constructor is out of scope, or the variable would be a
   constructor pattern. An as-pattern name is not such a variable. *)
let shadowed_constructors e ctx (row : Session.row) =
  let clause = row.Session.rhs.node.token in
  List.iter
    (fun (binding : Session.binding) ->
      if
        binding.Session.token >= clause
        && Lex.kind e.Session.tokens (binding.token + 1) <> Lex.At
      then
        let head =
          match Core.force e.core (Context.slot_type ctx binding.slot) with
          | Core.VDef (head, _) -> (
              match Session.datatype_of e head with
              | Some _ -> Some head
              | None -> Session.record_origin e head)
          | _ -> None
        in
        match
          Option.bind head (fun head ->
              Option.map (fun info -> (head, info)) (Session.datatype_of e head))
        with
        | Some (head, info)
          when not (Session.Ids.mem e.session.unmatchable head) ->
            Array.iter
              (fun constructor ->
                let name = (Core.global e.core constructor).Core.name in
                if String.equal (Core.short_name name) binding.name then
                  (* Agda types the variable under the clause's own patterns.
                     A row that another clause's split reached may have a
                     datatype here only because of that split, which can only
                     refine the type. Agda's answer is then unknown. *)
                  if row.inexact then
                    Session.undecided e binding.token PatternShadowsConstructor
                  else
                    Session.warn e binding.token PatternShadowsConstructor
                      ("The pattern variable " ^ binding.name
                     ^ " has the same name as the constructor " ^ name))
              info.Core.constructors
        | _ -> ())
    row.bindings

(* An absurd clause ends at its absurd pattern, before the patterns after it
   are bound. Agda still checks the variables among them. *)
let absurd_shadowing e ctx (row : Session.row) token =
  shadowed_constructors e ctx row;
  let rec binds = function
    | Session.P_var _ -> true
    | Session.P_as (_, _, inner) -> binds inner
    | Session.P_con (_, arguments, _) | Session.P_forced (_, arguments, _) ->
        List.exists
          (fun (argument : Session.arg_pattern) ->
            binds argument.Session.pattern)
          arguments
    | Session.P_wild | Session.P_literal _ | Session.P_dot _
    | Session.P_absurd _ ->
        false
  in
  if
    List.exists (fun (pattern, _) -> binds pattern) row.Session.active
    || List.exists
         (fun (argument : Session.arg_pattern) ->
           binds argument.Session.pattern)
         row.rest
  then Session.undecided e token PatternShadowsConstructor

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

(* A dot pattern's term must equal the value its position is forced to. *)
let check_dots e ctx (row : Session.row) =
  List.iter
    (fun ((expr : Parse.expr), slot) ->
      match expr.form with
      | Parse.Underscore -> ()
      | _ -> (
          let term = Expression.check e ctx expr (Context.slot_type ctx slot) in
          Core.set_origin e.Session.core expr.first;
          try
            Core.equate e.core ctx.Context.level (Session.eval e ctx term)
              (Context.slot_value e.Session.core ctx slot)
          with Core.Mismatch ->
            Session.fail e expr.first
              (Printf.sprintf
                 "this dot pattern is %s, but the position is forced to be %s"
                 (Session.show_term e ctx term)
                 (Session.show e ctx
                    (Context.slot_value e.Session.core ctx slot)))))
    (List.rev row.Session.dots)

(* A leaf that cannot reuse a clause's checked body. It checks the body
   again under its own refinement, as before decision 1351. *)
exception Unmatched

(* Replace the variables of a term over [count] outer slots, where
   [image slot] is the replacement for [slot] over the outer context of
   the result. A negative slot is a rigid placeholder outside every
   context, such as the one quotation gives an escaping variable. Bound
   variables are kept and replacements move under them. An unchanged
   subterm is shared. *)
let substitute_slots ?(depth = 0) count (image : int -> Core.term) term =
  let rec shift cutoff amount term =
    match term with
    | Core.Var index when index >= cutoff -> Core.Var (index + amount)
    | Core.Var _ | Core.Def _ | Core.Con _ | Core.Meta _ | Core.Lit _
    | Core.Sort
        ( Core.Omega _ | Core.Strict_omega _ | Core.Proposition_omega _
        | Core.Interval_universe | Core.Level_universe | Core.Size_universe ) ->
        term
    | Core.Lam (binder, body) ->
        let binder' = Core.map_binder_terms (shift cutoff amount) binder
        and body' = shift (cutoff + 1) amount body in
        if binder' == binder && body' == body then term
        else Core.Lam (binder', body')
    | Core.Pi (binder, domain, body) ->
        let binder' = Core.map_binder_terms (shift cutoff amount) binder
        and domain' = shift cutoff amount domain
        and body' = shift (cutoff + 1) amount body in
        if binder' == binder && domain' == domain && body' == body then term
        else Core.Pi (binder', domain', body')
    | Core.App (fn, argument) ->
        let fn' = shift cutoff amount fn
        and argument' = shift cutoff amount argument in
        if fn' == fn && argument' == argument then term
        else Core.App (fn', argument')
    | Core.Proj (record, field, projection) ->
        let record' = shift cutoff amount record in
        if record' == record then term
        else Core.Proj (record', field, projection)
    | Core.Sort (Core.Universe level) ->
        let level' = shift cutoff amount level in
        if level' == level then term else Core.Sort (Core.Universe level')
    | Core.Sort (Core.Proposition level) ->
        let level' = shift cutoff amount level in
        if level' == level then term else Core.Sort (Core.Proposition level')
    | Core.Sort (Core.Strict level) ->
        let level' = shift cutoff amount level in
        if level' == level then term else Core.Sort (Core.Strict level')
  in
  let rec go depth term =
    match term with
    | Core.Var index when index < depth -> term
    | Core.Var index ->
        let replacement = image (count - 1 - (index - depth)) in
        if depth = 0 then replacement else shift 0 depth replacement
    | Core.Def _ | Core.Con _ | Core.Meta _ | Core.Lit _
    | Core.Sort
        ( Core.Omega _ | Core.Strict_omega _ | Core.Proposition_omega _
        | Core.Interval_universe | Core.Level_universe | Core.Size_universe ) ->
        term
    | Core.Lam (binder, body) ->
        let binder' = Core.map_binder_terms (go depth) binder
        and body' = go (depth + 1) body in
        if binder' == binder && body' == body then term
        else Core.Lam (binder', body')
    | Core.Pi (binder, domain, body) ->
        let binder' = Core.map_binder_terms (go depth) binder
        and domain' = go depth domain
        and body' = go (depth + 1) body in
        if binder' == binder && domain' == domain && body' == body then term
        else Core.Pi (binder', domain', body')
    | Core.App (fn, argument) ->
        let fn' = go depth fn and argument' = go depth argument in
        if fn' == fn && argument' == argument then term
        else Core.App (fn', argument')
    | Core.Proj (record, field, projection) ->
        let record' = go depth record in
        if record' == record then term
        else Core.Proj (record', field, projection)
    | Core.Sort (Core.Universe level) ->
        let level' = go depth level in
        if level' == level then term else Core.Sort (Core.Universe level')
    | Core.Sort (Core.Proposition level) ->
        let level' = go depth level in
        if level' == level then term else Core.Sort (Core.Proposition level')
    | Core.Sort (Core.Strict level) ->
        let level' = go depth level in
        if level' == level then term else Core.Sort (Core.Strict level')
  in
  go depth term

(* The checked body of a clause, instantiated at a case-tree leaf with
   context [leaf] that reached the clause. The leaf refines the clause's
   own patterns, so matching the clause's argument values against the
   leaf's determines each pattern variable. Every argument and the target
   are compared after the substitution, which guards dotted and forced
   positions. Raises [Unmatched] when the leaf does not determine one. *)
let instantiate_checked e (p : Session.problem) (leaf : Session.ctx) ~expected
    ~row_bindings (checked : Session.checked_clause) =
  let core = e.Session.core in
  let own = checked.Session.checked_ctx in
  let own_level = own.Context.level and level = leaf.Context.level in
  let base = checked.checked_base in
  if level < base || own_level < base then raise Unmatched;
  let own_values =
    Array.of_list (Core.rev_values e.Session.core own.Context.env [])
  and own_bound = Array.of_list (List.rev own.Context.bound)
  and values =
    Array.of_list (Core.rev_values e.Session.core leaf.Context.env [])
  in
  let bound_image = Array.make own_level Null in
  let var slot = Core.Var (level - 1 - slot) in
  (* The arguments of the clause correspond in telescope order. *)
  let arguments exposed count =
    let rec drop count list =
      if count = 0 then list
      else
        match list with
        | [] -> raise Unmatched
        | _ :: rest -> drop (count - 1) rest
    in
    drop count (List.rev exposed)
  in
  let own_arguments =
    arguments checked.checked_exposed checked.checked_base_exposed
  and leaf_arguments =
    arguments p.Session.exposed checked.checked_base_exposed
  in
  let rec zip pairs own_arguments leaf_arguments =
    match (own_arguments, leaf_arguments) with
    | [], rest -> (List.rev pairs, List.length rest)
    | (own : Session.exposed) :: own_rest, (at : Session.exposed) :: leaf_rest
      when own.Session.exposed_visibility = at.Session.exposed_visibility ->
        zip ((own.exposed_slot, at.exposed_slot) :: pairs) own_rest leaf_rest
    | _ -> raise Unmatched
  in
  let argument_pairs, forwarded = zip [] own_arguments leaf_arguments in
  let pairs = List.init base (fun slot -> (slot, slot)) @ argument_pairs in
  let unset slot =
    match bound_image.(slot) with Null -> true | This _ -> false
  in
  let rec match_value own value =
    Core.tick core;
    match Core.force core own with
    | Core.VRigid (slot, [])
      when slot >= 0 && slot < own_level && own_bound.(slot) ->
        if unset slot then
          bound_image.(slot) <- This (Core.quote core level value)
    | Core.VCon (constructor, own_fields) -> (
        match Core.force core value with
        | Core.VCon (other, fields)
          when other = constructor && List.compare_lengths own_fields fields = 0
          ->
            List.iter2
              (fun own value ->
                let own = Core.force_operand e.Session.core own in
                let value = Core.force_operand e.Session.core value in
                match_value own value)
              own_fields fields
        | _ -> ())
    | _ -> ()
  in
  List.iter
    (fun (own_slot, slot) ->
      match Core.force core own_values.(own_slot) with
      | Core.VRigid (bound, [])
        when bound >= 0 && bound < own_level && own_bound.(bound) ->
          if unset bound then bound_image.(bound) <- This (var slot)
      | own -> match_value own values.(slot))
    pairs;
  let image_of_bound slot =
    if slot < 0 then var slot
    else
      match bound_image.(slot) with
      | This term -> term
      | Null -> raise Unmatched
  in
  let images = Array.make own_level Null in
  let named =
    List.filter_map
      (fun (own : Session.binding) ->
        List.find_map
          (fun (binding : Session.binding) ->
            if
              binding.Session.token = own.Session.token
              && String.equal binding.name own.name
              && own.slot >= 0 && own.slot < own_level && binding.slot >= 0
              && binding.slot < level
            then Some (own.slot, binding.slot)
            else None)
          row_bindings)
      checked.checked_bindings
  in
  (* An argument is the leaf's own argument slot, and a pattern variable
     the leaf's slot for the same variable, as when the leaf checked the
     body. The comparisons below confirm both. *)
  List.iter (fun (own, slot) -> images.(own) <- This (var slot)) pairs;
  List.iter (fun (own, slot) -> images.(own) <- This (var slot)) named;
  let image slot =
    if slot < 0 then var slot
    else
      match images.(slot) with
      | This term -> term
      | Null ->
          let term =
            if own_bound.(slot) then image_of_bound slot
            else
              substitute_slots own_level image_of_bound
                (Core.quote core own_level own_values.(slot))
          in
          images.(slot) <- This term;
          term
  in
  let instantiate value =
    Core.eval core leaf.Context.env
      (substitute_slots own_level image (Core.quote core own_level value))
  in
  (* A defined slot's value never mentions the slot itself. *)
  List.iter
    (fun (own_slot, slot) ->
      if
        not
          (Core.convertible core level
             (instantiate own_values.(own_slot))
             values.(slot))
      then raise Unmatched)
    (pairs @ named);
  if
    not
      (Core.convertible core level
         (instantiate checked.checked_target)
         expected)
  then raise Unmatched;
  let rec tree depth = function
    | Core.Body term -> Core.Body (substitute_slots ~depth own_level image term)
    | Core.Bound (term, rest) ->
        Core.Bound
          (substitute_slots ~depth own_level image term, tree (depth + 1) rest)
    | Core.Unreachable -> Core.Unreachable
    | _ -> raise Unmatched
  in
  (tree 0 checked.checked_tree, forwarded)

let rec compile ?(before_index = false) e (p : Session.problem) =
  let normalized, bounds = normalize e p [] in
  let tree =
    match normalized.Session.rows with
    | [] -> (
        match e.Session.clause_mode with
        | Session.Partial owner
        | Session.Absurd_rest owner
        | Session.Check_forced owner
        | Session.Own_context (owner, _)
          when owner = normalized.owner ->
            Core.Unreachable
        | _ ->
            let patterns =
              match p.Session.rows with
              | row :: _ -> row.Session.rest
              | [] -> []
            in
            cover_missing e normalized patterns)
    | row :: _ -> compile_normal ~before_index e normalized row
  in
  List.fold_right (fun term tree -> Core.Bound (term, tree)) bounds tree

(* Upstream reports a missing case unless a type in its telescope, the
   trailing arguments included, has no constructor (decision 0615). *)
and cover_missing e p (patterns : Session.arg_pattern list) =
  (* Coverage.coverageCheck gates only the final checkEmptyTel pass.
     The split heuristic in precomputed_cover still checks emptiness. *)
  match
    if Options.infer_absurd_clauses e.Session.options then empty_argument e p
    else None
  with
  | Some tree -> tree
  | None -> (
      let bind_missing binder domain target patterns =
        let slot = p.Session.ctx.level in
        let ctx = Session.bind e p.ctx "" binder domain in
        let exposed =
          {
            Session.exposed_slot = slot;
            Session.exposed_visibility = binder.Core.visibility;
            Session.exposed_name = binder.name;
          }
        in
        Core.Bind
          (cover_missing e
             {
               p with
               Session.ctx;
               Session.target;
               Session.exposed = exposed :: p.exposed;
             }
             patterns)
      in
      let missing () =
        let arguments =
          List.rev_map
            (fun exposed ->
              Session.show e p.ctx
                (Context.slot_value e.Session.core p.ctx
                   exposed.Session.exposed_slot))
            p.exposed
        in
        Session.fail e p.owner_token
          ("incomplete pattern matching: no clause covers "
          ^ String.concat " "
              (List.map (fun text -> "(" ^ text ^ ")") arguments))
      in
      match Core.force e.core p.target with
      | Core.VPi (binder, domain, closure) ->
          let rest =
            match patterns with
            | arg :: rest
              when Patterns.matches_argument binder arg.Session.visibility
                     arg.argument ->
                rest
            | _ when binder.Core.visibility <> Core.Explicit -> patterns
            | _ -> []
          in
          let target =
            Core.instantiate e.core closure (Core.VRigid (p.ctx.level, []))
          in
          bind_missing binder domain target rest
      | other -> (
          (* Only a written interval pattern exposes the following
             telescope. A lambda on the right does not add a pattern. *)
          match patterns with
          | {
              Session.visibility = Core.Explicit;
              Session.argument = None;
              Session.pattern = Session.P_var _ | Session.P_wild;
              Session.origin;
            }
            :: rest
            when Options.infer_absurd_clauses e.options -> (
              match Session.path_type e other with
              | Some (_, family, _, _) when declared_path_argument e p ->
                  let target =
                    Core.apply e.core family (Core.VRigid (p.ctx.level, []))
                  in
                  bind_missing (Core.explicit "")
                    (Session.interval_type e origin)
                    target rest
              | _ -> missing ())
          | _ -> missing ()))

and compile_normal ~before_index e p row =
  match row.Session.active with
  | [] ->
      if row.rest <> [] then introduce e p row
      else
        let needs_hidden =
          (* Like upstream's [insertImplicitPatterns ExpandLast], a clause
             binds the hidden arguments that follow its last pattern, so
             its body cannot bind them again with a hidden lambda. *)
          row.trailing = Session.As_written
          &&
          match Core.force e.Session.core p.Session.target with
          | Core.VPi (binder, _, _) -> binder.Core.visibility <> Core.Explicit
          | _ -> false
        in
        if needs_hidden then introduce e p row else finish e p row
  | [ (Session.P_con _, slot) ] when row.rest <> [] && lazy_index e p slot ->
      introduce ~before_index:true e p row
  | active ->
      (* Reorder only the two split candidates. Keep the source order
         of fields when [normalize] specializes the rows in each branch. *)
      let active = if before_index then List.rev active else active in
      (* Try another split when its refinements can settle an earlier
         one. A later constructor pattern can supply a constraint even
         when its argument has yet to be introduced. *)
      let pending () =
        row.rest <> []
        &&
        match Core.force e.core p.target with Core.VPi _ -> true | _ -> false
      in
      let rec attempt ~checked ~skipped first = function
        | [] when skipped ->
            (* Upstream tries the variables of the arguments that have yet
               to be introduced, then every variable again with partial
               covering allowed. *)
            if
              pending ()
              && List.exists
                   (fun (argument : Session.arg_pattern) ->
                     match argument.Session.pattern with
                     | Session.P_con _ | Session.P_literal _ | Session.P_as _ ->
                         true
                     | _ -> false)
                   row.rest
            then introduce e p row
            else attempt ~checked:false ~skipped:false None active
        | [] -> (
            match first with
            | Some (token, message) ->
                if pending () then introduce e p row
                else raise (Stuck_split (token, message))
            | None -> raise (Core.Internal "no split to attempt"))
        | (pattern, slot) :: rest -> (
            let token, absurd =
              match pattern with
              | Session.P_con (_, _, token) | Session.P_forced (_, _, token) ->
                  (token, false)
              | Session.P_literal (_, token) -> (token, false)
              | Session.P_absurd token -> (token, true)
              | _ -> (row.rhs.node.token, false)
            in
            if absurd then absurd_shadowing e p.ctx row token;
            match
              Core.force e.core (Context.slot_value e.Session.core p.ctx slot)
            with
            | Core.VRigid (variable, [])
              when checked
                   && (match pattern with
                      | Session.P_con _ -> true
                      | _ -> false)
                   && blocks_later e row rest
                   && (not (own_context e p))
                   && not (precomputed_cover e p variable) ->
                (* As upstream's [split'] without partial covering, leave
                   this variable for a later one. *)
                attempt ~checked ~skipped:true first rest
            | Core.VRigid (variable, []) -> (
                match
                  match pattern with
                  | Session.P_literal _ -> split_literal e p variable token
                  | Session.P_forced _ -> (
                      match
                        Core.force e.core (Context.slot_type p.ctx variable)
                      with
                      | Core.VDef (data, _) when Core.eta_record e.core data ->
                          split e p row variable false token
                      | _ ->
                          raise
                            (Undecided_split
                               (token, "the dotted constructor is not forced")))
                  | Session.P_con _ ->
                      split ~source:slot e p row
                        (projection_source e p variable)
                        false token
                  | _ -> split e p row variable absurd token
                with
                | tree -> tree
                | exception Undecided_split (token, message) ->
                    attempt ~checked ~skipped
                      (if first = None then Some (token, message) else first)
                      rest)
            | Core.VLit literal
              when match pattern with Session.P_literal _ -> true | _ -> false
              ->
                compile e
                  { p with Session.rows = select_literal e p slot literal }
            | Core.VDef _ when absurd && erased_field e p slot -> (
                (* An irrelevant constructor field has no variable to split,
                   but an absurd pattern only needs its type to be empty.
                   Another split may still refine that type. *)
                match absurd_field e p row slot token with
                | tree -> tree
                | exception Undecided_split (token, message) ->
                    attempt ~checked ~skipped
                      (if first = None then Some (token, message) else first)
                      rest)
            | other ->
                Session.fail e token
                  ("cannot match on " ^ Session.show e p.ctx other
                 ^ ": it is not a variable or a constructor"))
      in
      attempt ~checked:true ~skipped:false None active

(* A clause compiled alone for its own context has no missing cases to
   report, so the choice of split cannot change coverage. *)
and own_context e (p : Session.problem) =
  match e.Session.clause_mode with
  | Session.Own_context (owner, _) -> owner = p.Session.owner
  | _ -> false

(* Whether the first clause has another blocking position after these
   patterns: a constructor or literal pattern on a variable, or one in an
   argument that has yet to be introduced. Upstream never skips its last
   blocking variable. *)
and blocks_later e (row : Session.row) rest =
  let rec constrains = function
    | Session.P_con _ | Session.P_forced _ | Session.P_literal _ -> true
    | Session.P_as (_, _, pattern) -> constrains pattern
    | Session.P_var _ | Session.P_wild | Session.P_dot _ | Session.P_absurd _ ->
        false
  in
  (* A pattern at a position that is no longer a variable counts as well:
     when it is the only one left, every pattern is tried again. *)
  List.exists
    (fun (pattern, _) ->
      Core.tick e.Session.core;
      constrains pattern)
    rest
  || List.exists
       (fun (argument : Session.arg_pattern) ->
         constrains argument.Session.pattern)
       row.Session.rest

(* Upstream's [cover] tries the blocking variables of the first clause in
   order. Unless partial covering is allowed, [split'] refuses a variable
   when every remaining clause has a constructor pattern there and the
   split would add a case for another constructor whose telescope has no
   empty type. Its missing cases are reported rather than shown empty by
   deeper splits, so the choice of variable decides coverage. *)
and precomputed_cover e p variable =
  let owns = aliases e p variable in
  let rec constructors = function
    | Session.P_con (ids, _, _) | Session.P_forced (ids, _, _) -> Some ids
    | Session.P_as (_, _, pattern) -> constructors pattern
    | Session.P_var _ | Session.P_wild | Session.P_dot _ | Session.P_absurd _
    | Session.P_literal _ ->
        None
  in
  let rec gather used = function
    | [] -> Some used
    | (row : Session.row) :: rows -> (
        match
          List.find_map
            (fun (pattern, slot) ->
              Core.tick e.Session.core;
              if owns slot then constructors pattern else None)
            row.Session.active
        with
        | Some ids -> gather (ids @ used) rows
        | None -> None)
  in
  match gather [] p.Session.rows with
  | None -> true
  | Some used -> (
      match Indices.constructor_cases e p variable with
      | None -> true
      | Some (_, cases) ->
          Array.for_all
            (fun (constructor, _, outcome) ->
              Core.tick e.core;
              List.mem constructor used
              ||
              match outcome with
              | Indices.Excluded | Indices.Undecided _ -> true
              | Indices.Refined (ctx, value) ->
                  let ctx =
                    Session.refine e ctx ~flexible:p.flexible variable value
                  in
                  empty_telescope e
                    {
                      p with
                      Session.ctx;
                      Session.target = refresh_target e ctx p.target;
                    })
            cases)

(* Whether an argument of the case has an empty type, including the
   arguments that the clauses have yet to introduce, as upstream inserts
   the trailing arguments before it checks the telescope. *)
and empty_telescope e (p : Session.problem) =
  Option.is_some (empty_argument e p)
  ||
  match Core.force e.Session.core p.Session.target with
  | Core.VPi (binder, domain, closure) ->
      let slot = p.ctx.level in
      let ctx = Session.bind e p.ctx "" binder domain in
      let target = Core.instantiate e.core closure (Core.VRigid (slot, [])) in
      empty_telescope e { p with Session.ctx; Session.target }
  | _ -> false

and split_literal e p variable token =
  (* Agda does not track the literals that a dot pattern excludes, so its
     exactness and reachability differ from this case tree there. *)
  if
    List.exists
      (fun (row : Session.row) -> row.Session.dots <> [])
      p.Session.rows
  then (
    Session.undecided e token CoverageNoExactSplit;
    Session.undecided e token UnreachableClauses);
  if variable < p.flexible then
    Session.fail e token
      "cannot match on a variable that is bound outside this definition";
  if
    (Context.slot_binder p.ctx variable).Core.irrelevant
    && e.Session.erasing = 0
  then Session.fail e token "cannot match on an irrelevant argument";
  if
    (Context.slot_binder p.ctx variable).Core.erased && e.compile_time = 0
    && not (erased_split e p variable)
  then Session.unsupported e token "a match on an erased argument";
  let owns = aliases e p variable in
  let rec key = function
    | [] -> None
    | (Session.P_literal (literal, token), slot) :: rest ->
        Core.tick e.core;
        if owns slot then (
          require_literal_type e p.ctx slot literal token;
          Some literal)
        else key rest
    | _ :: rest ->
        Core.tick e.core;
        key rest
  in
  let cases = ref (Literal_cases.of_list []) and fallback = ref [] in
  List.iteri
    (fun index row ->
      Core.tick e.core;
      let entry = (index, row) in
      match key row.Session.active with
      | None -> fallback := entry :: !fallback
      | Some literal ->
          cases :=
            Literal_cases.update literal
              (function
                | None -> Some [ entry ] | Some rows -> Some (entry :: rows))
              !cases)
    p.rows;
  let fallback = List.rev !fallback in
  let order (left, _) (right, _) =
    Core.tick e.core;
    Int.compare left right
  in
  let branch (literal, rows) =
    Core.tick e.core;
    let rows = List.map snd (List.merge order (List.rev rows) fallback) in
    let rows = mark_inexact e p.ctx variable rows in
    let ctx =
      Session.refine e p.ctx ~flexible:p.flexible variable (Core.VLit literal)
    in
    let target = refresh_target e ctx p.target in
    (literal, compile e { p with Session.ctx; Session.rows; Session.target })
  in
  let cases =
    Iarray.of_list (List.map branch (Literal_cases.bindings !cases))
  in
  let fallback = compile e { p with Session.rows = List.map snd fallback } in
  Core.Split_literal { slot = variable; cases; fallback }

and introduce ?(before_index = false) e p (first : Session.row) =
  let target =
    match Core.force e.Session.core p.Session.target with
    | Core.VFlex _ as target when first.Session.trailing = Session.Let_binding
      -> (
        (* Let arguments are lambda binders. As for a checked lambda,
           the next unnamed argument can determine a missing Pi. *)
        match first.rest with
        | {
            Session.argument = None;
            Session.pattern = (Session.P_var _ | Session.P_wild) as pattern;
            Session.visibility;
            Session.origin;
          }
          :: _ ->
            let name =
              match pattern with Session.P_var (name, _) -> name | _ -> "_"
            in
            let binder = { (Core.explicit name) with Core.visibility } in
            Option.value
              (Metas.refine_to_function e p.ctx origin binder target)
              ~default:target
        | _ -> target)
    | target -> target
  in
  match target with
  | Core.VBlocked (_, _, blocker)
    when blocker >= 0 && Instances.resolve_blocker e blocker ->
      (* An instance can compute the next binder of a pattern lambda.
         The expected result may determine the selected instance's fresh
         parameters. Replay its equations before inspecting the pattern. *)
      Core.tick e.core;
      if Core.postponed e.core <> [] then Metas.retry_equations e;
      introduce e p first
  | Core.VPi (binder, domain, closure) ->
      let slot = p.ctx.level in
      let ctx = Session.bind e p.ctx "" binder domain in
      let target = Core.instantiate e.core closure (Core.VRigid (slot, [])) in
      let rows =
        List.map
          (fun row ->
            match row.Session.rest with
            | pattern :: rest
              when Patterns.matches_argument binder pattern.Session.visibility
                     pattern.argument ->
                Patterns.absorb { row with Session.rest } (pattern.pattern, slot)
            | _ when binder.Core.visibility <> Core.Explicit -> row
            | [] -> (
                match row.trailing with
                | Session.As_written | Session.Let_binding ->
                    {
                      row with
                      Session.trailing =
                        Session.Forward
                          { first_slot = slot; expected = p.target };
                    }
                | Session.Forward _ -> row)
            | pattern :: _ ->
                Session.fail e pattern.Session.origin
                  "unexpected hidden argument pattern")
          p.rows
      in
      let exposed =
        {
          Session.exposed_slot = slot;
          Session.exposed_visibility = binder.visibility;
          Session.exposed_name = binder.name;
        }
      in
      Core.Bind
        (compile ~before_index e
           {
             p with
             Session.ctx;
             Session.target;
             Session.rows;
             Session.exposed = exposed :: p.exposed;
           })
  | other -> (
      let token =
        match first.rest with
        | pattern :: _ -> pattern.Session.origin
        | [] -> first.rhs.node.token
      in
      match Session.path_type e other with
      | Some (_, family, x, y) -> path_slot e p token family x y
      | None -> (
          match first.rest with
          | {
              Session.visibility = Core.Implicit | Core.Instance;
              Session.argument = Some _;
              _;
            }
            :: _ ->
              Session.fail e token "unexpected hidden argument pattern"
          | _ ->
              Session.fail e token
                ("too many arguments: the remaining type is "
               ^ Session.show e p.ctx other)))

(* A clause pattern beyond the arguments of a path type binds an interval
   variable, as upstream's interval patterns do. Every clause must bind it,
   and each body is checked against the endpoints. *)
and path_slot e p token family x y =
  let interval = Session.interval_type e token in
  let slot = p.Session.ctx.level in
  let rows =
    List.map
      (fun (row : Session.row) ->
        match row.Session.rest with
        | pattern :: rest
          when pattern.Session.visibility = Core.Explicit
               && pattern.argument = None ->
            Patterns.absorb { row with Session.rest } (pattern.pattern, slot)
        | _ ->
            Session.unsupported e token
              "a path defined by clauses that do not all bind its interval \
               variable")
      p.rows
  in
  let ctx = Session.bind e p.ctx "" (Core.explicit "") interval in
  let exposed =
    {
      Session.exposed_slot = slot;
      Session.exposed_visibility = Core.Explicit;
      Session.exposed_name = "";
    }
  in
  Core.Bind
    (compile e
       {
         p with
         Session.ctx;
         Session.target =
           Core.apply e.Session.core family (Core.VRigid (slot, []));
         Session.rows;
         Session.exposed = exposed :: p.exposed;
         Session.boundaries = path_boundary slot x y :: p.boundaries;
       })

(* The body of a clause that binds interval variables for a path is each
   endpoint of that path where the variable is the endpoint. *)
and check_boundaries e (p : Session.problem) ctx token term =
  (* Only completed unary points can peel a constructor after
     [boundary_call]. Charge each step, then rebuild a single blocked
     call at a bare variable. Keep the original call if any branch
     is unavailable. Termination still sees the entire source term. *)
  let reduce_point value =
    match (e.Session.point_split, Core.observed e.Session.core value) with
    | ( Some { Session.owner_id; data_id; arity = 1; points },
        Core.VBlocked
          ( id,
            [
              Core.EApp
                { Core.operand_raw = Core.VCon (constructor, [ field ]) };
            ],
            blocker ) )
      when id = owner_id && id = p.Session.owner
           && blocker = Core.undefined id
           && e.core.operand_capture = None
           && (not (Core.rewriting_active e.core))
           && not (Session.Ids.mem e.session.seals id) ->
        let field = Core.force_operand e.Session.core field in
        let rec descend constructor field =
          Core.tick e.core;
          let info = Session.constructor_of e constructor in
          if info.Core.datatype <> data_id || info.fields <> 1 then value
          else
            match points.(info.ordinal) with
            | Some
                ( 1,
                  Core.Bound
                    ( Core.Var 0,
                      Core.Body (Core.App (Core.Def callee, Core.Var 0)) ) )
              when callee = id -> (
                match field with
                | Core.VRigid (_, []) -> Core.apply_global e.core id [ field ]
                | Core.VCon (next, [ arg ]) ->
                    let arg = Core.force_operand e.Session.core arg in
                    descend next arg
                | _ -> value)
            | _ -> value
        in
        descend constructor field
    | _ -> value
  in
  List.iter
    (fun boundary ->
      let slot = boundary.Session.interval_slot in
      List.iter
        (fun (name, expected) ->
          let endpoint =
            match Session.builtin e name with
            | Some id -> Core.VDef (id, [])
            | None -> raise (Core.Internal "a path type without its endpoints")
          in
          let at = Session.refine e ctx ~flexible:slot slot endpoint in
          let actual = Core.eval e.Session.core at.Context.env term in
          (* The endpoint is a function of the arguments that later
             patterns bind. *)
          let expected = apply_endpoint e p at boundary expected in
          Core.set_origin e.core token;
          try
            Core.equate e.core ctx.Context.level (reduce_point actual)
              (reduce_point expected)
          with Core.Mismatch ->
            Session.fail e token
              (Printf.sprintf "%s != %s at the endpoint %s of the path"
                 (Session.show e at actual)
                 (Session.show e at expected)
                 (if name = "IZERO" then "i0" else "i1")))
        [ ("IZERO", boundary.at_zero); ("IONE", boundary.at_one) ])
    p.Session.boundaries

(* Agda scope checks the right-hand side of an absurd clause, warns that it
   should be omitted, and ignores it. *)
and absurd_clause e p (row : Session.row) token =
  let node = row.Session.rhs.node in
  if
    node.Session.where_ <> None
    || node.rewrites <> [] || node.using_ <> [] || node.withs <> []
  then
    Session.unsupported e token "an absurd clause with auxiliary declarations";
  match node.body with
  | None -> ()
  | Some body ->
      if Heads.scope_only e p.Session.ctx (row_variables row) body then
        Session.warn e body.first AbsurdPatternRequiresAbsentRHS
          "The right-hand side must be omitted if there is an absurd pattern, \
           () or {}, in the left-hand side."
      else
        Session.unsupported e body.first
          "the right-hand side of an absurd clause in this form"

(* The names that the patterns of a clause bind, matched or not yet. *)
and row_variables (row : Session.row) =
  let rec pattern names = function
    | Session.P_var (name, _) -> name :: names
    | Session.P_as (name, _, inner) -> pattern (name :: names) inner
    | Session.P_con (_, arguments, _) | Session.P_forced (_, arguments, _) ->
        List.fold_left argument names arguments
    | Session.P_wild | Session.P_literal _ | Session.P_dot _
    | Session.P_absurd _ ->
        names
  and argument names (arg : Session.arg_pattern) =
    pattern names arg.Session.pattern
  in
  let names =
    List.map
      (fun (binding : Session.binding) -> binding.Session.name)
      row.Session.bindings
  in
  let names =
    List.fold_left (fun names (p, _) -> pattern names p) names row.active
  in
  List.fold_left argument names row.rest

and absurd_field e p (row : Session.row) slot token =
  absurd_clause e p row token;
  if not (Indices.uninhabited e p slot) then
    raise
      (Undecided_split
         ( token,
           "this pattern is not absurd: the type "
           ^ Session.show e p.Session.ctx (Context.slot_type p.ctx slot)
           ^ " is not known to be empty" ));
  other_absurd_patterns e p row token;
  Core.Unreachable

(* Agda checks every pattern of an absurd clause on its own: each absurd
   pattern needs an empty type and each constructor pattern a possible case.
   In the case tree an absurd pattern only closes the clause.
   [check_absurd_clauses] continues each absurd clause alone from the root
   in [Absurd_rest] mode, where a missing case is unreachable and this
   function continues the clause past each absurd pattern. *)
and other_absurd_patterns e p (row : Session.row) token =
  let rec constrains = function
    | Session.P_absurd absurd -> absurd <> token
    | Session.P_con _ | Session.P_forced _ | Session.P_literal _ -> true
    | Session.P_as (_, _, pattern) -> constrains pattern
    | Session.P_var _ | Session.P_wild | Session.P_dot _ -> false
  in
  if
    (match e.Session.clause_mode with
    | Session.Absurd_rest _ -> true
    | _ -> false)
    && (List.exists (fun (pattern, _) -> constrains pattern) row.Session.active
       || List.exists
            (fun (argument : Session.arg_pattern) ->
              constrains argument.Session.pattern)
            row.rest)
  then (
    let active =
      List.filter
        (fun (pattern, _) ->
          match pattern with
          | Session.P_absurd absurd -> absurd <> token
          | _ -> true)
        row.active
    in
    let outer = e.clause_mode in
    e.clause_mode <- Session.Absurd_rest p.Session.owner;
    Fun.protect
      ~finally:(fun () -> e.clause_mode <- outer)
      (fun () ->
        ignore
          (compile e { p with Session.rows = [ { row with Session.active } ] })))
  else row.rhs.node.used <- true

(* In [refl] at [p .fst .snd ≡ q .snd .fst], solving either
   projected field in isolation can lose the sibling fields needed
   later. Expose a flexible eta record by the ordinary record split
   before checking the equality. Prefer the longer projection chain.
   The split replaces one neutral source by its constructor. *)
and projection_source e (p : Session.problem) variable =
  match Core.force e.Session.core (Context.slot_type p.ctx variable) with
  | Core.VDef (id, Core.EApp right :: Core.EApp left :: _)
    when Session.builtin e "EQUALITY" = Some id -> (
      let available slot =
        slot >= p.flexible && slot < p.ctx.level && slot <> variable
        &&
        let binder = Context.slot_binder p.ctx slot in
        (not (binder.Core.irrelevant || binder.erased))
        &&
        match
          ( Core.force e.core (Context.slot_value e.core p.ctx slot),
            Core.force e.core (Context.slot_type p.ctx slot) )
        with
        | Core.VRigid (i, []), Core.VDef (data, _) when i = slot && data >= 0
          -> (
            match Session.datatype_of e data with
            | Some
                {
                  Core.record = true;
                  eta = true;
                  defined = true;
                  projections = [| _; _ |];
                  irrelevant = [| false; false |];
                  _;
                } ->
                not (Core.global e.core data).Core.sealed
            | _ -> false)
        | _ -> false
      in
      let read operand =
        Core.force e.core (Core.force_operand e.core operand)
      in
      let projected = function
        | [ Core.EProj _ ]
        | [ Core.EProj _; Core.EProj _ ]
        | [ Core.EProj _; Core.EProj _; Core.EProj _ ] ->
            true
        | _ -> false
      in
      match (read left, read right) with
      | Core.VRigid (x, xs), Core.VRigid (y, ys)
        when x <> y && projected xs && projected ys ->
          let a, b =
            if List.length xs > List.length ys then (x, y) else (y, x)
          in
          if available a then a else if available b then b else variable
      | _ -> variable)
  | _ -> variable

and split ?source e p (row : Session.row) variable absurd token =
  if absurd then absurd_clause e p row token;
  (* An index equation can identify a fresh field with a captured
     variable. The pattern belongs to that field. Keep the captured
     slot as the discriminant and refresh its dependents below. *)
  (if variable < p.Session.flexible then
     let local_field =
       match source with
       | Some slot when slot >= p.flexible && aliases e p variable slot ->
           let binder = Context.slot_binder p.ctx slot in
           not (binder.Core.irrelevant || binder.erased)
       | _ -> false
     in
     if not local_field then
       Session.fail e token
         "cannot match on a variable that is bound outside this definition");
  if e.Session.instance_obligations <> [] then
    resolve_split_domain e (Context.slot_type p.ctx variable);
  (* Under an irrelevant field nothing is used relevantly, so an irrelevant
     argument may be matched there as any other. A proof follows the rule
     for Prop below instead. *)
  if
    (Context.slot_binder p.ctx variable).Core.irrelevant && (not absurd)
    && e.erasing = 0
    && not (Session.proposition e p.ctx (Context.slot_type p.ctx variable))
  then Session.fail e token "cannot match on an irrelevant argument";
  let erased_scrutinee =
    (Context.slot_binder p.ctx variable).Core.erased && (not absurd)
    && e.compile_time = 0
    && not (erased_split e p variable)
  in
  match
    match Indices.constructor_cases e p variable with
    | None when not (absurd || erased_scrutinee) ->
        Indices.recursive_path_cases e p variable token
    | result -> result
  with
  | None
    when absurd && Indices.is_one_empty e (Context.slot_type p.ctx variable) ->
      other_absurd_patterns e p row token;
      Core.Unreachable
  | None -> (
      let message =
        "cannot match on a value of type "
        ^ Session.show e p.ctx (Context.slot_type p.ctx variable)
        ^ ": it is not a defined datatype"
      in
      (* A type that a stuck call computes, such as [Levels n], may become
         a datatype once another split refines [n]. *)
      match Core.force e.core (Context.slot_type p.ctx variable) with
      | Core.VDef (data, _) when Session.Ids.mem e.session.higher_inductive data
        ->
          Session.unsupported e token
            "pattern matching on higher inductive types"
      | Core.VBlocked _ | Core.VFlex _ ->
          raise (Undecided_split (token, message))
      | _ -> Session.fail e token message)
  | Some (data, _) when (Core.global e.core data).Core.sealed ->
      Session.fail e token
        ("cannot split on abstract data type "
        ^ Core.short_name (Core.global e.core data).Core.name)
  | Some (data, _) when Session.Ids.mem e.session.coinductive data ->
      Session.fail e token
        "pattern matching on coinductive types is not allowed"
  | Some (data, _)
    when (not absurd)
         && (match Session.datatype_of e data with
            | Some { Core.record = true; _ } ->
                Session.Ids.mem e.session.inductive_records data
            | _ -> true)
         && proposition_datatype e data
         && not (Session.proposition e p.ctx p.target) ->
      (* As upstream: a proof can only decide another proof. Matching on
         its constructors for a value in Set would tell apart proofs that
         are all equal. An absurd pattern leaves no case to tell apart,
         and a record in Prop has only proofs to give, unless it is
         inductive. *)
      Session.fail e token
        "cannot split on a datatype in Prop unless the target is in Prop"
  | Some (data, _)
    when (not absurd) && Session.Ids.mem e.session.unmatchable data ->
      Session.fail e token
        ("cannot match on the record "
        ^ Core.short_name (Core.global e.core data).Core.name
        ^ ": it has no eta-equality and no pattern directive")
  | Some (data, cases) ->
      if not absurd then check_fibrant_split e p variable data token;
      let name constructor =
        Core.short_name (Core.global e.core constructor).Core.name
      in
      (* Decide every constructor before compiling any branch, so an
         undecided split leaves no trace. *)
      Array.iter
        (fun ((constructor, _, outcome) as case) ->
          match outcome with
          | Indices.Undecided reason ->
              raise
                (Undecided_split
                   ( token,
                     Printf.sprintf
                       "cannot decide whether the constructor %s applies: %s"
                       (name constructor) reason ))
          | Indices.Refined _
            when absurd && not (Indices.excluded e p data case) ->
              raise
                (Undecided_split
                   ( token,
                     Printf.sprintf
                       "this pattern is not absurd: the constructor %s applies"
                       (name constructor) ))
          | Indices.Refined _ | Indices.Excluded -> ())
        cases;
      if erased_scrutinee then erased_match_cases e p variable token data cases;
      let indexed =
        match Session.datatype_of e data with
        | Some { Core.indices; _ } -> indices > 0 && not absurd
        | None -> false
      in
      if indexed then check_prop_transport e p row variable data cases;
      let index_shapes = ref None in
      let remember ordinal (ctx : Session.ctx) =
        match
          index_refinements e p.ctx (ctx.Context.level - 1 - variable) ctx
        with
        | [] -> ()
        | facts ->
            let shapes =
              match !index_shapes with
              | Some shapes -> shapes
              | None ->
                  let shapes = Array.make (Array.length cases) [] in
                  index_shapes := Some shapes;
                  shapes
            in
            shapes.(ordinal) <- facts
      in
      let points =
        if Session.Ids.mem e.session.higher_inductive data then
          Array.make (Array.length cases) None
        else [||]
      in
      let branches =
        Iarray.init (Array.length cases) (fun ordinal ->
            let _, fields, outcome = cases.(ordinal) in
            match outcome with
            | Indices.Excluded | Indices.Undecided _ -> None
            | Indices.Refined _ when absurd -> None
            | Indices.Refined (ctx, value) ->
                if indexed then remember ordinal ctx;
                (* What a match on an erased argument binds is erased too. *)
                let ctx =
                  if erased_scrutinee then Context.erase_from p.ctx.level ctx
                  else ctx
                in
                let ctx =
                  Session.refine e ctx ~flexible:(min p.flexible variable)
                    variable value
                in
                let target = refresh_target e ctx p.target in
                if indexed then
                  check_indexed_motive e row token p.ctx p.target ctx target;
                (* Agda splits a record with eta lazily. *)
                let rows =
                  match Session.datatype_of e data with
                  | Some { Core.record = true; Core.eta = true; _ } -> p.rows
                  | _ -> mark_inexact e p.ctx variable p.rows
                in
                let boundaries =
                  let recursive slot =
                    recursive_boundary e p ctx fields slot (fun env ->
                        Core.apply_global e.core p.owner
                          (owner_arguments e p env))
                  in
                  let call env =
                    boundary_call e p token data points variable env
                  in
                  match Core.path_constructor e.core value with
                  | Some (id, _, Core.Higher_faces coordinates) ->
                      let boundary =
                        if (Session.constructor_of e id).Core.fields = 0 then
                          fun slot ->
                          recursive_boundary e p ctx fields slot call
                        else recursive
                      in
                      List.fold_left
                        (fun boundaries -> function
                          | { Core.operand_raw = Core.VRigid (slot, []) } ->
                              boundary slot :: boundaries
                          | _ ->
                              raise
                                (Core.Internal
                                   "path split without a fresh interval"))
                        p.boundaries
                        (List.rev
                           (Core.observed_fields e.Session.core coordinates))
                  | Some
                      ( _,
                        _,
                        Core.Square_faces
                          (Core.VRigid (i, []), Core.VRigid (j, [])) ) ->
                      recursive_boundary e p ctx fields i call
                      :: recursive_boundary e p ctx fields j call
                      :: p.boundaries
                  | Some
                      ( _,
                        _,
                        Core.Line_faces
                          (Core.VRigid (slot, []), Core.VCon _, Core.VCon _) )
                    when not (Indices.direct_argument p variable) ->
                      recursive_boundary e p ctx fields slot call
                      :: p.boundaries
                  | Some (_, _, Core.Line_faces (Core.VRigid (slot, []), _, _))
                    when not (Indices.direct_argument p variable) ->
                      recursive slot :: p.boundaries
                  | Some (_, _, Core.Line_faces (Core.VRigid (slot, []), x, y))
                    ->
                      let endpoint point =
                        call ({ Core.operand_raw = point } :: List.tl p.ctx.env)
                      in
                      path_boundary slot (endpoint x) (endpoint y)
                      :: p.boundaries
                  | Some _ ->
                      raise
                        (Core.Internal "path split without a fresh interval")
                  | None -> p.boundaries
                in
                let branch =
                  let problem =
                    {
                      p with
                      Session.ctx;
                      Session.target;
                      Session.rows;
                      Session.boundaries;
                    }
                  in
                  if
                    boundaries != p.boundaries && (not indexed)
                    && Indices.direct_argument p variable
                    && p.ctx.level = p.flexible + List.length p.exposed
                  then (
                    let previous = e.point_split in
                    e.point_split <-
                      Some
                        {
                          Session.owner_id = p.owner;
                          Session.data_id = data;
                          Session.arity = p.ctx.level;
                          Session.points;
                        };
                    Fun.protect
                      ~finally:(fun () -> e.point_split <- previous)
                      (fun () -> Some (fields, compile e problem)))
                  else Some (fields, compile e problem)
                in
                if Array.length points > 0 then points.(ordinal) <- branch;
                branch)
      in
      if absurd then other_absurd_patterns e p row token;
      Core.Split
        {
          slot = variable;
          data;
          branches;
          index_refinements = Option.map Iarray.of_array !index_shapes;
        }

and finish e p (row : Session.row) =
  match e.Session.clause_mode with
  | Session.Check_forced owner when owner = p.Session.owner ->
      row.rhs.node.used <- true;
      Core.Unreachable
  | _ ->
      if row.Session.erased_pattern then
        Session.erased_position e true (fun () -> finish_in_scope e p row)
      else finish_in_scope e p row

and finish_in_scope e p (row : Session.row) =
  match e.Session.clause_modules with
  | [] -> finish_clause e p row
  | modules ->
      let scope = e.scope in
      List.iter
        (fun (token, name, contents, _) ->
          if token < row.Session.rhs.node.token then
            Imports.install_where e token name contents ~public:false)
        (List.rev modules);
      let tree = finish_clause e p row in
      e.scope <- scope;
      tree

and finish_clause e p (row : Session.row) =
  match e.Session.clause_mode with
  | Session.Own_context (owner, _)
    when owner = p.Session.owner && p.boundaries <> [] ->
      (* A path clause's endpoints can run the clauses before it, which
         only the case tree compiles. It keeps leaf checking. *)
      Core.Unreachable
  | Session.Own_context (owner, own) when owner = p.Session.owner ->
      (* Only the clause's own patterns refined this context. Its dot
         patterns are checked before the body, as in Agda's left-hand
         side checking. Leaf diagnostics are reported, and dot patterns
         checked again, where the case tree uses the clause. *)
      let ctx = name_slots e p row in
      own.Session.own_reached <- true;
      own.own_commit ();
      check_dots e ctx row;
      let tree = finish_rhs e p ctx row in
      own.own_result <-
        Some
          {
            Session.checked_node = row.rhs.node;
            Session.checked_ctx = ctx;
            Session.checked_bindings = row.bindings;
            Session.checked_target = p.target;
            Session.checked_exposed = p.exposed;
            Session.checked_base = 0;
            Session.checked_base_exposed = 0;
            Session.checked_tree = tree;
          };
      Core.Unreachable
  | _ -> finish_leaf e p row

and finish_leaf e p (row : Session.row) =
  let ctx = name_slots e p row in
  shadowed_constructors e ctx row;
  inexact_clause e p row;
  check_dots e ctx row;
  let own_or_leaf () =
    match
      List.find_opt
        (fun (checked : Session.checked_clause) ->
          checked.Session.checked_node == row.rhs.node)
        e.checked_clauses
    with
    | Some checked -> (
        match checked_leaf e p ctx row checked with
        | tree -> tree
        | exception Unmatched -> finish_rhs e p ctx row)
    | None -> finish_rhs e p ctx row
  in
  match e.clause_mode with
  | Session.Uses_clause_functions { owner; parameters; initial_level; helpers }
    when owner = p.owner -> (
      match List.assq_opt row.rhs.node helpers with
      | None -> own_or_leaf ()
      | Some _ when p.boundaries <> [] ->
          Session.unsupported e row.rhs.node.token
            "a clause function for a clause that binds an interval variable"
      | Some helper ->
          let rec used (node : Session.node) =
            node.Session.used <- true;
            List.iter used node.children
          in
          used row.rhs.node;
          let add term slot =
            Core.App (term, Core.Var (ctx.level - 1 - slot))
          in
          let base = ref (Core.Def helper) in
          for slot = 0 to parameters - 1 do
            base := add !base slot
          done;
          (* A with-function exposes parameters and aliases that already
             existed before compilation. Only newly bound arguments remain. *)
          let call =
            List.fold_right
              (fun exposed call ->
                let slot = exposed.Session.exposed_slot in
                if slot < initial_level then call else add call slot)
              p.exposed !base
          in
          if not (Kernel.verify e ctx call p.target) then
            Session.fail e row.rhs.node.token
              "the checked clause does not have the branch's type";
          Core.Body call)
  | _ -> own_or_leaf ()

(* Use the body checked under the clause's own patterns. Arguments that
   only other clauses bind are forwarded to it, as in [finish_rhs]. *)
and checked_leaf e p ctx (row : Session.row) checked =
  let expected, first_slot =
    match row.Session.trailing with
    | Session.As_written | Session.Let_binding -> (p.Session.target, None)
    | Session.Forward { first_slot; expected } ->
        (Session.refresh e ctx expected, Some first_slot)
  in
  (* A leaf under a path split checks its endpoints with the clauses
     compiled so far. It checks the body again there. *)
  if p.boundaries <> [] then raise Unmatched;
  let tree, forwarded =
    instantiate_checked e p ctx ~expected ~row_bindings:row.Session.bindings
      checked
  in
  let tree =
    match (first_slot, forwarded) with
    | None, 0 -> tree
    | Some first_slot, forwarded ->
        let rec suffix slots = function
          | argument :: rest when argument.Session.exposed_slot >= first_slot ->
              suffix (argument.exposed_slot :: slots) rest
          | _ -> slots
        in
        let slots = suffix [] p.exposed in
        if List.compare_length_with slots forwarded <> 0 then raise Unmatched;
        let[@tail_mod_cons] rec forward level = function
          | Core.Body term ->
              let apply term slot =
                Core.App (term, Core.Var (level - 1 - slot))
              in
              Core.Body (List.fold_left apply term slots)
          | Core.Bound (term, next) ->
              Core.Bound (term, forward (level + 1) next)
          | _ -> raise Unmatched
        in
        forward ctx.Context.level tree
    | None, _ -> raise Unmatched
  in
  row.rhs.node.used <- true;
  tree

and finish_rhs e p ctx (row : Session.row) =
  match row.Session.trailing with
  | Session.As_written | Session.Let_binding -> body e p ctx row.rhs
  | Session.Forward { first_slot; expected } ->
      (* The clause returns a function. Give its body the original result
         type and forward the slots that the case tree bound for other rows. *)
      let rec suffix slots = function
        | argument :: rest when argument.Session.exposed_slot >= first_slot ->
            suffix (argument.exposed_slot :: slots) rest
        | prefix -> (slots, prefix)
      in
      let slots, exposed = suffix [] p.Session.exposed in
      let target = Session.refresh e ctx expected in
      let[@tail_mod_cons] rec forward level = function
        | Core.Body term ->
            let apply term slot =
              Core.App (term, Core.Var (level - 1 - slot))
            in
            Core.Body (List.fold_left apply term slots)
        | Core.Bound (term, next) -> Core.Bound (term, forward (level + 1) next)
        | _ -> raise (Core.Internal "clause body introduced a case split")
      in
      forward ctx.Context.level
        (body e { p with Session.target; Session.exposed } ctx row.rhs)

and body e p ctx (rhs : Session.rhs) =
  if p.Session.boundaries <> [] && rhs.Session.rewrites <> [] then
    Session.unsupported e rhs.node.token
      "rewrite or with in a clause that binds an interval variable for a path";
  match rhs.rewrites with
  | equation :: rest ->
      e.Session.hooks.rewriting e p ctx equation
        { rhs with Session.rewrites = rest }
  | [] when rhs.node.using_ = [] -> finish_body e p ctx rhs
  | [] ->
      let names = ref (Scope.no_names ()) in
      let binding (ctx, definitions) (pattern, expression) =
        let term, type_ = Expression.infer e ctx expression in
        let term, type_ = Heads.insert_implicit e ctx term type_ in
        Metas.settle e;
        let tree =
          Operators.tree_of ~sections:false ~constructors:true e ctx pattern
        in
        let value = Session.eval e ctx term in
        let base = Session.define e ctx "" (Core.explicit "") type_ value in
        let current = ref base in
        let definitions = ref (term :: definitions) in
        let seen = ref (Session.Spellings.of_list []) in
        let rec rebase offset = function
          | Core.Var 0 -> Core.Var offset
          | Core.Proj (value, field, projection) ->
              Core.Proj (rebase offset value, field, projection)
          | _ -> raise (Core.Internal "using projection")
        in
        Binders.visit_pattern
          ~irrelevant_error:
            (Some "an irrelevant record field in a using binding") e base tree
          (Core.Var 0) type_ (fun token name _ term type_ ->
            (* An instance field that is not written binds no name. *)
            if name <> "" then (
              if Session.Spellings.mem name !seen then
                Session.fail e token ("repeated pattern variable: " ^ name);
              seen := Session.Spellings.add name !seen;
              names := Scope.Names.add name token !names;
              let term =
                rebase (!current.Context.level - base.Context.level) term
              in
              let value = Session.eval e !current term in
              current :=
                Session.define e !current name (Core.explicit name) type_ value;
              definitions := term :: !definitions));
        (!current, !definitions)
      in
      let ctx, definitions = List.fold_left binding (ctx, []) rhs.node.using_ in
      let inline_names =
        rhs.inline_names
        |> List.filter (fun (name, _) -> not (Scope.Names.mem name !names))
        |> Scope.Names.fold
             (fun name token captures -> (name, token) :: captures)
             !names
      in
      let tree = finish_body e p ctx { rhs with Session.inline_names } in
      List.fold_left (fun tree term -> Core.Bound (term, tree)) tree definitions

and finish_body e p ctx (rhs : Session.rhs) =
  let node = rhs.Session.node in
  if node.Session.withs <> [] then (
    (* An inline continuation carries a where block to the final match. Over
       an ordinary with, the block scopes over the with-expressions only. *)
    (match node.where_ with
    | None | Some (Parse.Local_where _) -> ()
    | Some (Parse.Named_where _) ->
        Session.unsupported e node.token "a named where module on a with clause");
    e.Session.hooks.with_abstraction e p ctx rhs)
  else (
    node.used <- true;
    match node.body with
    | None
      when match e.clause_mode with Session.Absurd_rest _ -> true | _ -> false
      ->
        Core.Unreachable
    | None ->
        Session.fail e node.token
          "this clause has no right-hand side and no absurd pattern"
    | Some expr -> (
        let leaf ctx =
          let term = Expression.check e ctx expr p.Session.target in
          check_boundaries e p ctx expr.first term;
          Core.Body term
        in
        match node.where_ with
        | None -> leaf ctx
        | Some (Parse.Local_where declarations) ->
            e.hooks.local_block e ctx declarations leaf
        | Some (Parse.Named_where module_) ->
            let public = public_owner e p.owner in
            e.hooks.named_where e ~public ~defer_export:true ~outer:p.flexible
              ctx module_ leaf))

(* If an earlier row splits [pack : Box (suc n)], even a wildcard in
   the next row inherits the successor. Check dotted heads against that
   row's own patterns before coverage. Stop at the leaf so declarations
   and right-hand sides are checked only in the real tree. *)
let rec has_forced = function
  | Session.P_forced _ -> true
  | Session.P_con (_, arguments, _) -> List.exists forced_argument arguments
  | Session.P_as (_, _, pattern) -> has_forced pattern
  | Session.P_var _ | Session.P_wild | Session.P_literal _ | Session.P_dot _
  | Session.P_absurd _ ->
      false

and forced_argument (arg : Session.arg_pattern) = has_forced arg.pattern

let check_forced e (p : Session.problem) (row : Session.row) =
  if
    List.exists forced_argument row.rest
    || List.exists (fun (pattern, _) -> has_forced pattern) row.active
  then (
    let node = { row.rhs.node with Session.used = false } in
    let isolated = { row with Session.rhs = { row.rhs with Session.node } } in
    let outer = e.Session.clause_mode in
    e.clause_mode <- Session.Check_forced p.owner;
    Fun.protect
      ~finally:(fun () -> e.clause_mode <- outer)
      (fun () -> ignore (compile e { p with Session.rows = [ isolated ] }));
    if not node.used then
      Session.fail e node.token "the dotted constructor is impossible")

(* Whether a split that [earlier] causes can reach [later] while [later]
   has a variable there. Constructors that tell the rows apart stop the
   comparison of their fields. When the positions of the two rows cannot
   be aligned, assume that it can. *)
let may_refine e (earlier : Session.row) (later : Session.row) =
  let rec pattern earlier later =
    Core.tick e.Session.core;
    match (earlier, later) with
    | Session.P_as (_, _, earlier), _ -> pattern earlier later
    | _, Session.P_as (_, _, later) -> pattern earlier later
    | ( (Session.P_con _ | Session.P_forced _ | Session.P_literal _),
        (Session.P_var _ | Session.P_wild | Session.P_dot _) ) ->
        true
    | ( ( Session.P_con (left, left_fields, _)
        | Session.P_forced (left, left_fields, _) ),
        ( Session.P_con (right, right_fields, _)
        | Session.P_forced (right, right_fields, _) ) ) ->
        List.exists (fun id -> List.mem id right) left
        && arguments left_fields right_fields
    | _ -> false
  and arguments earlier later =
    match (earlier, later) with
    | [], [] -> false
    | ( (left : Session.arg_pattern) :: earlier,
        (right : Session.arg_pattern) :: later )
      when left.Session.visibility = right.Session.visibility
           && Option.equal String.equal left.argument right.argument ->
        pattern left.pattern right.pattern || arguments earlier later
    | _ -> true
  in
  List.exists
    (fun (left, slot) ->
      match
        List.find_opt (fun (_, other) -> other = slot) later.Session.active
      with
      | Some (right, _) -> pattern left right
      | None -> (
          match left with
          | Session.P_var _ | Session.P_wild | Session.P_dot _ -> false
          | _ -> true))
    earlier.Session.active
  || (earlier.rest <> [] || later.rest <> [])
     && arguments earlier.rest later.rest

(* Agda checks each clause under its own patterns before it builds the
   case tree ([checkClause] before [coverageCheck]). Check each clause's
   body once in that context, in source order, so the splits of earlier
   clauses do not refine it and a later clause can use an earlier clause's
   named where module. A clause whose left-hand side cannot be compiled
   alone, or that binds an interval variable, keeps leaf checking. The case
   tree then reports any error in its left-hand side. *)
let own_contexts e (p : Session.problem) =
  let skipped (node : Session.node) =
    match e.Session.clause_mode with
    | Session.Partial owner
    | Session.Absurd_rest owner
    | Session.Check_forced owner
    | Session.Own_context (owner, _)
      when owner = p.Session.owner ->
        true
    | Session.Uses_clause_functions { owner; helpers; _ } when owner = p.owner
      ->
        List.mem_assq node helpers
    | _ -> false
  in
  let check (row : Session.row) =
    let node = row.Session.rhs.node in
    if
      skipped node
      || node.Session.body = None && node.withs = [] && node.rewrites = []
         && row.rhs.rewrites = []
    then None
    else
      (* Record metavariable solutions until the leaf, so a left-hand side
         that fails alone leaves nothing behind. The body is checked
         without the trail: instance search only keeps what it found for
         termination when no trial can undo it. *)
      let core = e.core in
      let outer_trail = core.Core.solution_trail in
      let count = core.meta_count and solved = core.solved in
      let postponed = core.postponed
      and depth = core.depth
      and origin = core.origin in
      let committed = ref false in
      let commit () =
        if not !committed then (
          committed := true;
          match outer_trail with
          | None -> core.solution_trail <- None
          | Some earlier ->
              core.solution_trail <-
                Some (Option.value core.solution_trail ~default:[] @ earlier))
      in
      let own =
        {
          Session.own_reached = false;
          Session.own_result = None;
          Session.own_commit = commit;
        }
      in
      let used = node.used and outer = e.clause_mode in
      let obligations = e.obligations
      and instances = e.instance_obligations
      and constructors = e.constructor_obligations in
      (* Forget the left-hand side when the clause reached no leaf here.
         A split may have solved an instance that the case tree must
         search for again. *)
      let rollback () =
        if not own.own_reached then (
          List.iter
            (fun (meta, previous) ->
              core.metas.(meta).Core.solution <- previous)
            (Option.value core.solution_trail ~default:[]);
          if core.meta_count > count then
            Array.fill core.metas count (core.meta_count - count)
              (Core.dummy_meta ());
          core.meta_count <- count;
          core.solved <- solved;
          core.postponed <- postponed;
          core.depth <- depth;
          core.origin <- origin;
          core.solution_trail <- outer_trail;
          committed := true;
          e.obligations <- obligations;
          e.instance_obligations <- instances;
          e.constructor_obligations <- constructors)
      in
      e.clause_mode <- Session.Own_context (p.owner, own);
      core.solution_trail <- Some [];
      let restore () =
        rollback ();
        commit ();
        e.clause_mode <- outer;
        node.used <- used
      in
      match compile e { p with Session.rows = [ row ] } with
      | _ -> (
          restore ();
          match own.own_result with
          | Some checked ->
              Some
                {
                  checked with
                  Session.checked_base = p.ctx.Context.level;
                  Session.checked_base_exposed = List.length p.exposed;
                }
          | None -> None)
      | exception
          ( Session.Error _ | Stuck_split _ | Undecided_split _ | Core.Mismatch
          | Core.Internal _ )
        when not own.own_reached ->
          restore ();
          None
      | exception error ->
          restore ();
          raise error
  in
  (* Only a clause that an earlier one may refine needs its own context
     first. The clauses before it are checked too, in order. *)
  let rec last_refined index found earlier = function
    | [] -> found
    | (row : Session.row) :: rest ->
        let found =
          if List.exists (fun before -> may_refine e before row) earlier then
            index
          else found
        in
        last_refined (index + 1) found (row :: earlier) rest
  in
  match p.Session.rows with
  | [] | [ _ ] -> []
  | rows ->
      let last = last_refined 0 (-1) [] rows in
      List.filter_map check (List.filteri (fun index _ -> index <= last) rows)

(* [postpone]: let a split that no clause could decide escape as
   [Stuck_split] for the caller to postpone the definition. *)
let compile ?(postpone = false) e p =
  try
    (match p.Session.rows with
    | [] | [ _ ] -> ()
    | rows -> List.iter (check_forced e p) rows);
    let outer = e.Session.checked_clauses in
    let checked = own_contexts e p in
    e.checked_clauses <- checked @ outer;
    Fun.protect
      ~finally:(fun () -> e.checked_clauses <- outer)
      (fun () -> compile e p)
  with Stuck_split (token, message) when not postpone ->
    Session.fail e token message

(* Check each absurd clause alone from the root of the definition, as
   upstream checks a clause's left-hand side before its coverage (decision
   0599). The clause must reach its end along some case, and the flags
   that mark clauses used by the case tree are kept. A split stuck on a
   metavariable escapes as for [compile ~postpone]. *)
let check_absurd_clauses ?postpone e (p : Session.problem) =
  let rec absurd = function
    | Session.P_absurd _ -> true
    | Session.P_con (_, arguments, _) | Session.P_forced (_, arguments, _) ->
        List.exists
          (fun (argument : Session.arg_pattern) ->
            absurd argument.Session.pattern)
          arguments
    | Session.P_as (_, _, pattern) -> absurd pattern
    | Session.P_var _ | Session.P_wild | Session.P_literal _ | Session.P_dot _
      ->
        false
  in
  List.iter
    (fun (row : Session.row) ->
      let node = row.Session.rhs.node in
      if
        node.Session.body = None && node.children = []
        && List.exists
             (fun (argument : Session.arg_pattern) ->
               absurd argument.Session.pattern)
             row.rest
      then (
        let used = node.used and outer = e.Session.clause_mode in
        node.used <- false;
        e.clause_mode <- Session.Absurd_rest p.Session.owner;
        Fun.protect
          ~finally:(fun () -> e.clause_mode <- outer)
          (fun () ->
            ignore (compile ?postpone e { p with Session.rows = [ row ] }));
        if not node.used then
          Session.fail e node.token
            "this absurd clause has no case: one of its constructor patterns \
             is impossible";
        node.used <- used))
    p.rows
