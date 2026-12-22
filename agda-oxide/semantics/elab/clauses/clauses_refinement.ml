module Literal_cases = Map.MakePortable (struct
  type t = Term.literal

  let compare = Term.compare_literals
end)

(* Closing a local signature may expand the entire proof in an argument
   of its enclosing clause. Reuse the checked Pi domain only for a direct
   prefix of rigid slots. Require the source closure and a bounded
   call comparison. Other clauses keep ordinary let readback. *)
let bind_argument core (p : Session.problem) (first : Session.row) binder domain
    (closure : Term.closure) =
  let quote core level value =
    if core.Term.faces.path < 0 && not core.scope.reading_line then
      Eval.quote_let core level value
    else Eval.quote_signature core level value
  in
  let ctx = p.ctx in
  let slot = ctx.level in
  let rec rigid i = function
    | [] -> i = 0
    | { Term.operand_raw = Term.VRigid (level, []) } :: tail ->
        i > 0 && level = i - 1 && rigid level tail
    | _ -> false
  in
  let rec ordered i = function
    | [] -> i = p.flexible
    | (x : Session.exposed) :: tail ->
        i > 0 && x.exposed_slot = i - 1 && ordered (i - 1) tail
  in
  let written =
    match (first.rhs.node.where_, domain) with
    | Some (Parse.Local_where _), Term.VCall _
      when p.owner >= 0 && slot >= 2 && slot <= 64 && p.boundaries = [] -> (
        let signature = (Term.global core p.owner).type_value in
        match Eval.Application.telescope_body core signature slot with
        | This (Term.Pi (original, (Term.App _ as syntax), body))
          when original == binder && closure.body == body
               && rigid slot closure.env && rigid slot ctx.env
               && List.for_all Fun.id ctx.bound
               && ordered slot p.exposed
               && Unify.same_call core (Eval.eval core ctx.env syntax) domain ->
            Term.charge core (slot - 1);
            Some syntax
        | _ -> None)
    | _ -> None
  in
  Context.bind ?written ~quote core ctx "" binder domain

let require_literal_type e ctx slot literal token =
  let domain = Context.slot_type ctx slot in
  match Session.type_of e ctx (Term.VLit literal) with
  | Some actual
    when Unify.convertible e.Session.core ctx.Context.level domain actual ->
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
            require_literal_type e p.ctx slot expected token;
            if Term.equal_literals literal expected then retain remaining rest
            else None
        | pattern :: rest -> retain (pattern :: remaining) rest
      in
      Term.tick e.Session.core;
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
  let diagnostic tag reason =
    Printf.sprintf
      "[SplitError.ErasedDatatype.%s] Cannot branch on erased argument of \
       datatype %s%s"
      tag datatype reason
  in
  let cannot tag reason = Session.fail e token (diagnostic tag reason) in
  let info = Option.get (Session.datatype_of e data) in
  if possible > 1 then
    (* Another split can fix an index before checking this erased pattern. *)
    raise
      (Clauses_proof_elimination.Undecided_split
         (token, diagnostic "SeveralConstructors" ""))
  else if Options.without_k e.Session.options then
    if info.Term.indices > 0 then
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
  erased_match e p.ctx variable token data ~possible

let rec normalize (e : Session.state) (p : Session.problem) bounds =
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
                  (Patterns.canonical e p.ctx slot)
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
        (Context.slot_binder p.ctx slot).Term.erased && e.compile_time = 0
      in
      if erased_slot then
        erased_match e p.ctx slot token info.Term.datatype ~possible:1;
      let parameters =
        match Eval.force e.core (Context.slot_type p.ctx slot) with
        | Term.VDef (_, spine) ->
            Context.take info.parameters (Session.arguments_of_spine e spine)
        | _ -> raise (Term.Internal "constructor value without a datatype type")
      in
      let type_ =
        ref
          (List.fold_left (Session.instantiate_pi e)
             (Term.global e.core constructor).Term.type_value parameters)
      in
      let ctx = ref p.ctx in
      let bounds = ref bounds in
      let intervals = ref [] in
      let slots =
        List.map
          (fun field ->
            let field = Eval.force_operand e.core field in
            match Eval.force e.core !type_ with
            | Term.VPi (binder, domain, closure) ->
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
                  | Term.VDef (head, [ Term.EApp evidence ])
                    when head = Term.erased && binder.Term.irrelevant
                         && (e.erasing > 0
                            || e.irrelevant_body && e.active_copatterns <> []
                               && Session.Ids.mem e.with_parents p.owner) -> (
                      match Eval.force_operand e.core evidence with
                      | Term.VCon _ as evidence when e.erasing = 0 ->
                          #(evidence, binder)
                      | Term.VRigid (variable, []) as evidence
                        when variable < slot && Context.slot_bound !ctx variable
                        ->
                          let bound = Context.slot_binder !ctx variable in
                          if bound.Term.irrelevant then #(evidence, binder)
                          else if e.erasing = 0 then
                            #(evidence, { binder with Term.irrelevant = false })
                          else #(field, binder)
                      | _ -> #(field, binder))
                  | _ -> #(field, binder)
                in
                let term =
                  if
                    (not
                       (Options.sized_types e.options
                       || Options.erasure e.options || binder.Term.erased
                       || binder.irrelevant))
                    && Context.Aliases.unchanged e.core slot !ctx.env !ctx.bound
                         !ctx.binders pattern_value
                  then Eval.quote_signature e.core slot pattern_value
                  else Session.quote e !ctx pattern_value
                in
                bounds := term :: !bounds;
                (* A field that is a pattern variable is that variable at
                   its own type. Under with-abstraction the constructor
                   telescope still names the abstracted value, but the
                   variable's type does not. A field forced to an argument
                   keeps the type of its position. *)
                let domain, binder =
                  match Eval.force e.core pattern_value with
                  | Term.VRigid (variable, [])
                    when Context.slot_bound !ctx variable
                         && not
                              (List.exists
                                 (fun exposed ->
                                   exposed.Session.exposed_slot = variable)
                                 p.exposed) ->
                      let bound = Context.slot_binder !ctx variable in
                      ( Context.slot_type !ctx variable,
                        { binder with Term.erased = bound.Term.erased } )
                  | _ -> (domain, binder)
                in
                let binder =
                  if erased_slot then { binder with Term.erased = true }
                  else binder
                in
                ctx := Session.define e !ctx "" binder domain pattern_value;
                type_ := Eval.instantiate e.core closure field;
                slot
            | path
              when Session.Ids.mem e.session.higher_inductive info.datatype
                   && Option.is_some (Session.path_type e path) ->
                let _, family, _, _ = Option.get (Session.path_type e path) in
                type_ := Eval.apply e.core family field;
                intervals := Term.explicit "" :: !intervals;
                let slot = !ctx.Context.level in
                bounds := Session.quote e !ctx field :: !bounds;
                ctx :=
                  Session.define e !ctx "" (Term.explicit "")
                    (Session.interval_type e token)
                    field;
                slot
            | _ -> raise (Term.Internal "constructor field telescope"))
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
                       let matches =
                         if List.exists (Int.equal constructor) ids then true
                         else if Lex.matches e.tokens token "record" then
                           match Session.datatype_of e info.datatype with
                           | Some { Term.record = true; defined = true; _ }
                             when not
                                    (Session.Ids.mem e.session.unmatchable
                                       info.datatype) ->
                               true
                           | _ when ids = [] ->
                               Session.fail e token
                                 "no record in scope has the written fields"
                           | _ -> false
                         else false
                       in
                       if matches then (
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
  | { Term.operand_raw = Term.VRigid (slot, []) } :: _ when index = 0 -> slot
  | _ :: rest when index > 0 -> bare_rigid_at (index - 1) rest
  | _ -> -1

(* Agda's checkPatternLinearity compares the types before the values in
   the refined telescope. This check cannot solve a metavariable or add
   an equation to make the pattern linear. *)
let same_refinement e ctx left right =
  let core = e.Session.core and level = ctx.Context.level in
  let relevant slot =
    let binder = Context.slot_binder ctx slot in
    not (binder.Term.irrelevant || binder.erased)
  in
  let settled value =
    not (Session.term_has_meta e (Eval.quote core level value))
  in
  left <> right && relevant left && relevant right
  &&
  let a = Context.slot_type ctx left and b = Context.slot_type ctx right in
  Unify.convertible core level a b
  && settled a && settled b
  &&
  let x = Context.slot_value core ctx left
  and y = Context.slot_value core ctx right in
  (Unify.convertible core level x y || Unify.eta_unit_type core level a)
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
        | Term.VRigid (target, []) when target <> slot && target >= flexible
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
          (fun index (binder : Term.binder) ->
            match renamed.(index) with
            | This name -> { binder with Term.name }
            | Null -> binder)
          ctx.binders;
    }

(* Ellipses retain the source tokens of the inherited patterns. Names
   written in the clause take precedence over those inherited from earlier
   clauses, regardless of how the auxiliary telescope orders their slots.
   Names inherited from an earlier abstraction yield to pattern variables. *)
let name_slots (e : Session.state) (p : Session.problem) (row : Session.row) =
  let ctx = p.ctx in
  match row.bindings with
  | [] -> ctx
  | bindings ->
      let written : string or_null array = Array.make ctx.Context.level Null in
      let clause = row.rhs.node.token in
      let env = Eval.observed_fields e.core ctx.env in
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
                let index = ctx.level - 1 - binding.slot in
                written.(index) <- This binding.name;
                record (max last index) rest bindings
            | other :: tail
              when other != binding
                   && String.equal binding.name other.Session.name ->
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
              Session.fail e binding.token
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
          | [] -> raise (Term.Internal "missing context name")
          | name :: rest ->
              let name =
                match written.(index) with Null -> name | This name -> name
              in
              name :: names (index + 1) rest
      in
      let[@tail_mod_cons] rec binders index (original : Term.binder list) =
        if index > last then original
        else
          match original with
          | [] -> raise (Term.Internal "missing context binder")
          | binder :: rest ->
              let binder =
                match written.(index) with
                | Null -> binder
                | This name when String.equal name binder.Term.name -> binder
                | This name -> { binder with Term.name }
              in
              binder :: binders (index + 1) rest
      in
      let ctx = Context.with_names ctx (names 0 ctx.names) in
      let ctx = { ctx with Context.binders = binders 0 ctx.Context.binders } in
      fields_take_names e.core ctx ~flexible:p.flexible written last

(* Agda's check in [bindLHSVars]: a variable written in the clause whose type
   is a datatype, or a record that allows matching, with a constructor of the
   same name. The constructor is out of scope, or the variable would be a
   constructor pattern. An as-pattern name is not such a variable. *)
let shadowed_constructors e ctx (row : Session.row) =
  let clause = row.rhs.node.token in
  List.iter
    (fun (binding : Session.binding) ->
      if
        binding.token >= clause
        && Lex.kind e.Session.tokens (binding.token + 1) <> Lex.At
      then
        let head =
          match Eval.force e.core (Context.slot_type ctx binding.slot) with
          | Term.VDef (head, _) -> (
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
                let name = (Term.global e.core constructor).Term.name in
                if String.equal (Term.short_name name) binding.name then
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
              info.Term.constructors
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
          (fun (argument : Session.arg_pattern) -> binds argument.pattern)
          arguments
    | Session.P_wild | Session.P_literal _ | Session.P_dot _
    | Session.P_absurd _ ->
        false
  in
  if
    List.exists (fun (pattern, _) -> binds pattern) row.active
    || List.exists
         (fun (argument : Session.arg_pattern) -> binds argument.pattern)
         row.rest
  then Session.undecided e token PatternShadowsConstructor

(* A clause ending in () can still block coverage on a hidden index.
   Agda retains a constructor inferred for that index when one of its
   fields binds a variable. A closed index is only a dot pattern. *)
let absurd_index (e : Session.state) (p : Session.problem) slot =
  let exception Skip in
  try
    let index =
      match Eval.force e.core (Context.slot_type p.ctx slot) with
      | Term.VDef (data, Term.EApp arg :: _) when data >= 0 -> (
          match (Session.datatype_of e data, Eval.force_operand e.core arg) with
          | Some { Term.indices; _ }, Term.VRigid (i, [])
            when indices > 0 && i >= p.flexible && i < slot ->
              i
          | _ -> raise Skip)
      | _ -> raise Skip
    in
    let binder = Context.slot_binder p.ctx index in
    if
      binder.visibility <> Term.Implicit
      || binder.erased || binder.irrelevant
      || not (Context.slot_bound p.ctx index)
    then raise Skip;
    (match Eval.force e.core (Context.slot_type p.ctx index) with
    | Term.VDef (id, _) when id >= 0 -> (
        match Session.datatype_of e id with
        | Some { Term.record = false; indices = 0; defined = true; _ } -> ()
        | _ -> raise Skip)
    | _ -> raise Skip);
    let cases =
      match Indices.constructor_cases e p slot with
      | Some (_, cases) -> cases
      | None -> raise Skip
    in
    let inferred (row : Session.row) =
      Term.tick e.core;
      if row.rhs.node.body <> None || row.rhs.node.children <> [] then
        raise Skip;
      match row.active with
      | [ (Session.P_con (ids, [], _), s) ] when s = slot -> (
          let found = ref None in
          Array.iter
            (fun (id, _, result) ->
              Term.tick e.core;
              if List.mem id ids then
                match result with
                | Indices.Refined (ctx, _) when Option.is_none !found ->
                    found := Patterns.canonical e ctx index
                | _ -> raise Skip)
            cases;
          match !found with Some shape -> shape | None -> raise Skip)
      | _ -> raise Skip
    in
    let first, later =
      match p.rows with
      | first :: (_ :: _ as later) -> (first, later)
      | _ -> raise Skip
    in
    let head, fields = inferred first in
    let fresh arg =
      Term.tick e.core;
      match Eval.force_operand e.core arg with
      | Term.VRigid (i, []) -> i >= p.ctx.level
      | _ -> false
    in
    if not (List.exists fresh fields) then raise Skip;
    let heads = List.map (fun row -> fst (inferred row)) later in
    if List.mem head heads then raise Skip;
    Some (index, head :: heads)
  with Skip -> None

let available_pair (e : Session.state) (p : Session.problem) variable slot =
  slot >= p.flexible && slot < p.ctx.level && slot <> variable
  &&
  let binder = Context.slot_binder p.ctx slot in
  (not (binder.Term.irrelevant || binder.erased))
  &&
  match
    ( Eval.force e.core (Context.slot_value e.core p.ctx slot),
      Eval.force e.core (Context.slot_type p.ctx slot) )
  with
  | Term.VRigid (i, []), Term.VDef (data, _) when i = slot && data >= 0 -> (
      match Session.datatype_of e data with
      | Some
          {
            Term.record = true;
            eta = true;
            defined = true;
            projections = [| _; _ |];
            irrelevant = [| false; false |];
            _;
          } ->
          not (Term.global e.core data).Term.sealed
      | _ -> false)
  | _ -> false
