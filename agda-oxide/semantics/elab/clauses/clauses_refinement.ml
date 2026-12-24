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

(* Agda's [SplitOnUnusableCohesion]. *)
let require_flat_split e ctx variable token =
  if not (Options.flat_split e.Session.options) then
    Session.fail e token
      ("[SplitOnUnusableCohesion] Cannot pattern match against flat argument \
        of type "
      ^ Session.show e ctx (Context.slot_type ctx variable))
  else if Options.cubical e.options <> `None then
    (* Agda's function would not compute on transports. *)
    Session.unsupported e token "a match on a flat argument in Cubical Agda"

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
   Names inherited from an earlier abstraction yield to pattern variables.
   Return the name written for each slot, by index, and the last such index. *)
let written_names (e : Session.state) (p : Session.problem) (row : Session.row)
    =
  let ctx = p.ctx and bindings = row.bindings in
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
          when other != binding && String.equal binding.name other.Session.name
          ->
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
            else if other.token > binding.token then record last rest bindings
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
  #(written, last)

(* Give the slots their written names, up to the index [last]. *)
let with_written_names ctx (written : string or_null array) last =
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
  { ctx with Context.binders = binders 0 ctx.Context.binders }

(* Show the slots under the names that the patterns of a row give them. *)
let name_slots (e : Session.state) (p : Session.problem) (row : Session.row) =
  match row.bindings with
  | [] -> p.ctx
  | _ :: _ ->
      let #(written, last) = written_names e p row in
      let ctx = with_written_names p.ctx written last in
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

(* The clauses do not fix a constructor for the hidden index. *)
exception Not_inferred

(* The hidden pattern variable that is the last index of the datatype at
   [slot], when it ranges over a datatype without indices. *)
let hidden_index (e : Session.state) (p : Session.problem) slot =
  let index =
    match Eval.force e.core (Context.slot_type p.ctx slot) with
    | Term.VDef (data, Term.EApp arg :: _) when data >= 0 -> (
        match (Session.datatype_of e data, Eval.force_operand e.core arg) with
        | Some { Term.indices; _ }, Term.VRigid (i, [])
          when indices > 0 && i >= p.flexible && i < slot ->
            i
        | _ -> raise Not_inferred)
    | _ -> raise Not_inferred
  in
  let binder = Context.slot_binder p.ctx index in
  if
    binder.visibility <> Term.Implicit
    || binder.erased || binder.irrelevant
    || not (Context.slot_bound p.ctx index)
  then raise Not_inferred;
  (match Eval.force e.core (Context.slot_type p.ctx index) with
  | Term.VDef (id, _) when id >= 0 -> (
      match Session.datatype_of e id with
      | Some { Term.record = false; indices = 0; defined = true; _ } -> ()
      | _ -> raise Not_inferred)
  | _ -> raise Not_inferred);
  index

(* The constructor that a clause ending in () infers for [index], and its
   fields. The clause matches only [slot], on one possible constructor. *)
let inferred_constructor (e : Session.state) slot index cases
    (row : Session.row) =
  Term.tick e.core;
  if row.rhs.node.body <> None || row.rhs.node.children <> [] then
    raise Not_inferred;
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
            | _ -> raise Not_inferred)
        cases;
      match !found with Some shape -> shape | None -> raise Not_inferred)
  | _ -> raise Not_inferred

(* A clause ending in () can still block coverage on a hidden index.
   Agda retains a constructor inferred for that index when one of its
   fields binds a variable. A closed index is only a dot pattern. *)
let absurd_index (e : Session.state) (p : Session.problem) slot =
  let fresh arg =
    Term.tick e.core;
    match Eval.force_operand e.core arg with
    | Term.VRigid (i, []) -> i >= p.ctx.level
    | _ -> false
  in
  try
    let index = hidden_index e p slot in
    let cases =
      match Indices.constructor_cases e p slot with
      | Some (_, cases) -> cases
      | None -> raise Not_inferred
    in
    let first, later =
      match p.rows with
      | first :: (_ :: _ as later) -> (first, later)
      | _ -> raise Not_inferred
    in
    let inferred = inferred_constructor e slot index cases in
    let head, fields = inferred first in
    if not (List.exists fresh fields) then raise Not_inferred;
    let heads = List.map (fun row -> fst (inferred row)) later in
    if List.mem head heads then raise Not_inferred;
    Some (index, head :: heads)
  with Not_inferred -> None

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
