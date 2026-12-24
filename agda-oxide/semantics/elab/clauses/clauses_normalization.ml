module Refinement = Clauses_refinement

(* A slot where some row has a constructor pattern, at [token], and whose
   value is already a constructor applied to [fields]. *)
type known = {
  slot : int;
  constructor : int;
  fields : Term.operand list;
  token : int;
}

let find_known e (p : Session.problem) =
  let known (pattern, slot) =
    match pattern with
    | Session.P_con (_, _, token) | Session.P_forced (_, _, token) ->
        Option.map
          (fun (constructor, fields) -> { slot; constructor; fields; token })
          (Patterns.canonical e p.ctx slot)
    | _ -> None
  in
  List.find_map
    (fun (row : Session.row) -> List.find_map known row.active)
    p.rows

let known_parameters (e : Session.state) (p : Session.problem) { slot; _ }
    (info : Term.constructor) =
  match Eval.force e.core (Context.slot_type p.ctx slot) with
  | Term.VDef (_, spine) ->
      Context.take info.parameters (Session.arguments_of_spine e spine)
  | _ -> raise (Term.Internal "constructor value without a datatype type")

(* The fields bound so far. *)
type telescope = {
  ctx : Session.ctx;
  (* The type of the constructor applied to them. *)
  type_ : Term.value;
  (* The value of each new slot, newest first. *)
  bounds : Term.term list;
  slots : int list;
  (* The binders outside the constructor's own telescope: the intervals of a
     path constructor, and what follows them. *)
  outer_binders : Term.binder list;
}

(* The constructor telescope keeps irrelevant evidence under an erased head.
   Replay the parent's known constructor and the relevance of its bound
   variables in a with-child. Fresh fields retain their own binder. *)
let replay_evidence (e : Session.state) (p : Session.problem)
    (ctx : Session.ctx) (binder : Term.binder) field =
  let replays =
    binder.irrelevant
    && (e.erasing > 0
       || e.irrelevant_body && e.active_copatterns <> []
          && Session.Ids.mem e.with_parents p.owner)
  in
  match field with
  | Term.VDef (head, [ Term.EApp evidence ]) when head = Term.erased && replays
    -> (
      match Eval.force_operand e.core evidence with
      | Term.VCon _ as evidence when e.erasing = 0 -> #(evidence, binder)
      | Term.VRigid (variable, []) as evidence
        when variable < ctx.level && Context.slot_bound ctx variable ->
          if (Context.slot_binder ctx variable).Term.irrelevant then
            #(evidence, binder)
          else if e.erasing = 0 then
            #(evidence, { binder with Term.irrelevant = false })
          else #(field, binder)
      | _ -> #(field, binder))
  | _ -> #(field, binder)

let quote_field (e : Session.state) (ctx : Session.ctx) (binder : Term.binder)
    value =
  let tracks_quantities =
    Options.sized_types e.options
    || Options.erasure e.options || binder.erased || binder.irrelevant
  in
  if
    (not tracks_quantities)
    && Context.Aliases.unchanged e.core ctx.level ctx.env ctx.bound ctx.binders
         value
  then Eval.quote_signature e.core ctx.level value
  else Session.quote e ctx value

(* A field that is a pattern variable is that variable at its own type. Under
   with-abstraction the constructor telescope still names the abstracted
   value, but the variable's type does not. A field forced to an argument
   keeps the type of its position. *)
let variable_type (e : Session.state) (p : Session.problem) ctx domain
    (binder : Term.binder) value =
  let is_argument variable =
    List.exists
      (fun (exposed : Session.exposed) -> exposed.exposed_slot = variable)
      p.exposed
  in
  match Eval.force e.core value with
  | Term.VRigid (variable, [])
    when Context.slot_bound ctx variable && not (is_argument variable) ->
      let { Term.erased; _ } = Context.slot_binder ctx variable in
      (Context.slot_type ctx variable, { binder with erased })
  | _ -> (domain, binder)

(* Bind one more field of the value, whose type is the next domain of the
   constructor's type or, for a path constructor, the interval. *)
let bind_field (e : Session.state) p ~erased ~flat (info : Term.constructor)
    token telescope operand =
  let field = Eval.force_operand e.core operand in
  let { ctx; bounds; outer_binders; _ } = telescope in
  let slots = ctx.level :: telescope.slots in
  match Eval.force e.core telescope.type_ with
  | Term.VPi (field_binder, domain, closure) ->
      (* A function-valued line has one ordinary field after its interval,
         outside the initial constructor Pi spine. *)
      let outer_binders =
        if outer_binders = [] then [] else outer_binders @ [ field_binder ]
      in
      let #(value, binder) = replay_evidence e p ctx field_binder field in
      let bounds = quote_field e ctx binder value :: bounds in
      let domain, binder = variable_type e p ctx domain binder value in
      let binder =
        {
          binder with
          Term.erased = binder.erased || erased;
          flat = binder.flat || flat;
        }
      in
      {
        ctx = Session.define e ctx "" binder domain value;
        (* Dependent types are instantiated with the wrapped value. *)
        type_ = Eval.instantiate e.core closure field;
        bounds;
        slots;
        outer_binders;
      }
  | type_ -> (
      let path =
        if Session.Ids.mem e.session.higher_inductive info.datatype then
          Session.path_type e type_
        else None
      in
      match path with
      | None -> raise (Term.Internal "constructor field telescope")
      | Some (_, family, _, _) ->
          let binder = Term.explicit "" in
          let interval = Session.interval_type e token in
          {
            ctx = Session.define e ctx "" binder interval field;
            type_ = Eval.apply e.core family field;
            bounds = Session.quote e ctx field :: bounds;
            slots;
            outer_binders = binder :: outer_binders;
          })

(* Whether a pattern written with one of the constructors [written], or as a
   record, matches [constructor]. *)
let names_constructor (e : Session.state) (info : Term.constructor) constructor
    token written =
  let is_matchable_record () =
    match Session.datatype_of e info.datatype with
    | Some { Term.record = true; defined = true; _ } ->
        not (Session.Ids.mem e.session.unmatchable info.datatype)
    | _ -> false
  in
  List.exists (Int.equal constructor) written
  || Lex.matches e.tokens token "record"
     && (is_matchable_record ()
        || written = []
           && Session.fail e token "no record in scope has the written fields")

(* The patterns before [slot], those at it, and those after. *)
let patterns_around slot active =
  let rec before earlier = function
    | (_, other) :: _ as rest when other = slot -> (List.rev earlier, rest)
    | entry :: rest -> before (entry :: earlier) rest
    | [] -> (List.rev earlier, [])
  in
  let earlier, rest = before [] active in
  let here, later = List.partition (fun (_, other) -> other = slot) rest in
  (earlier, here, later)

(* The value whose fields replace its slot in every row. *)
type opened = {
  known : known;
  info : Term.constructor;
  parameters : Term.value list;
  binders : Term.binder list;
  field_slots : int list;
  erased : bool;
}

(* Match the pattern at the slot of the opened value against its constructor:
   the row with the patterns of the fields, or [None] when it cannot match. *)
let match_pattern (e : Session.state) (p : Session.problem) opened
    (row : Session.row) pattern =
  let { slot; constructor; _ } = opened.known in
  match pattern with
  | Session.P_con (written, arguments, token)
  | Session.P_forced (written, arguments, token) ->
      if not (names_constructor e opened.info constructor token written) then
        None
      else (
        Session.note_global e token constructor;
        Session.warn_overloaded_constructor e token written constructor;
        (* A copy of the constructor fixes parameters. *)
        Heads.check_fixed_parameters e p.ctx token
          (Heads.pattern_parameters e p.ctx token constructor)
          opened.parameters;
        (* Only a run-time position excludes this constructor at run time. A
           quantity-zero argument can have any constructor (Agda issue
           4638). *)
        let excluded_at_run_time =
          (not opened.erased) && Session.Ids.mem e.session.erased constructor
        in
        let row =
          if excluded_at_run_time then
            { row with Session.erased_pattern = true }
          else row
        in
        let fields = Patterns.align e token opened.binders arguments in
        Some
          (List.fold_left Patterns.absorb row
             (List.combine fields opened.field_slots)))
  | Session.P_absurd _ -> None
  | Session.P_literal (literal, token) ->
      Refinement.require_literal_type e p.ctx slot literal token;
      None
  | _ -> Some row

(* The field patterns take the place of the constructor pattern, so the next
   split is chosen from left to right as in Agda: the fields of an earlier
   argument come before a later one. *)
let specialize_row e p opened (row : Session.row) =
  let earlier, here, later = patterns_around opened.known.slot row.active in
  let matched =
    List.fold_left
      (fun row (pattern, _) ->
        Option.bind row (fun row -> match_pattern e p opened row pattern))
      (Some { row with Session.active = earlier })
      here
  in
  Option.map
    (fun (row : Session.row) ->
      { row with Session.active = row.active @ later })
    matched

(* Bind each field of a known constructor to a defined slot, and drop the
   rows that name another constructor. Returns [bounds] with the terms of the
   new slots, newest first. *)
let open_known (e : Session.state) (p : Session.problem) bounds known =
  let { slot; constructor; fields; token } = known in
  let info = Session.constructor_of e constructor in
  (* A match on an erased argument has one case here. *)
  let erased =
    (Context.slot_binder p.ctx slot).Term.erased && e.compile_time = 0
  in
  let flat = (Context.slot_binder p.ctx slot).Term.flat in
  if flat then Refinement.require_flat_split e p.ctx slot token;
  if erased then
    Refinement.erased_match e p.ctx slot token info.datatype ~possible:1;
  let parameters = known_parameters e p known info in
  let type_ =
    List.fold_left (Session.instantiate_pi e)
      (Term.global e.core constructor).Term.type_value parameters
  in
  let { ctx; bounds; slots; outer_binders; _ } =
    List.fold_left
      (bind_field e p ~erased ~flat info token)
      { ctx = p.ctx; type_; bounds; slots = []; outer_binders = [] }
      fields
  in
  let binders = Patterns.field_binders e constructor @ outer_binders in
  let field_slots = List.rev slots in
  let opened = { known; info; parameters; binders; field_slots; erased } in
  let rows = List.filter_map (specialize_row e p opened) p.rows in
  ({ p with Session.ctx; rows }, bounds)

(* Open every constructor value that a constructor pattern meets, until each
   such pattern stands at a variable. Answers the values of the slots that
   this binds, oldest first. *)
let normalize e p =
  let rec open_all p bounds =
    match find_known e p with
    | None -> (p, List.rev bounds)
    | Some known ->
        let p, bounds = open_known e p bounds known in
        open_all p bounds
  in
  open_all p []
