(* The record being defined. [outer] is the context its declaration stands
   in, and [parameters] extends it with the record's parameters. *)
type record = {
  state : Session.state;
  id : int;
  token : int;
  name : int;
  outer : Session.ctx;
  parameters : Session.ctx;
  sort : Term.vsort;
  fixities : Mixfix.fixity Session.Names.t;
}

let field_fixity record spelling =
  Option.value ~default:Mixfix.default_fixity
    (Session.Names.find_opt spelling record.fixities)

(* Each projection is registered according to the block containing its
   signature. Constructor search independently follows the binder's
   visibility. *)
type registration = Ordinary | Overlap | Instance

type field = {
  token : int;
  registration : registration;
  binder : Term.binder;
  type_ : Term.term;
  sort : Term.vsort;
  (* The parameters and the earlier fields, which [type_] can mention. *)
  earlier : Session.ctx;
}

type named_constructor = { constructor_token : int; is_instance : bool }

type directives = {
  constructor : named_constructor option;
  eta : bool option;
  pattern : bool;
  inductive : bool;
  coinductive : bool;
}

let no_directives =
  {
    constructor = None;
    eta = None;
    pattern = false;
    inductive = false;
    coinductive = false;
  }

type t = {
  directives : directives;
  fields : field list;
  (* The declarations that belong to the record's module. *)
  members : Parse.declaration list;
}

let add_directive e directives token =
  match Session.text e token with
  | ("eta-equality" | "no-eta-equality") as spelling ->
      if Option.is_some directives.eta then directives
      else { directives with eta = Some (spelling = "eta-equality") }
  | "inductive" -> { directives with inductive = true }
  | "pattern" -> { directives with pattern = true }
  | "coinductive" -> { directives with coinductive = true }
  | other -> Session.unsupported e token ("record directive " ^ other)

(* Reuse the checked syntax for a first field indexed by a record value.
   Expanding that value can duplicate an entire hierarchy of projections. *)
let keeps_written_type (e : Session.state) term value =
  let applied_to_constructor = function
    | Term.EApp { Term.operand_raw } -> (
        match Eval.observed e.core operand_raw with
        | Term.VCon (_, _ :: _) -> true
        | _ -> false)
    | _ -> false
  in
  let is_record id =
    match Session.datatype_of e id with
    | Some info -> info.Term.record
    | None -> false
  in
  e.core.operand_capture = None
  && (not (Eval.rewriting_active e.core))
  &&
  match Eval.observed e.core value with
  | Term.VDef (id, spine) when List.exists applied_to_constructor spine -> (
      match Term.spine_view [] term with
      | Term.Def head, _ -> head = id && is_record id
      | _ -> false)
  | _ -> false

(* The names of one signature in a field block. *)
type signature = {
  block : registration;
  written_type : Parse.expr;
  visibility : Parse.visibility;
  irrelevant : bool;
  erased : bool;
  tactic : Parse.expr option;
}

(* The telescope while its declarations are read, newest first. *)
type progress = {
  read : t;
  context : Session.ctx;
  (* Declarations that the next field can mention. *)
  waiting : Parse.declaration list;
  (* Leave open metavariables to the end of the telescope. *)
  defer : bool;
}

let refuse_bound_name (e : Session.state) context token =
  let spelling = Session.text e token in
  if Context.lookup context spelling >= 0 then
    Session.fail e token
      ("duplicate definition of " ^ spelling ^ ": it is a variable bound here");
  Session.fresh e token spelling Session.Field

(* The field's tactic solves the argument of the constructor when it is
   omitted. *)
let field_tactic e context signature =
  Option.map
    (fun (tactic : Parse.expr) ->
      let type_ = Quotation.tactic_type e tactic.first in
      Expression.check e context tactic (Session.eval e context type_))
    (Metas.hidden_tactic e
       (Operators.visibility_of signature.visibility)
       signature.tactic)

(* A generalizable variable in a field's type is a hidden argument of that
   field. *)
let field_type (e : Session.state) context token signature =
  let compile_time = signature.erased || not (Options.without_k e.options) in
  let term, sort, generalized =
    Generalization.signature ~sorts:true ~compile_time e context
      signature.written_type
  in
  if generalized = 0 then (term, sort)
  else
    try (term, Kernel.core_sort e context term)
    with Kernel.Ill_typed reason ->
      Session.fail e token
        ("the type of this field is not well-formed after generalization: "
       ^ reason)

(* Upstream checks the universe while it checks the field's type, so the
   check may solve levels. With Prop disabled, [Set] is the bottom ordinary
   sort: Agda's [leqSort] compares an open sort to it by equality. *)
let solve_field_level record context ~first sort =
  let e = record.state in
  let fixes_open_sort =
    match record.sort with
    | Term.VUniverse (Term.VLevel (0, [])) -> not (Options.prop e.options)
    | _ -> false
  in
  Unify.solve_sort_leq
    ~open_sort:(fun meta ->
      (not fixes_open_sort) && Sizes.open_sort_level e ~first meta)
    e.core context.Context.level sort record.sort

(* A field in Prop is irrelevant: all its values are equal, so its
   projection is the erased value. *)
let field_binder e token signature sort tactic =
  let proof =
    match sort with
    | Term.VProposition _ | Term.VProposition_omega _ -> true
    | _ -> false
  in
  let binder =
    {
      Term.name = Session.text e token;
      visibility = Operators.visibility_of signature.visibility;
      irrelevant = signature.irrelevant || proof;
      erased = signature.erased;
      flat = false;
      tactic;
      transport_levels = Term.Unknown_levels;
    }
  in
  Metas.refuse_tactic_binder e token binder;
  binder

(* During the telescope, a field's notation belongs to its slot. *)
let add_field_notation record (context : Session.ctx) spelling =
  let e = record.state in
  if String.contains spelling '_' then
    Option.iter
      (fun notation ->
        e.field_notations <- (context.telescope, notation) :: e.field_notations)
      (Mixfix.notation spelling (field_fixity record spelling))

let bind_field record (context : Session.ctx) (binder : Term.binder) term =
  let e = record.state in
  let value = Session.eval e context term in
  let written =
    if
      context.level = record.parameters.level && keeps_written_type e term value
    then Some term
    else None
  in
  let extended =
    Context.bind ?written e.core context binder.name binder value
  in
  add_field_notation record extended binder.name;
  extended

let check_field record signature progress token =
  let e = record.state and context = progress.context in
  refuse_bound_name e context token;
  let mark = Term.meta_count e.core in
  let tactic = field_tactic e context signature in
  let type_, sort = field_type e context token signature in
  solve_field_level record context ~first:mark sort;
  (* A later field can constrain an implicit level even when the sort bound
     left no postponed equation. Keep settling each field and finish the
     open telescope before checking all the sort bounds. *)
  let defer =
    progress.defer || Metas.has_open_meta e mark (Term.meta_count e.core)
  in
  Metas.finish_declaration ~defer e mark;
  let binder = field_binder e token signature sort tactic in
  let field =
    {
      token;
      registration = signature.block;
      binder;
      type_;
      sort;
      earlier = context;
    }
  in
  {
    progress with
    read = { progress.read with fields = field :: progress.read.fields };
    context = bind_field record context binder type_;
    defer;
  }

let check_signature record block progress (declaration : Parse.declaration) =
  let refuse message = Session.fail record.state declaration.token message in
  match declaration.decl with
  | Parse.Signature { names; type_; irrelevant; visibility; erasure; tactic } ->
      (match (block, visibility) with
      | Ordinary, _
      | Instance, (Parse.Explicit | Parse.Instance)
      | Overlap, Parse.Instance ->
          ()
      | Instance, _ -> refuse "expected an explicit or instance field signature"
      | Overlap, _ -> refuse "only instance fields can overlap");
      let signature =
        {
          block;
          written_type = type_;
          visibility;
          irrelevant;
          erased = Option.is_some erasure;
          tactic;
        }
      in
      List.fold_left (check_field record signature) progress names
  | _ -> refuse "expected a field signature"

let check_field_block record progress signatures =
  List.fold_left
    (fun progress (declaration : Parse.declaration) ->
      match declaration.decl with
      | Parse.Block (Parse.Instance_block, inner) ->
          List.fold_left (check_signature record Instance) progress inner
      | Parse.Block (Parse.Overlap, inner) ->
          List.fold_left (check_signature record Overlap) progress inner
      | _ -> check_signature record Ordinary progress declaration)
    progress signatures

(* A declaration before a field is elaborated twice. Here it is known to the
   fields that follow, over the fields so far as variables and without being
   exported; with the rest of the body it is elaborated again over a value of
   the record, as what the module holds. *)
let elaborate_waiting record ~between progress =
  match List.rev progress.waiting with
  | [] -> progress
  | declarations ->
      Records_fields.before_field record.state progress.context declarations;
      between progress.context declarations;
      { progress with waiting = [] }

let check_declaration record ~between ~before_last_field progress
    (declaration : Parse.declaration) =
  let read = progress.read in
  let with_directives directives =
    { progress with read = { read with directives } }
  in
  let named constructor_token ~is_instance =
    let constructor = Some { constructor_token; is_instance } in
    with_directives { read.directives with constructor }
  in
  match declaration.decl with
  (* Only [instance constructor c] is a record directive. Keep other
     instance blocks intact for the record module. *)
  | Parse.Block
      (Parse.Instance_block, [ { decl = Parse.Record_constructor token; _ } ])
    ->
      named token ~is_instance:true
  | Parse.Record_constructor token -> named token ~is_instance:false
  | Parse.Record_directive token ->
      with_directives (add_directive record.state read.directives token)
  | Parse.Block (Parse.Field, signatures) ->
      let progress = elaborate_waiting record ~between progress in
      check_field_block record progress signatures
  | Parse.Fixity _ | Parse.Pragma -> progress
  | _ ->
      {
        progress with
        read = { read with members = declaration :: read.members };
        waiting =
          (if before_last_field then declaration :: progress.waiting
           else progress.waiting);
      }

(* What the declarations between fields put in scope, and the notations of
   the fields, last until the telescope ends. *)
let with_field_scope (e : Session.state) check =
  let scope = e.scope and exports = e.exports in
  let declared = e.declared and defined = e.defined in
  let notations = e.field_notations in
  let result = check () in
  e.scope <- scope;
  e.exports <- exports;
  e.declared <- declared;
  e.defined <- defined;
  e.field_notations <- notations;
  result

(* Read the body of a record. [between] elaborates the declarations that
   stand before a field, for the fields after them. *)
let check record ~between body =
  let e = record.state in
  let mark = Term.meta_count e.core in
  let last_field = Records_fields.last_field body in
  let start =
    {
      read = { directives = no_directives; fields = []; members = [] };
      context = record.parameters;
      waiting = [];
      defer = Records_fields.has_open_parameters e record.id;
    }
  in
  with_field_scope e (fun () ->
      let _, progress =
        List.fold_left
          (fun (index, progress) declaration ->
            let before_last_field = index < last_field in
            ( index + 1,
              check_declaration record ~between ~before_last_field progress
                declaration ))
          (0, start) body
      in
      if progress.defer then Metas.finish_declaration e mark;
      let { directives; fields; members } = progress.read in
      { directives; fields = List.rev fields; members = List.rev members })

let refuse_universe record message =
  Session.fail record.state record.token message

(* The sort of a field, computed in the field's own context, as a sort over
   the parameters alone. *)
let strengthened_sort record field =
  let core = record.state.core and level = field.earlier.level in
  let term = Eval.quote core level (Term.VSort field.sort) in
  if Term.free_in_prefix (level - record.parameters.level) term then
    refuse_universe record "a field's universe cannot depend on earlier fields";
  (* The extra entries are never read, so reuse the existing environment to
     interpret the outer indices. *)
  match Eval.eval core field.earlier.env term with
  | Term.VSort sort -> sort
  | _ -> raise (Term.Internal "field sort")

let check_field_universe record field =
  let fits level sort =
    Unify.sort_leq record.state.core level sort record.sort
  in
  let accepted =
    match (record.sort, field.sort) with
    (* A size field fits in any record (Agda's [fitsIn]). *)
    | _, Term.VSize_universe -> true
    (* Setω bounds every finite Set level, including levels computed from
       fields. Compare in the field's own context so the sort family and
       any omega index are still checked. *)
    | Term.VOmega _, _ -> fits field.earlier.level field.sort
    | ( _,
        ( Term.VUniverse (Term.VLevel (_, []))
        | Term.VProposition (Term.VLevel (_, []))
        | Term.VOmega _ | Term.VStrict_omega _ | Term.VProposition_omega _
        | Term.VInterval_universe | Term.VLevel_universe ) ) ->
        fits record.parameters.level field.sort
    | _ -> fits record.parameters.level (strengthened_sort record field)
  in
  if not accepted then
    refuse_universe record "a field does not fit in the universe of its record"

let check_universes record telescope =
  List.iter (check_field_universe record) (List.rev telescope.fields)
