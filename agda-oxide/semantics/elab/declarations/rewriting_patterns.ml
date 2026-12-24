(* The patterns of a rewrite rule's left-hand side, Agda's [NonLinPattern].
   Decision 0567 describes the first-order fragment. *)

(* Matching must not distinguish proofs. When Prop is enabled only admit
   domains and results whose sort we can establish in the Set hierarchy. *)
let require_set e token ctx type_ =
  if Options.prop e.Session.options then
    match Option.map (Eval.force e.core) (Session.type_of e ctx type_) with
    | Some (Term.VSort (Term.VUniverse _ | Term.VOmega _)) -> ()
    | _ -> Session.unsupported e token "a rewrite rule outside Set under --prop"

let rec contains_meta = function
  | Term.Meta _ -> true
  | Term.Var _ | Term.Def _ | Term.Con _ | Term.Lit _ -> false
  | Term.Lam (_, body) -> contains_meta body
  | Term.Pi (_, domain, body) -> contains_meta domain || contains_meta body
  | Term.App (fn, argument) -> contains_meta fn || contains_meta argument
  | Term.Proj (record, _, _) -> contains_meta record
  | Term.Sort (Term.Universe level | Term.Proposition level | Term.Strict level)
    ->
      contains_meta level
  | Term.Sort _ -> false

(* The variables of a term below [depth] binders, as de Bruijn indices of
   the outermost context. *)
let free_variables depth term =
  let found = ref [] in
  let rec go under = function
    | Term.Var index ->
        if index >= under && index - under < depth then
          let index = index - under in
          if not (List.mem index !found) then found := index :: !found
    | Term.Def _ | Term.Con _ | Term.Meta _ | Term.Lit _ -> ()
    | Term.Lam (_, body) -> go (under + 1) body
    | Term.Pi (_, domain, body) ->
        go under domain;
        go (under + 1) body
    | Term.App (fn, argument) ->
        go under fn;
        go under argument
    | Term.Proj (record, _, _) -> go under record
    | Term.Sort
        (Term.Universe level | Term.Proposition level | Term.Strict level) ->
        go under level
    | Term.Sort _ -> ()
  in
  go 0 term;
  List.sort Int.compare !found

let is_application spine =
  List.for_all (function Term.EApp _ -> true | Term.EProj _ -> false) spine

let constructor_field_type core ~missing constructor parameters =
  List.fold_left
    (fun type_ parameter ->
      match Eval.force core type_ with
      | Term.VPi (_, _, closure) -> Eval.instantiate core closure parameter
      | _ -> missing ())
    (Term.global core constructor).Term.type_value parameters

let constructor_parameters core (info : Term.constructor) relation
    relation_spine =
  let rec lhs_type type_ arguments =
    match (Eval.force core type_, arguments) with
    | Term.VPi (_, domain, _), [ _; _ ] -> Some (Eval.force core domain)
    | Term.VPi (_, _, closure), argument :: rest ->
        lhs_type (Eval.instantiate core closure argument) rest
    | _ -> None
  in
  match
    lhs_type (Term.global core relation).Term.type_value
      (Eval.arguments_of core relation_spine)
  with
  | Some (Term.VDef (data, spine))
    when data = info.Term.datatype && is_application spine ->
      let parameters =
        List.filteri
          (fun index _ -> index < info.parameters)
          (Eval.arguments_of core spine)
      in
      if List.length parameters = info.parameters then Some parameters else None
  | _ -> None

(* An abstract function has a checked body that is hidden here. Agda treats
   its application as neutral. *)
let abstract_function e id =
  match Session.Ids.find_opt e.Session.session.seals id with
  | Some { owner = Session.Abstract_in _; withheld = Some _; _ } -> true
  | _ -> false

(* Levels from [outer] on are locals of the pattern lambdas. *)
type compiler = {
  e : Session.state;
  token : int;
  outer : int;
  projected : bool;  (** whether the rule's head is a record field *)
  mutable bound : int list;
}

let refuse { e; token; _ } feature =
  Session.unsupported e token ("a rewrite rule " ^ feature)

let refuse_pattern compiler = refuse compiler "with this left-hand side pattern"

let refuse_irrelevant compiler =
  refuse compiler "that matches an irrelevant argument"

let bind compiler level = compiler.bound <- level :: compiler.bound
let is_bound compiler level = List.mem level compiler.bound

(* Agda's [nonLinMatch] compares repeats with the first binding. *)
let repeated { e; _ } type_ level =
  let core = e.core in
  let is_opaque_set data =
    Term.rewrite_rules_for core data = []
    &&
    match Eval.force core (Term.global core data).type_value with
    | Term.VSort (Term.VUniverse _ | Term.VOmega _) -> true
    | _ -> false
  in
  match type_ with
  | Term.VDef (data, spine) -> (
      match (Term.global core data).definition with
      | Term.Datatype _ ->
          Term.Rewrite_repeat (level, not (Term.eta_record core data))
      | Term.Axiom when spine = [] && is_opaque_set data ->
          Term.Rewrite_opaque_repeat (level, data)
      | _ -> Term.Rewrite_repeat (level, false))
  | _ -> Term.Rewrite_repeat (level, false)

let variable compiler type_ level =
  if is_bound compiler level then repeated compiler type_ level
  else (
    bind compiler level;
    Term.Rewrite_variable level)

(* A single proof variable binds the whole erased operand. Never
   discriminate on its witness, even at a repeated occurrence. *)
let proof_variable compiler (ctx : Session.ctx) domain argument =
  let { e; outer; _ } = compiler in
  if
    ctx.level > outer
    || not (Options.prop e.options && Session.proposition e ctx domain)
  then refuse_irrelevant compiler;
  match Eval.force e.core argument with
  | Term.VDef (id, [ Term.EApp proof ]) when id = Term.erased -> (
      match Eval.force e.core (Eval.force_operand e.core proof) with
      | Term.VRigid (level, [])
        when level >= 0 && level < ctx.level
             && (not (is_bound compiler level))
             && Session.proposition e ctx (Context.slot_type ctx level) ->
          variable compiler domain level
      | _ -> refuse_irrelevant compiler)
  | _ -> refuse_irrelevant compiler

(* Agda builds a Miller pattern from a variable applied to distinct
   locals. Other applications stand for equations that it checks after
   the match. *)
let abstraction compiler (ctx : Session.ctx) level arguments =
  let local operand =
    match Eval.force compiler.e.core operand with
    | Term.VRigid (local, []) when local >= compiler.outer ->
        ctx.level - 1 - local
    | _ -> refuse_pattern compiler
  in
  let indices = List.map local arguments in
  if
    is_bound compiler level
    || List.compare_lengths (List.sort_uniq Int.compare indices) indices <> 0
  then refuse_pattern compiler;
  bind compiler level;
  Term.Rewrite_abstraction (level, indices)

(* A preceding pattern must already have bound the record. [spine] holds
   projections only, the outermost first. *)
let bound_projection compiler ctx level spine =
  let { e; _ } = compiler in
  let rec path record type_ = function
    | [] -> []
    | Term.EProj (field, projection) :: rest -> (
        Term.tick e.core;
        match Eval.force e.core type_ with
        | Term.VDef (data, parameters) when data >= 0 -> (
            match Session.datatype_of e data with
            | Some info
              when info.record && field >= 0
                   && field < Array.length info.projections
                   && info.projections.(field) = projection
                   && not (Term.irrelevant_field info field) ->
                let field_type =
                  Session.field_type e info parameters record field
                in
                let value = Eval.project e.core record field projection in
                (field, projection) :: path value (Option.get field_type) rest
            | _ -> refuse compiler "that compares an unavailable record field")
        | _ -> refuse compiler "that compares a field of an unknown record")
    | _ -> refuse_pattern compiler
  in
  Term.Rewrite_projection
    ( level,
      path
        (Term.VRigid (level, []))
        (Context.slot_type ctx level)
        (List.rev spine) )

let is_projection = function Term.EProj _ -> true | _ -> false

let closed_record compiler (ctx : Session.ctx) value =
  let term = Session.quote compiler.e ctx value in
  if contains_meta term || free_variables ctx.level term <> [] then
    refuse compiler "that captures an open record under a projection";
  Term.Rewrite_closed_record term

(* A constructor's type at the parameters of the type it is matched at. *)
let constructor_type compiler type_ constructor =
  let core = compiler.e.core in
  let info = Term.constructor_info core constructor in
  let parameters =
    match type_ with
    | Term.VDef (data, spine) when data = info.datatype ->
        List.filteri
          (fun index _ -> index < info.parameters)
          (Eval.arguments_of core spine)
    | _ -> refuse compiler "that matches a constructor at another type"
  in
  constructor_field_type core constructor parameters ~missing:(fun () ->
      refuse compiler "that matches a constructor with missing parameters")

(* Agda's [abortIfBlocked]: a pattern is built from a stuck term. *)
let require_stuck compiler value =
  match value with
  | Term.VFlex _ ->
      refuse compiler
        "whose left-hand side waits for a definition or metavariable"
  | Term.VBlocked (id, _, blocker)
    when blocker <> Term.rigid
         && not (blocker = Term.undefined id && abstract_function compiler.e id)
    ->
      refuse compiler
        "whose left-hand side waits for a definition or metavariable"
  | _ -> ()

let is_eta_record core = function
  | Term.VDef (data, _) -> data >= 0 && Term.eta_record core data
  | _ -> false

let is_free_axiom core id =
  id >= 0
  && (Term.global core id).Term.definition = Term.Axiom
  && Term.rewrite_rules_for core id = []

(* Agda's [patternFrom]. The type of each argument decides how it is
   matched: a variable at a function type stands for its eta-expansion,
   another function is matched under a lambda, and a pattern at a record type
   with eta other than a variable or the constructor would match by
   projections. *)
let rec pattern compiler (ctx : Session.ctx) type_ value =
  let { e; token; outer; _ } = compiler in
  let core = e.core in
  let type_ = Eval.force core type_ in
  let value = Eval.force core value in
  let global_type id = (Term.global core id).Term.type_value in
  let applied_values = applied compiler ctx in
  let applied type_ spine =
    applied_values type_ (Eval.arguments_of core spine)
  in
  require_stuck compiler type_;
  require_stuck compiler value;
  match (type_, value) with
  | _, Term.VRigid (level, [])
    when level < outer && (ctx.level = outer || is_bound compiler level) ->
      variable compiler type_ level
  | _, Term.VRigid (level, spine) when level < outer && is_application spine ->
      abstraction compiler ctx level (Eval.arguments_of core spine)
  (* Also at a function type: the field is compared as a whole. *)
  | _, Term.VRigid (level, spine)
    when is_bound compiler level && List.for_all is_projection spine ->
      bound_projection compiler ctx level spine
  | Term.VPi _, Term.VDef (id, spine)
    when is_free_axiom core id && is_application spine ->
      Term.Rewrite_function (id, applied (global_type id) spine)
  | Term.VPi (binder, domain, closure), _ ->
      let local = Term.VRigid (ctx.level, []) in
      let inside = Session.bind e ctx binder.Term.name binder domain in
      let codomain = Eval.instantiate core closure local in
      require_set e token inside codomain;
      Term.Rewrite_lambda
        (pattern compiler inside codomain (Eval.apply core value local))
  | _, Term.VRigid (level, _) when level >= outer && is_eta_record core type_ ->
      refuse compiler "that matches a record with eta by its projections"
  | _, Term.VRigid (level, spine) when level >= outer && is_application spine ->
      Term.Rewrite_local
        (ctx.level - 1 - level, applied (Context.slot_type ctx level) spine)
  | _, Term.VLit literal -> Term.Rewrite_literal literal
  | _, Term.VCon _ when compiler.projected && is_eta_record core type_ ->
      closed_record compiler ctx value
  | _, Term.VCon (constructor, fields) ->
      let type_ = constructor_type compiler type_ constructor in
      Term.Rewrite_application
        (constructor, applied_values type_ (Eval.rev_values core fields []))
  | _, (Term.VDef (id, _) | Term.VBlocked (id, _, _))
    when id <> Term.erased && is_eta_record core type_ ->
      refuse compiler "that matches a record with eta by its projections"
  | _, (Term.VDef (id, spine) | Term.VBlocked (id, spine, _))
    when id <> Term.erased && is_application spine ->
      Term.Rewrite_application (id, applied (global_type id) spine)
  | _ -> refuse_pattern compiler

(* The patterns of the arguments that a head of type [type_] takes. *)
and applied compiler (ctx : Session.ctx) type_ arguments =
  let { e; token; _ } = compiler in
  match arguments with
  | [] ->
      require_set e token ctx type_;
      []
  | argument :: rest -> (
      match Eval.force e.core type_ with
      | Term.VPi (binder, domain, closure) ->
          let first =
            if binder.Term.irrelevant then
              proof_variable compiler ctx domain argument
            else (
              require_set e token ctx domain;
              pattern compiler ctx domain argument)
          in
          first
          :: applied compiler ctx
               (Eval.instantiate e.core closure argument)
               rest
      | _ -> refuse compiler "whose head has fewer arguments")

(* The patterns of a rule's arguments, and the levels of the variables that
   they bind. *)
let compile e token (telescope : Session.ctx) ~projected head_type arguments =
  let compiler = { e; token; outer = telescope.level; projected; bound = [] } in
  let patterns = applied compiler telescope head_type arguments in
  (patterns, compiler.bound)
