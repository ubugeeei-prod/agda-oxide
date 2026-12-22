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
    when data = info.Term.datatype
         && List.for_all
              (function Term.EApp _ -> true | Term.EProj _ -> false)
              spine ->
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

(* Agda's [patternFrom]. The type of each argument decides how it is
   matched: a variable at a function type stands for its eta-expansion,
   another function is matched under a lambda, and a pattern at a record type
   with eta other than a variable or the constructor would match by
   projections. Levels from [outer] on are locals of the pattern lambdas. *)
let compile e token telescope ~projected ~bound head_type arguments =
  let core = e.Session.core in
  let outer = telescope.Context.level in
  let refuse feature =
    Session.unsupported e token ("a rewrite rule " ^ feature)
  in
  (* Agda's [nonLinMatch] compares repeats with the first binding. *)
  let variable type_ level =
    if List.mem level !bound then
      match type_ with
      | Term.VDef (data, args) -> (
          match (Term.global core data).Term.definition with
          | Term.Datatype _ ->
              Term.Rewrite_repeat (level, not (Term.eta_record core data))
          | Term.Axiom
            when args = []
                 && Term.rewrite_rules_for core data = []
                 &&
                 match Eval.force core (Term.global core data).type_value with
                 | Term.VSort (Term.VUniverse _ | Term.VOmega _) -> true
                 | _ -> false ->
              Term.Rewrite_opaque_repeat (level, data)
          | _ -> Term.Rewrite_repeat (level, false))
      | _ -> Term.Rewrite_repeat (level, false)
    else (
      bound := level :: !bound;
      Term.Rewrite_variable level)
  in
  (* A single proof variable binds the whole erased operand. Never
     discriminate on its witness, even at a repeated occurrence. *)
  let proof_variable ctx domain argument =
    let unsupported () = refuse "that matches an irrelevant argument" in
    if
      ctx.Context.level > outer
      || not (Options.prop e.options && Session.proposition e ctx domain)
    then unsupported ();
    match Eval.force core argument with
    | Term.VDef (id, [ Term.EApp proof ]) when id = Term.erased -> (
        match Eval.force core (Eval.force_operand core proof) with
        | Term.VRigid (level, [])
          when level >= 0 && level < ctx.Context.level
               && (not (List.mem level !bound))
               && Session.proposition e ctx (Context.slot_type ctx level) ->
            variable domain level
        | _ -> unsupported ())
    | _ -> unsupported ()
  in
  (* Agda builds a Miller pattern from a variable applied to distinct
     locals. Other applications stand for equations that it checks after
     the match. *)
  let abstraction ctx level arguments =
    let unsupported () = refuse "with this left-hand side pattern" in
    let local operand =
      match Eval.force core operand with
      | Term.VRigid (local, []) when local >= outer ->
          ctx.Context.level - 1 - local
      | _ -> unsupported ()
    in
    let indices = List.map local arguments in
    if
      List.mem level !bound
      || List.compare_lengths (List.sort_uniq Int.compare indices) indices <> 0
    then unsupported ();
    bound := level :: !bound;
    Term.Rewrite_abstraction (level, indices)
  in
  let applications =
    List.for_all (function Term.EApp _ -> true | Term.EProj _ -> false)
  in
  let rec pattern (ctx : Context.t) type_ value =
    let type_ = Eval.force core type_ in
    let value = Eval.force core value in
    let waiting = function
      | Term.VFlex _ -> true
      | Term.VBlocked (id, _, blocker) ->
          blocker <> Term.rigid
          && not (blocker = Term.undefined id && abstract_function e id)
      | _ -> false
    in
    (* Agda's [abortIfBlocked]: a pattern is built from a stuck term. *)
    if waiting type_ || waiting value then
      refuse "whose left-hand side waits for a definition or metavariable";
    match (type_, value) with
    | _, Term.VRigid (level, [])
      when level < outer && (ctx.level = outer || List.mem level !bound) ->
        variable type_ level
    | _, Term.VRigid (level, spine) when level < outer && applications spine ->
        abstraction ctx level (Eval.arguments_of core spine)
    | Term.VPi _, Term.VDef (id, spine)
      when id >= 0
           && (Term.global core id).Term.definition = Term.Axiom
           && Term.rewrite_rules_for core id = []
           && List.for_all
                (function Term.EApp _ -> true | Term.EProj _ -> false)
                spine ->
        Term.Rewrite_function
          ( id,
            applied ctx (Term.global core id).Term.type_value
              (Eval.arguments_of core spine) )
    | Term.VPi (binder, domain, closure), _ ->
        let local = Term.VRigid (ctx.level, []) in
        let inside = Session.bind e ctx binder.Term.name binder domain in
        let codomain = Eval.instantiate core closure local in
        require_set e token inside codomain;
        Term.Rewrite_lambda
          (pattern inside codomain (Eval.apply core value local))
    | Term.VDef (data, _), Term.VRigid (level, _)
      when level >= outer && data >= 0 && Term.eta_record core data ->
        refuse "that matches a record with eta by its projections"
    | _, Term.VRigid (level, spine) when level >= outer && applications spine ->
        Term.Rewrite_local
          ( ctx.level - 1 - level,
            applied ctx
              (Context.slot_type ctx level)
              (Eval.arguments_of core spine) )
    | _, Term.VRigid (level, [ Term.EProj (field, projection) ])
      when List.mem level !bound -> (
        (* A preceding pattern must already have bound the record. *)
        match Eval.force core (Context.slot_type ctx level) with
        | Term.VDef (data, _) when data >= 0 -> (
            match Session.datatype_of e data with
            | Some info
              when info.Term.record && field >= 0
                   && field < Array.length info.projections
                   && info.projections.(field) = projection
                   && not (Term.irrelevant_field info field) ->
                Term.Rewrite_projection (level, field, projection)
            | _ -> refuse "that compares an unavailable record field")
        | _ -> refuse "that compares a field of an unknown record")
    | _, Term.VLit literal -> Term.Rewrite_literal literal
    | Term.VDef (data, _), Term.VCon _
      when projected && data >= 0 && Term.eta_record core data ->
        let term = Session.quote e ctx value in
        if contains_meta term || free_variables ctx.level term <> [] then
          refuse "that captures an open record under a projection";
        Term.Rewrite_closed_record term
    | _, Term.VCon (constructor, fields) ->
        let info = Term.constructor_info core constructor in
        let parameters =
          match type_ with
          | Term.VDef (data, spine) when data = info.Term.datatype ->
              List.filteri
                (fun index _ -> index < info.parameters)
                (Eval.arguments_of core spine)
          | _ -> refuse "that matches a constructor at another type"
        in
        let constructor_type =
          constructor_field_type core constructor parameters ~missing:(fun () ->
              refuse "that matches a constructor with missing parameters")
        in
        Term.Rewrite_application
          ( constructor,
            applied ctx constructor_type
              (Eval.rev_values e.Session.core fields []) )
    | ( Term.VDef (data, _),
        (Term.VDef (other, spine) | Term.VBlocked (other, spine, _)) )
      when Term.eta_record core data && other <> Term.erased ->
        ignore spine;
        refuse "that matches a record with eta by its projections"
    | _, (Term.VDef (other, spine) | Term.VBlocked (other, spine, _))
      when other <> Term.erased
           && List.for_all
                (function Term.EApp _ -> true | Term.EProj _ -> false)
                spine ->
        Term.Rewrite_application
          ( other,
            applied ctx (Term.global core other).Term.type_value
              (Eval.arguments_of core spine) )
    | _ -> refuse "with this left-hand side pattern"
  and applied ctx type_ arguments =
    match arguments with
    | [] ->
        require_set e token ctx type_;
        []
    | argument :: rest -> (
        match Eval.force core type_ with
        | Term.VPi (binder, domain, closure) ->
            let first =
              if binder.Term.irrelevant then proof_variable ctx domain argument
              else (
                require_set e token ctx domain;
                pattern ctx domain argument)
            in
            first :: applied ctx (Eval.instantiate core closure argument) rest
        | _ -> refuse "whose head has fewer arguments")
  in
  applied telescope head_type arguments
