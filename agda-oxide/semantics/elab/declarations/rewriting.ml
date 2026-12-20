(* Agda.TypeChecking.Rewriting turns a proof of [rel us lhs rhs] into
   [lhs ↦ rhs] for stuck applications. Decision 0567 describes the
   supported first-order fragment and warnings for illegal rules. *)

let need_option e token =
  if not (Options.rewriting e.Session.options) then
    Session.fail e token
      "[NeedOptionRewriting] Option --rewriting needed to add and use rewrite \
       rules";
  match Options.cubical e.options with
  | `None -> ()
  | `Full | `Erased ->
      Session.unsupported e token "rewrite rules under Cubical Agda"

(* Matching must not distinguish proofs. When Prop is enabled only admit
   domains and results whose sort we can establish in the Set hierarchy. *)
let require_set e token ctx type_ =
  if Options.prop e.Session.options then
    match Option.map (Eval.force e.core) (Session.type_of e ctx type_) with
    | Some (Term.VSort (Term.VUniverse _ | Term.VOmega _)) -> ()
    | _ -> Session.unsupported e token "a rewrite rule outside Set under --prop"

(* A pragma names a definition by a possibly qualified name. *)
let resolve e name =
  match List.rev (String.split_on_char '.' name) with
  | [] -> None
  | last :: path ->
      Option.bind
        (Scope.find_module e.Session.scope (List.rev path))
        (fun scope -> Scope.find scope last)

(* The telescope of a type: its binders and its codomain, with each binder
   instantiated by a fresh variable of the context. *)
let telescope e type_ =
  let rec walk ctx type_ =
    match Eval.force e.Session.core type_ with
    | Term.VPi (binder, domain, closure) ->
        let variable = Term.VRigid (ctx.Context.level, []) in
        walk
          (Session.bind e ctx binder.Term.name binder domain)
          (Eval.instantiate e.core closure variable)
    | core -> (ctx, core)
  in
  walk (Context.empty ()) type_

let relation_problem e token name reason =
  Session.fail e token
    ("[IncorrectTypeForRewriteRelation] " ^ name
   ^ " does not have the right type for a rewriting relation because " ^ reason
    )

(* Agda reduces an eta-expanded reference before taking its name.
   Fresh arguments leave a case split stuck but let a relation that returns
   one of its arguments reduce to a variable. *)
let reduced_relation_head core id (ctx : Context.t) =
  let arguments = List.rev_map (Eval.force_operand core) ctx.env in
  let relation = Eval.force core (Eval.apply_global core id arguments) in
  (* The newest postfix projection is the application's outer head, as
     in Agda's [unSpine]. *)
  let rec head name = function
    | Term.EProj (_, projection) :: _ -> Some projection
    | Term.EApp _ :: rest -> head name rest
    | [] -> name
  in
  match relation with
  | Term.VDef (id, spine) | Term.VBlocked (id, spine, _) -> head (Some id) spine
  | Term.VRigid (_, spine) | Term.VFlex (_, spine) -> head None spine
  | _ -> None

(* Agda's [verifyBuiltinRewrite]: the relation takes at least two arguments,
   the last two visible, and its type ends in a sort. *)
let bind_relation e token name =
  need_option e token;
  let id =
    match resolve e name with
    | Some { entity = Session.Global { id; _ }; _ } -> id
    | Some _ ->
        Session.unsupported e token
          "a rewrite relation that is not a definition"
    | None -> Session.fail e token ("not in scope: " ^ name)
  in
  let ctx, core = telescope e (Term.global e.Session.core id).Term.type_value in
  (match ctx.binders with
  | last :: before :: _ ->
      if
        last.Term.visibility <> Term.Explicit
        || before.Term.visibility <> Term.Explicit
      then
        relation_problem e token name
          "its two final arguments are not both visible."
  | _ -> relation_problem e token name "it should accept at least two arguments");
  (match core with
  | Term.VSort _ -> ()
  | core ->
      relation_problem e token name
        ("its type does not end in a sort, but in " ^ Session.show e ctx core));
  match reduced_relation_head e.core id ctx with
  | Some head when head >= 0 ->
      Session.happened e (Interface.Rewrite_relation head)
  | _ -> Session.fail e token "[InvalidBuiltin] Invalid rewrite relation"

exception Ignored

(* Agda's [instantiateFull]: a solved metavariable applied to arguments is
   replaced by its solution, with the application reduced. *)
let rec instantiate_metas e depth term =
  let under = instantiate_metas e in
  match term with
  | Term.App _ | Term.Meta _ -> (
      match Term.spine_view [] term with
      | Term.Meta meta, _ when Term.meta_solved e.Session.core meta ->
          let env =
            List.init depth (fun index ->
                { Term.operand_raw = Term.VRigid (depth - 1 - index, []) })
          in
          Eval.quote e.core depth (Eval.eval e.core env term)
      | _ -> (
          match term with
          | Term.App (fn, argument) ->
              Term.App (under depth fn, under depth argument)
          | term -> term))
  | Term.Var _ | Term.Def _ | Term.Con _ | Term.Lit _ -> term
  | Term.Lam (binder, body) -> Term.Lam (binder, under (depth + 1) body)
  | Term.Pi (binder, domain, body) ->
      Term.Pi (binder, under depth domain, under (depth + 1) body)
  | Term.Proj (record, field, projection) ->
      Term.Proj (under depth record, field, projection)
  | Term.Sort (Term.Universe level) ->
      Term.Sort (Term.Universe (under depth level))
  | Term.Sort (Term.Proposition level) ->
      Term.Sort (Term.Proposition (under depth level))
  | Term.Sort (Term.Strict level) -> Term.Sort (Term.Strict (under depth level))
  | Term.Sort _ -> term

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

(* Agda's [patternFrom], restricted to first-order patterns. The type
   of each argument decides how it is matched: a variable at a function type
   stands for its eta-expansion, and a pattern at a record type with eta
   other than a variable or the constructor would match by projections. *)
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

let patterns e token ctx ~projected ~bound head_type arguments =
  let core = e.Session.core in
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
  let proof_variable domain argument =
    let unsupported () = refuse "that matches an irrelevant argument" in
    if not (Options.prop e.options && Session.proposition e ctx domain) then
      unsupported ();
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
  let rec pattern type_ value =
    let type_ = Eval.force core type_ in
    let value = Eval.force core value in
    let waiting = function
      | Term.VFlex _ -> true
      | Term.VBlocked (_, _, blocker) -> blocker <> Term.rigid
      | _ -> false
    in
    (* Agda's [abortIfBlocked]: a pattern is built from a stuck term. *)
    if waiting type_ || waiting value then
      refuse "whose left-hand side waits for a definition or metavariable";
    match (type_, value) with
    | _, Term.VRigid (level, []) -> variable type_ level
    | Term.VPi _, Term.VDef (id, spine)
      when id >= 0
           && Rewriting_heads.function_pattern core id spine
           && Term.rewrite_rules_for core id = []
           && List.for_all
                (function Term.EApp _ -> true | Term.EProj _ -> false)
                spine ->
        Term.Rewrite_function
          ( id,
            applied (Term.global core id).Term.type_value
              (Eval.arguments_of core spine) )
    | Term.VPi _, _ -> refuse "that matches a function"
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
            applied constructor_type (Eval.rev_values e.Session.core fields [])
          )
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
            applied (Term.global core other).Term.type_value
              (Eval.arguments_of core spine) )
    | _ -> refuse "with this left-hand side pattern"
  and applied type_ arguments =
    match arguments with
    | [] ->
        require_set e token ctx type_;
        []
    | argument :: rest -> (
        match Eval.force core type_ with
        | Term.VPi (binder, domain, closure) ->
            let first =
              if binder.Term.irrelevant then proof_variable domain argument
              else (
                require_set e token ctx domain;
                pattern domain argument)
            in
            first :: applied (Eval.instantiate core closure argument) rest
        | _ -> refuse "whose head has fewer arguments")
  in
  applied head_type arguments

(* Agda's [checkRewriteRule]: an illegal rule is reported as a warning and
   left out. *)
let check_rule e token written id =
  let core = e.Session.core in
  let global = Term.global core id in
  let illegal warning message =
    Session.warn e token warning message;
    raise Ignored
  in
  let not_legal reason =
    written ^ " is not a legal rewrite rule, since " ^ reason
  in
  (match global.Term.definition with
  | Term.Function { Term.tree = None; _ } -> (
      (* An abstract proof can have a checked but hidden body. *)
      match Session.Ids.find_opt e.session.seals id with
      | Some { owner = Abstract_in _; withheld = Some _; _ } -> ()
      | _ ->
          illegal RewriteBeforeFunctionDefinition
            ("Rewrite rule from function " ^ written
           ^ " cannot be added before the function definition"))
  | _ -> ());
  (* Agda reports a rule whose head or right-hand side waits for the
     definition of another function of the same mutual block. *)
  if e.pending <> [] then
    Session.unsupported e token "a rewrite rule while a definition is pending";
  let ctx, target = telescope e global.type_value in
  require_set e token ctx target;
  if Options.prop e.options then
    for level = 0 to ctx.level - 1 do
      let domain = Context.slot_type ctx level in
      if not (Session.proposition e ctx domain) then
        require_set e token ctx domain
    done;
  let size = ctx.level in
  let relations = Interface.rewrite_relations e.session.view in
  let relation, relation_spine =
    match target with
    | Term.VDef (relation, (_ :: _ :: _ as spine))
      when List.mem relation relations
           && List.for_all
                (function Term.EApp _ -> true | Term.EProj _ -> false)
                spine ->
        (relation, spine)
    | _ ->
        illegal RewriteDoesNotTargetRewriteRelation
          (written ^ " does not target rewrite relation")
  in
  let count = List.length relation_spine in
  (* The rule's sides as written: the codomain below the telescope. *)
  let rec codomain depth = function
    | Term.Pi (_, _, body) when depth < size -> codomain (depth + 1) body
    | term when depth = size -> term
    | _ ->
        Session.unsupported e token "a rewrite rule whose telescope is computed"
  in
  let lhs, rhs =
    match Term.spine_view [] (codomain 0 global.type_) with
    | Term.Def written_relation, arguments
      when List.length arguments = count
           && (written_relation = relation
              || Rewriting_heads.forwards_relation core written_relation
                   relation count) -> (
        match List.rev arguments with
        | rhs :: lhs :: _ -> (lhs, rhs)
        | _ -> raise (Term.Internal "rewrite relation without two arguments"))
    | _ ->
        Session.unsupported e token "a rewrite rule whose relation is computed"
  in
  let lhs = instantiate_metas e size lhs
  and rhs = instantiate_metas e size rhs in
  if contains_meta lhs || contains_meta rhs then
    Session.unsupported e token "a rewrite rule with metavariables";
  let rec natural_literal = function
    | Term.Lit (Term.Nat _ | Term.Wide_nat _) -> true
    | Term.Con id -> id = core.Term.nat_zero
    | Term.App (Term.Con id, argument) when id = core.nat_suc ->
        natural_literal argument
    | _ -> false
  in
  let written_head, written_arguments, prefix =
    Rewriting_heads.rule_head e lhs
  in
  let no_head () =
    illegal RewriteLHSNotDefinitionOrConstructor
      (not_legal
         "the left-hand side is neither a defined symbol nor a constructor")
  in
  let head, constructor =
    match written_head with
    | Term.Def head -> (
        match (Term.global core head).Term.definition with
        | Term.Axiom -> (head, None)
        | Term.Function _ ->
            if
              Session.Ids.mem e.session.inline head
              || Session.copied_from e.session head >= 0
            then
              Session.unsupported e token "a rewrite rule whose head is inlined";
            if prefix = [] && Rewriting_heads.projection_like_candidate e head
            then
              Session.unsupported e token
                "a rewrite rule whose head may be projection-like";
            (head, None)
        | Term.Datatype _ ->
            illegal RewriteHeadSymbolIsTypeConstructor
              (not_legal
                 ("the head symbol "
                 ^ Term.short_name (Term.global core head).Term.name
                 ^ " is a type constructor."))
        | Term.Primitive _ ->
            Session.unsupported e token "a rewrite rule for a primitive"
        | Term.Constructor _ ->
            Session.unsupported e token "a rewrite rule for a constructor")
    | Term.Con _ when natural_literal lhs -> no_head ()
    | Term.Con head ->
        let info = Term.constructor_info core head in
        if
          (Term.datatype_info core info.Term.datatype).Term.record
          || List.length written_arguments <> info.fields
        then Session.unsupported e token "a rewrite rule for this constructor";
        (head, Some info)
    | _ -> no_head ()
  in
  let missing_parameters () =
    Session.unsupported e token
      "a rewrite rule whose constructor parameters are not available"
  in
  let parameters =
    match constructor with
    | Some info when info.Term.parameters > 0 -> (
        match constructor_parameters core info relation relation_spine with
        | Some parameters -> parameters
        | None -> missing_parameters ())
    | _ -> []
  in
  let parameter_levels =
    let rec distinct levels = function
      | [] -> levels
      | Term.VRigid (level, []) :: rest
        when level >= 0 && level < size && not (List.mem level levels) ->
          distinct (level :: levels) rest
      | _ ->
          illegal RewriteConstructorParametersNotGeneral
            (not_legal
               ("the constructor parameters are not fully general:\n\
                \  Constructor: "
               ^ Term.short_name (Term.global core head).Term.name
               ^ "\n  Parameters: ["
               ^ String.concat ", " (List.map (Session.show e ctx) parameters)
               ^ "]"))
    in
    distinct [] parameters
  in
  if
    List.exists
      (fun (rule : Term.rewrite_rule) -> rule.Term.proof = id)
      (Term.rewrite_rules_for core head)
  then
    illegal DuplicateRewriteRule
      ("Rewrite rule " ^ written ^ " has already been added");
  (* Agda's [checkNoLhsReduction]: the left-hand side must be stuck, with
     arguments convertible with those written. A clause can return another
     application of the head, as [g zero (g x zero)] reduces to [g x zero]. *)
  let value = Eval.force core (Session.eval e ctx lhs) in
  let reduces reduct =
    illegal RewriteLHSReduces
      (not_legal
         ("the left-hand side "
         ^ Session.show_term e ctx lhs
         ^ " reduces to " ^ Session.show e ctx reduct))
  in
  let arguments =
    match value with
    | Term.VDef (id, Term.EProj (field, projection) :: spine)
      when projection = head
           && Rewriting_heads.field_matches e field projection
                (List.length prefix)
           && Rewriting_heads.unchanged_receiver e ctx written_arguments id
                spine ->
        [ Term.VDef (id, spine) ]
    | Term.VBlocked (id, Term.EProj (field, projection) :: spine, blocker)
      when projection = head
           && Rewriting_heads.field_matches e field projection
                (List.length prefix)
           && Rewriting_heads.unchanged_receiver e ctx written_arguments id
                spine ->
        [ Term.VBlocked (id, spine, blocker) ]
    | (Term.VDef (other, spine) | Term.VBlocked (other, spine, _))
      when other = head ->
        if
          List.exists
            (function Term.EProj _ -> true | Term.EApp _ -> false)
            spine
        then
          Session.unsupported e token "a rewrite rule that matches a projection";
        Eval.arguments_of e.Session.core spine
    | Term.VCon (other, fields) when Option.is_some constructor && other = head
      ->
        Eval.rev_values e.Session.core fields []
    | reduct -> reduces reduct
  in
  let written = List.map (Session.eval e ctx) written_arguments in
  if not (Rewriting_heads.same_arguments e ctx written arguments) then
    reduces value;
  let bound = ref [] in
  let head_type =
    constructor_field_type core ~missing:missing_parameters head
      (List.map (Session.eval e ctx) prefix @ parameters)
  in
  let projected = Session.Ids.mem e.session.fields head in
  let patterns = patterns e token ctx ~projected ~bound head_type written in
  if
    Option.is_some constructor && head <> core.nat_suc
    && not
         (List.for_all
            (function Term.Rewrite_variable _ -> true | _ -> false)
            patterns)
  then
    Session.unsupported e token
      "a rewrite rule with a constructor head and a non-variable pattern";
  (* A variable of the rule is a level of [ctx]; a term names it by its de
     Bruijn index. *)
  let names = Context.display ctx in
  let unbound indices =
    List.filter (fun index -> not (List.mem (size - 1 - index) !bound)) indices
  in
  let report indices =
    illegal RewriteVariablesNotBoundByLHS
      (not_legal
         ("the following variables are not bound by the left hand side: "
         ^ String.concat ", " (List.map (List.nth names) indices)))
  in
  (match unbound (free_variables size rhs) with
  | [] -> ()
  | indices -> report indices);
  (match
     unbound (List.init size Fun.id)
     |> List.filter (fun index ->
            not (List.mem (size - 1 - index) parameter_levels))
   with
  | [] -> ()
  | indices -> (
      match global.definition with
      | Term.Function _ ->
          (* Agda requires only the arguments that the function uses. *)
          Session.unsupported e token
            "a rewrite rule from a function with unused arguments"
      | _ -> report indices));
  (match List.filter (fun level -> List.mem level !bound) parameter_levels with
  | [] -> ()
  | repeated ->
      illegal RewriteVariablesBoundMoreThanOnce
        (not_legal
           ("the following parameters are bound more than once on the left \
             hand side: "
           ^ String.concat ", "
               (List.map
                  (fun level -> List.nth names (size - 1 - level))
                  repeated)
           ^ ". Perhaps you can use a postulate instead of a constructor as \
              the head symbol?")));
  {
    Term.proof = id;
    Term.head;
    Term.uninvertible =
      String.starts_with ~prefix:(e.qualifier ^ ".")
        (Term.global core head).Term.name;
    Term.patterns;
    Term.arity = List.length patterns;
    Term.variables = size;
    Term.rhs;
  }

(* A [REWRITE] pragma: Agda resolves its names when it checks scope, and
   [addRewriteRules] checks every rule before adding any of them, so no rule
   of the pragma rewrites another's left-hand side. *)
let add_rules e ctx token names =
  if names = [] then
    Session.warn e token EmptyRewritePragma "Empty REWRITE pragma"
  else
    List.filter_map
      (fun name ->
        let not_a_rule () =
          Session.warn e token NotARewriteRule
            (name
           ^ " is not a legal rewrite rule, since the left-hand side is \
              neither a defined symbol nor a constructor");
          None
        in
        if (not (String.contains name '.')) && Context.lookup ctx name >= 0 then
          not_a_rule ()
        else
          match resolve e name with
          | None ->
              Session.warn e token NotInScope ("Not in scope: " ^ name);
              None
          | Some { entity = Session.Global { id; _ }; _ }
          | Some
              {
                entity =
                  Session.Constructors [ { Session.constructor = id; _ } ];
                _;
              } -> (
              need_option e token;
              try Some (check_rule e token name id) with Ignored -> None)
          | Some { entity = Session.Synonym _; _ } -> not_a_rule ()
          | Some _ ->
              Session.unsupported e token ("a rewrite rule named " ^ name))
      names
    |> Session.add_rewrite_rules e
