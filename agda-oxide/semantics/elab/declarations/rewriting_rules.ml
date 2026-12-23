(* Agda's [checkRewriteRule]: a proof of [rel us lhs rhs] is a rule if it
   passes the checks below. Each step refuses what the later ones cannot
   handle. *)

module Patterns = Rewriting_patterns
module Heads = Rewriting_heads

(* An illegal rule is reported as a warning and left out. *)
exception Ignored

type proof = {
  e : Session.state;
  token : int;
  name : string;  (** as the pragma writes it *)
  id : int;
  ctx : Session.ctx;  (** the variables of the rule *)
}

let unsupported { e; token; _ } feature = Session.unsupported e token feature

let ignore_rule { e; token; _ } warning message =
  Session.warn e token warning message;
  raise Ignored

let ignore_illegal proof warning reason =
  ignore_rule proof warning
    (proof.name ^ " is not a legal rewrite rule, since " ^ reason)

let head_name proof head =
  Term.short_name (Term.global proof.e.core head).Term.name

let index_of { ctx; _ } level = ctx.level - 1 - level

let show_variables { ctx; _ } indices =
  String.concat ", " (List.map (List.nth (Context.display ctx)) indices)

let require_defined proof =
  match (Term.global proof.e.core proof.id).definition with
  | Term.Function { tree = None; _ }
    when not (Patterns.abstract_function proof.e proof.id) ->
      ignore_rule proof RewriteBeforeFunctionDefinition
        ("Rewrite rule from function " ^ proof.name
       ^ " cannot be added before the function definition")
  | _ -> ()

let require_sets { e; token; ctx; _ } target =
  Patterns.require_set e token ctx target;
  if Options.prop e.options then
    for level = 0 to ctx.level - 1 do
      let domain = Context.slot_type ctx level in
      if not (Session.proposition e ctx domain) then
        Patterns.require_set e token ctx domain
    done

(* The relation that the proof's type applies, and its arguments. *)
let relation proof target =
  let relations = Interface.rewrite_relations proof.e.session.view in
  match target with
  | Term.VDef (relation, (_ :: _ :: _ as spine))
    when List.mem relation relations && Patterns.is_application spine ->
      (relation, spine)
  | _ ->
      ignore_rule proof RewriteDoesNotTargetRewriteRelation
        (proof.name ^ " does not target rewrite relation")

(* The two sides of the rule. *)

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

(* The sides as written: the codomain below the telescope. *)
let written_sides proof relation ~arity =
  let core = proof.e.core in
  let size = proof.ctx.level in
  let rec codomain depth = function
    | Term.Pi (_, _, body) when depth < size -> codomain (depth + 1) body
    | term when depth = size -> term
    | _ -> unsupported proof "a rewrite rule whose telescope is computed"
  in
  let is_relation written =
    written = relation || Heads.forwards_relation core written relation arity
  in
  match Term.spine_view [] (codomain 0 (Term.global core proof.id).type_) with
  | Term.Def written, arguments
    when List.length arguments = arity && is_relation written -> (
      match List.rev arguments with
      | rhs :: lhs :: _ -> (lhs, rhs)
      | _ -> raise (Term.Internal "rewrite relation without two arguments"))
  | _ -> unsupported proof "a rewrite rule whose relation is computed"

let sides proof relation ~arity =
  let lhs, rhs = written_sides proof relation ~arity in
  let instantiate = instantiate_metas proof.e proof.ctx.level in
  let lhs = instantiate lhs and rhs = instantiate rhs in
  if Patterns.contains_meta lhs || Patterns.contains_meta rhs then
    unsupported proof "a rewrite rule with metavariables";
  (lhs, rhs)

(* The symbol that the left-hand side applies. *)

type head = {
  symbol : int;
  constructor : Term.constructor option;
  arguments : Term.term list;
  prefix : Term.term list;
      (** the parameters of a field, which are absent at run time *)
}

let refuse_head proof =
  ignore_illegal proof RewriteLHSNotDefinitionOrConstructor
    "the left-hand side is neither a defined symbol nor a constructor"

let rec is_natural_literal core = function
  | Term.Lit (Term.Nat _ | Term.Wide_nat _) -> true
  | Term.Con id -> id = core.Term.nat_zero
  | Term.App (Term.Con id, argument) when id = core.Term.nat_suc ->
      is_natural_literal core argument
  | _ -> false

let require_rewritable proof symbol ~prefix =
  let e = proof.e in
  match (Term.global e.core symbol).definition with
  | Term.Axiom -> ()
  | Term.Function _ ->
      if
        Session.Ids.mem e.session.inline symbol
        || Session.copied_from e.session symbol >= 0
      then unsupported proof "a rewrite rule whose head is inlined";
      if prefix = [] && Heads.projection_like_candidate e symbol then
        unsupported proof "a rewrite rule whose head may be projection-like"
  | Term.Datatype _ ->
      ignore_illegal proof RewriteHeadSymbolIsTypeConstructor
        ("the head symbol " ^ head_name proof symbol ^ " is a type constructor.")
  | Term.Primitive _ -> unsupported proof "a rewrite rule for a primitive"
  | Term.Constructor _ -> unsupported proof "a rewrite rule for a constructor"

let head proof lhs =
  let core = proof.e.core in
  let written, arguments, prefix = Heads.rule_head proof.e lhs in
  match written with
  | Term.Def symbol ->
      require_rewritable proof symbol ~prefix;
      { symbol; constructor = None; arguments; prefix }
  | Term.Con symbol when not (is_natural_literal core lhs) ->
      let info = Term.constructor_info core symbol in
      if
        (Term.datatype_info core info.datatype).record
        || List.length arguments <> info.fields
      then unsupported proof "a rewrite rule for this constructor";
      { symbol; constructor = Some info; arguments; prefix }
  | _ -> refuse_head proof

let refuse_missing_parameters proof =
  unsupported proof
    "a rewrite rule whose constructor parameters are not available"

let constructor_parameters proof head (relation, spine) =
  match head.constructor with
  | Some info when info.parameters > 0 -> (
      match
        Patterns.constructor_parameters proof.e.core info relation spine
      with
      | Some parameters -> parameters
      | None -> refuse_missing_parameters proof)
  | _ -> []

(* The parameters of a constructor have to be distinct variables. *)
let parameter_levels proof head parameters =
  let { e; ctx; _ } = proof in
  let add levels = function
    | Term.VRigid (level, [])
      when level >= 0 && level < ctx.level && not (List.mem level levels) ->
        level :: levels
    | _ ->
        ignore_illegal proof RewriteConstructorParametersNotGeneral
          ("the constructor parameters are not fully general:\n  Constructor: "
          ^ head_name proof head.symbol
          ^ "\n  Parameters: ["
          ^ String.concat ", " (List.map (Session.show e ctx) parameters)
          ^ "]")
  in
  List.fold_left add [] parameters

let refuse_duplicate proof head =
  let is_same (rule : Term.rewrite_rule) = rule.proof = proof.id in
  if List.exists is_same (Term.rewrite_rules_for proof.e.core head.symbol) then
    ignore_rule proof DuplicateRewriteRule
      ("Rewrite rule " ^ proof.name ^ " has already been added")

(* Agda's [checkNoLhsReduction]: the left-hand side must be stuck, with
   arguments convertible with those written. A clause can return another
   application of the head, as [g zero (g x zero)] reduces to [g x zero].
   Return the values of the written arguments. *)
let stuck_arguments proof lhs head =
  let { e; ctx; _ } = proof in
  let core = e.core in
  let value = Eval.force core (Session.eval e ctx lhs) in
  let refuse_reduction () =
    ignore_illegal proof RewriteLHSReduces
      ("the left-hand side "
      ^ Session.show_term e ctx lhs
      ^ " reduces to " ^ Session.show e ctx value)
  in
  let is_projection field projection id spine =
    projection = head.symbol
    && Heads.field_matches e field projection (List.length head.prefix)
    && Heads.unchanged_receiver e ctx head.arguments id spine
  in
  let reduced =
    match value with
    | Term.VDef (id, Term.EProj (field, projection) :: spine)
      when is_projection field projection id spine ->
        [ Term.VDef (id, spine) ]
    | Term.VBlocked (id, Term.EProj (field, projection) :: spine, blocker)
      when is_projection field projection id spine ->
        [ Term.VBlocked (id, spine, blocker) ]
    | (Term.VDef (id, spine) | Term.VBlocked (id, spine, _))
      when id = head.symbol ->
        if not (Patterns.is_application spine) then
          unsupported proof "a rewrite rule that matches a projection";
        Eval.arguments_of core spine
    | Term.VCon (id, fields)
      when Option.is_some head.constructor && id = head.symbol ->
        Eval.rev_values core fields []
    | _ -> refuse_reduction ()
  in
  let written = List.map (Session.eval e ctx) head.arguments in
  if not (Heads.same_arguments e ctx written reduced) then refuse_reduction ();
  written

(* Compile the arguments, and return the variables that they bind too. *)
let patterns proof head parameters arguments =
  let { e; token; ctx; _ } = proof in
  let core = e.core in
  let is_variable = function Term.Rewrite_variable _ -> true | _ -> false in
  let head_type =
    Patterns.constructor_field_type core head.symbol
      ~missing:(fun () -> refuse_missing_parameters proof)
      (List.map (Session.eval e ctx) head.prefix @ parameters)
  in
  let projected = Session.Ids.mem e.session.fields head.symbol in
  let patterns, bound =
    Patterns.compile e token ctx ~projected head_type arguments
  in
  if
    Option.is_some head.constructor
    && head.symbol <> core.nat_suc
    && not (List.for_all is_variable patterns)
  then
    unsupported proof
      "a rewrite rule with a constructor head and a non-variable pattern";
  (patterns, bound)

(* A variable of the rule is a level of the context; a term names it by its
   de Bruijn index. *)
let require_bound proof rhs ~bound ~parameters =
  let size = proof.ctx.level in
  let refuse_unbound indices =
    ignore_illegal proof RewriteVariablesNotBoundByLHS
      ("the following variables are not bound by the left hand side: "
      ^ show_variables proof indices)
  in
  let is_unbound index = not (List.mem (index_of proof index) bound) in
  let is_unused index =
    is_unbound index && not (List.mem (index_of proof index) parameters)
  in
  (match List.filter is_unbound (Patterns.free_variables size rhs) with
  | [] -> ()
  | indices -> refuse_unbound indices);
  (match List.filter is_unused (List.init size Fun.id) with
  | [] -> ()
  | indices -> (
      match (Term.global proof.e.core proof.id).definition with
      | Term.Function _ ->
          (* Agda requires only the arguments that the function uses. *)
          unsupported proof
            "a rewrite rule from a function with unused arguments"
      | _ -> refuse_unbound indices));
  match List.filter (fun level -> List.mem level bound) parameters with
  | [] -> ()
  | repeated ->
      ignore_illegal proof RewriteVariablesBoundMoreThanOnce
        ("the following parameters are bound more than once on the left hand \
          side: "
        ^ show_variables proof (List.map (index_of proof) repeated)
        ^ ". Perhaps you can use a postulate instead of a constructor as the \
           head symbol?")

let check (e : Session.state) token name id : Term.rewrite_rule =
  let core = e.core in
  let proof = { e; token; name; id; ctx = Context.empty () } in
  require_defined proof;
  (* Agda reports a rule whose head or right-hand side waits for the
     definition of another function of the same mutual block. *)
  if e.pending <> [] then
    unsupported proof "a rewrite rule while a definition is pending";
  let ctx, target =
    Rewriting_relations.telescope e (Term.global core id).type_value
  in
  let proof = { proof with ctx } in
  require_sets proof target;
  let ((relation, spine) as target) = relation proof target in
  let lhs, rhs = sides proof relation ~arity:(List.length spine) in
  let head = head proof lhs in
  let parameters = constructor_parameters proof head target in
  let levels = parameter_levels proof head parameters in
  refuse_duplicate proof head;
  let arguments = stuck_arguments proof lhs head in
  let patterns, bound = patterns proof head parameters arguments in
  require_bound proof rhs ~bound ~parameters:levels;
  {
    proof = id;
    head = head.symbol;
    uninvertible =
      String.starts_with ~prefix:(e.qualifier ^ ".")
        (Term.global core head.symbol).name;
    patterns;
    arity = List.length patterns;
    variables = ctx.level;
    rhs;
  }
