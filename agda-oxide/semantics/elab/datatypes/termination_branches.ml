module Calls = Termination_calls
module Matrix = Termination_matrix
module Domains = Termination_domains
module Group = Termination_group
module Instances = Termination_instances
module Reduction = Termination_reduction
module Shape = Termination_shape
module Terms = Termination_terms

type t = {
  state : Session.state;
  captures : (int * Term.value option Iarray.t) list;
  group : Group.t;
  matrix : Matrix.t;
  shapes : Shape.t;
  reduction : Reduction.t;
  calls : Calls.t;
  (* Globals below this one were completed before the group. *)
  boundary : int;
}

(* The part of a clause read on the way to one leaf of a case tree. *)
type branch = {
  caller : int;
  (* How many parameters were bound without reading their types. *)
  prefix : int;
  (* The caller's type after the parameters bound so far, if known. *)
  remaining : Term.value option;
  types : Domains.types;
  env : Term.operand list;
  size : int;
  (* The levels of the parameters, newest first. *)
  parameters : int list;
  (* The local definitions with their levels, newest first. *)
  lets : (Term.term * int) list;
}

let create (e : Session.state) captures (group : Group.t) matrix shapes
    reduction calls =
  let boundary =
    min e.core.scope.completed_globals (Terms.first_member group.functions)
  in
  { state = e; captures; group; matrix; shapes; reduction; calls; boundary }

let push branch value =
  {
    branch with
    env = { Term.operand_raw = value } :: branch.env;
    size = branch.size + 1;
  }

let bind_parameter t branch =
  let level = branch.size in
  let remaining, types =
    Domains.bind_parameter t.state t.matrix branch.remaining branch.types level
  in
  {
    (push branch (Term.VRigid (level, []))) with
    remaining;
    types;
    parameters = level :: branch.parameters;
  }

let slot_value branch slot = List.nth branch.env (branch.size - 1 - slot)

(* Compare the original branch's parameters when a recursive call is found.
   Analysis beneath a lambda may already have extended its own context. *)
let parameter_patterns core { env; size; parameters; _ } =
  match parameters with
  | [] -> lazy []
  | parameters when size < 64 ->
      Lazy.from_val
        (List.rev_map
           (fun level ->
             Eval.force_operand core (List.nth env (size - 1 - level)))
           parameters)
  | parameters ->
      lazy
        (let slots = Terms.environment_slots core size env in
         let rec collect (slots @ local) found = function
           | [] -> found
           | level :: rest ->
               collect slots (slots.(size - 1 - level) :: found) rest
         in
         collect slots [] parameters [@nontail])

(* For each column of [caller], whether the last projection before it was
   coinductive. In a function defined by the clauses of a field, the columns
   of the function that the field belongs to come first. *)
let follows_coinductive_projection t caller =
  let e = t.state in
  let is_coinductive record =
    Session.Ids.mem e.session.coinductive record
    || Session.builtin e "INFINITY" = Some record
  in
  let rec segments id =
    match Hashtbl.find_opt t.group.parents id with
    | None -> [ (0, false) ]
    | Some { Group.definition; record; _ } ->
        let first_column = Reduction.bind_count t.reduction definition in
        (first_column, is_coinductive record) :: segments definition
  in
  let segments = segments caller in
  (* The last segment starts at column 0. *)
  fun column -> snd (List.find (fun (first, _) -> first <= column) segments)

(* [isEtaOrCoinductiveRecordConstructor]: a record counts as coinductive
   unless it is declared inductive. No clause matches a coinductive record's
   constructor. *)
let shows_smaller_sizes (e : Session.state) constructor =
  let data = (Term.constructor_info e.core constructor).Term.datatype in
  match Session.datatype_of e data with
  | Some { Term.record = true; _ } ->
      (not (Term.eta_record e.core data))
      && Session.Ids.mem e.session.inductive_records data
  | _ -> true

(* Agda's [usableSizeVars]: a pattern variable can witness a decrease through
   its bound [Size< u] when it is bound under a constructor of a datatype or
   of a record declared inductive without eta, or under a size successor, or
   at the top after a coinductive projection. Another record constructor does
   not count, and a coinductive one hides its fields.
   A column that is not structural ([setMasks]) offers only its bare
   variable. *)
let usable_size_variables t caller parameters =
  let e = t.state in
  let core = e.core in
  let follows_projection = follows_coinductive_projection t caller in
  let is_structural = t.matrix.structural_column caller in
  let rec visit ~structural ~usable found value =
    Term.tick core;
    match Eval.force core value with
    | Term.VRigid (level, []) -> if usable then level :: found else found
    | Term.VCon (constructor, fields) when structural ->
        let usable = shows_smaller_sizes e constructor in
        List.fold_left
          (fun found field ->
            let field = Eval.force_operand core field in
            visit ~structural ~usable found field)
          found fields
    (* A size column always counts, so it needs no test here. *)
    | Term.VDef (id, [ Term.EApp inner ]) when id = t.matrix.sizes.successor ->
        let inner = Eval.force_operand core inner in
        visit ~structural ~usable:true found inner
    | _ -> found
  in
  let _, found =
    List.fold_left
      (fun (column, found) value ->
        let structural = is_structural column in
        let usable = follows_projection column in
        (column + 1, visit ~structural ~usable found value))
      (0, []) parameters
  in
  found

(* Only an identity substitution can leave the remaining telescope
   untouched. Check every slot, including restored module captures. *)
let unchanged_environment core branch =
  let rec check size = function
    | [] -> size = 0
    | { Term.operand_raw = Term.VRigid (level, []) } :: rest
      when size > 0 && level = size - 1 ->
        Term.tick core;
        check level rest
    | _ -> false
  in
  check branch.size branch.env

(* Agda eta-expands a clause over the rest of its type before checking it
   ([etaExpandClause]): the body is applied to new parameters. *)
let eta_expand t branch term =
  let core = t.state.core in
  let rec apply term index =
    if index < 0 then term
    else apply (Term.App (term, Term.Var index)) (index - 1)
  in
  let rec expand count remaining branch =
    Term.tick core;
    match Eval.force core remaining with
    | Term.VPi (_, domain, closure) ->
        let level = branch.size in
        let variable = Term.VRigid (level, []) in
        expand (count + 1)
          (Eval.instantiate core closure variable)
          {
            (push branch variable) with
            types = (level, domain) :: branch.types;
            parameters = level :: branch.parameters;
          }
    | _ -> (apply (Termination_inline.shift 0 count term) (count - 1), branch)
  in
  (* A resolved datatype head survives substitution of the branch variables.
     Quoting its indices cannot reveal an eta argument. Keep walking the
     original clause for recursive calls. *)
  let is_resolved_datatype = function
    | Term.VDef (id, _) ->
        id >= 0
        && core.operand_capture = None
        && (not (Eval.rewriting_active core))
        && Option.is_some (Session.datatype_of t.state id)
    | _ -> false
  in
  match branch.remaining with
  | Some remaining
    when Terms.may_call t.group.functions term
         && not (is_resolved_datatype remaining) -> (
      (* Only a function type adds parameters, and quotation keeps the weak
         head. A remaining path or datatype need not be normalized only to
         find that nothing is expanded. *)
      match Eval.force core remaining with
      (* Reapplying the identity would normalize every proof in each
         domain. Still open the full telescope and inspect the body. *)
      | Term.VPi _ as type_
        when core.call_inference = Term.Lossy
             && (not t.matrix.sized) && core.faces.path < 0
             && core.operand_capture = None
             && (not (Eval.rewriting_active core))
             && unchanged_environment core branch ->
          expand 0 type_ branch
      | Term.VPi _ ->
          let type_ = Eval.quote core branch.size remaining in
          expand 0 (Eval.eval core branch.env type_) branch
      | _ -> (term, branch))
  | _ -> (term, branch)

(* A pattern binder may introduce a field function after the group starts. It
   cannot call the group if its entire body only projects the last slot
   through checked, earlier fields. The reference scan still visits every
   argument of the application. *)
let only_projects t id =
  let core = t.state.core in
  Term.tick core;
  let entry = Term.global core id in
  let is_checked_field field =
    field >= 0 && field < t.boundary && not (Term.global core field).Term.sealed
  in
  let rec projects_last depth = function
    | Term.Proj (record, slot, field) when depth < 32 && is_checked_field field
      -> (
        Term.tick core;
        match Termination_projections.canonical_projection t.state field with
        | Some (_, index) when index = slot -> projects_last (depth + 1) record
        | _ -> false)
    | Term.Var 0 -> true
    | _ -> false
  in
  let rec body arity tree =
    Term.tick core;
    match tree with
    | Term.Bind rest when arity < 128 -> body (arity + 1) rest
    | Term.Body (Term.Proj _ as term) when arity > 0 -> projects_last 0 term
    | _ -> false
  in
  match entry.Term.definition with
  | Term.Function { tree = Some tree; builtin = None; _ }
    when (not entry.sealed) && not (Hashtbl.mem t.group.components.component id)
    ->
      body 0 tree
  | _ -> false

(* An earlier INLINE function can duplicate an inferred argument under each
   nested lambda. Before expanding a continuation, check whether the body and
   its branch environment can reach this group. An incomplete probe, a
   possible local call or any original instance term still needs the ordinary
   walk. *)
let is_independent ?projection t branch term =
  let core = t.state.core in
  core.faces.path < 0
  && core.operand_capture = None
  && (not (Eval.rewriting_active core))
  && (not (Terms.may_reach_member ?projection core t.boundary branch.env term))
  && (not (Instances.occurs t.state term))
  && List.for_all
       (fun (bound, _) -> not (Terms.may_call t.group.functions bound))
       branch.lets

let calls_earlier_inline t term =
  match Unify.application_head term with
  | Term.Def id ->
      id >= 0 && id < t.boundary && Session.Ids.mem t.state.session.inline id
  | _ -> false

type inlined =
  | Result of Term.term
  (* A redex whose argument is bound as a local value instead. *)
  | Bind_input of { input : Term.term; body : Term.term }

(* Stop on the exact beta redex exposed by the inliner, after it has checked
   any arguments dropped by wrappers. When the body itself passes a
   continuation, substituting x can duplicate it throughout the rest of the
   chain. Instead bind this checked input as for [Bound]. *)
let rec inline t branch fuel term =
  let is_plain (binder : Term.binder) =
    binder.visibility = Term.Explicit
    && not
         (t.matrix.sized || t.group.guarded_group || binder.erased
        || binder.irrelevant)
  in
  match term with
  | _ when fuel = 0 -> Result term
  | Term.App (Term.Lam (binder, (Term.App (_, Term.Lam _) as body)), input)
    when is_plain binder
         && calls_earlier_inline t body
         && is_independent ~projection:(only_projects t) t branch input ->
      Term.tick t.state.core;
      Bind_input { input; body }
  | _ ->
      let next = Shape.inlined t.shapes ~fuel:1 branch.env branch.size term in
      if next == term then Result term else inline t branch (fuel - 1) next

(* The local definitions that [term] uses, directly or through another. The
   newest definitions come first, so a definition used by another is reached
   after it. *)
let used_definitions branch term =
  let uses level (term, scope) = Term.free_in (scope - 1 - level) term in
  List.fold_left
    (fun used ((_, level) as definition) ->
      if uses level (term, branch.size) || List.exists (uses level) used then
        definition :: used
      else used)
    [] branch.lets

(* Inspect the right side of a clause. A local definition, such as
   [using p ← e], stands for its value where it is used, as Agda substitutes
   it. Its calls are compared at each leaf below it that uses it, whose
   patterns later splits may have refined: matching a balance proof can show
   that an index decreases. *)
let inspect_leaf t branch term =
  let term, branch = eta_expand t branch term in
  let { caller; types; env; size; _ } = branch in
  let parameters = parameter_patterns t.state.core branch in
  let usable = lazy (usable_size_variables t caller (Lazy.force parameters)) in
  t.matrix.current := (env, size, types, usable);
  let site = { Calls.caller; parameters; env; size; guarded = true } in
  List.iter
    (fun (bound, level) ->
      if Terms.may_call t.group.functions bound then
        (* Agda substitutes the definition where it is used, maybe in an
           argument, so its calls are not taken as guarded. *)
        let env = Context.drop (size - level) env in
        Calls.inspect t.calls
          { site with env; guarded = false }
          (Instances.restore t.state bound))
    (used_definitions branch term);
  Calls.inspect t.calls site (Instances.restore t.state term);
  t.matrix.current := t.matrix.no_leaf

(* One split of a case tree on a value of the datatype [data]. *)
type split = {
  data : int;
  info : Term.datatype;
  (* For each constructor, the slots that its indices determine. *)
  refinements : (int * Term.term) list iarray option;
}

let refine_slots t split ordinal env =
  let refinements =
    match split.refinements with
    | None -> []
    | Some branches -> Iarray.get branches ordinal
  in
  let rec update index values refinements =
    match (refinements, values) with
    | [], _ -> values
    | (next, term) :: rest, _ :: values when index = next ->
        { Term.operand_raw = Shape.forced_shape t.shapes env term }
        :: update (index + 1) values rest
    | _, value :: values -> value :: update (index + 1) values refinements
    | _, [] -> raise (Term.Internal "termination index refinement")
  in
  (refinements <> [], update 0 env refinements)

(* The branch of [constructor] over a variable: the variable becomes the
   constructor applied to new variables for its fields. *)
let refine_variable t split branch variable constructor count =
  let e = t.state and { env; size; types; _ } = branch in
  let core = e.core and sized = t.matrix.sized in
  let fixes_fields () =
    count > 0 && split.info.indices > 0
    && Option.is_some (Term.constructor_info core constructor).Term.index_fields
  in
  let types, aliases =
    if not (sized || fixes_fields ()) then (types, [])
    else
      let type_ =
        if variable < branch.prefix then
          Domains.initial_type e t.matrix branch.caller variable
        else List.assoc_opt variable types
      in
      match type_ with
      | None -> (types, [])
      | Some type_ ->
          Domains.bind_fields e t.matrix split.data constructor type_ env size
            count types
  in
  (* Build the pattern with its rigid aliases in place. An outer constructor
     will read this entire value when the environment is refreshed after a
     split. *)
  let fields =
    List.init count (fun index ->
        match List.assoc_opt (size + index) aliases with
        | Some (Term.VRigid (prior, []) as value) when prior < size -> value
        | _ -> Term.VRigid (size + index, []))
  in
  let pattern =
    List.fold_left (Eval.apply core)
      (Eval.eval core [] (Term.Con constructor))
      fields
  in
  let extended = List.fold_left push branch fields in
  let substitute position current =
    let level = extended.size - 1 - position in
    if level = variable then { Term.operand_raw = pattern }
    else if sized then
      match List.assoc_opt level aliases with
      | Some alias -> { Term.operand_raw = alias }
      | None -> current
    else current
  in
  { extended with types; env = List.mapi substitute extended.env }

let push_fields branch count fields =
  {
    branch with
    env = Eval.push_fields fields branch.env;
    size = branch.size + count;
  }

(* The branch of [constructor], which has [count] fields, for the value being
   split, and whether matching refined the values bound before it. [None] is
   a branch that the value does not select. *)
let select_constructor t split branch value constructor count =
  let e = t.state in
  let core = e.core in
  let is_builtin name = Session.builtin e name = Some constructor in
  match Eval.force core (Eval.force_operand core value) with
  | Term.VRigid (variable, []) ->
      Some (refine_variable t split branch variable constructor count, true)
  | Term.VCon (found, fields) when found = constructor ->
      Some (push_fields branch count fields, false)
  | Term.VLit ((Term.Nat _ | Term.Wide_nat _) as number) ->
      if Term.natural_zero number then
        if is_builtin "ZERO" then Some (branch, false) else None
      else if is_builtin "SUC" then
        Some (push branch (Term.VLit (Term.natural_pred number)), false)
      else None
  | _ ->
      let fields =
        Terms.projected_fields core split.info (Eval.force_operand core value)
      in
      if List.length fields = count then
        Some (push_fields branch count fields, false)
      else None

let rec walk t branch tree =
  match tree with
  | Term.Bind rest -> walk t (bind_parameter t branch) rest
  | Term.Bound (term, rest) ->
      let value = Shape.shape t.shapes branch.env term in
      let lets = (term, branch.size) :: branch.lets in
      walk t { (push branch value) with lets } rest
  | Term.Unreachable | Term.Copattern _ -> ()
  | Term.Body term -> walk_body t branch term
  | Term.Split_literal { cases; fallback; _ } ->
      (* Strings and characters have no constructor fields to descend into. *)
      Iarray.iter
        (fun (_, subtree) ->
          Term.tick t.state.core;
          walk t branch subtree)
        cases;
      walk t branch fallback
  | Term.Split { slot; data; branches; index_refinements } ->
      let info = Option.get (Session.datatype_of t.state data) in
      let split = { data; info; refinements = index_refinements } in
      let value = slot_value branch slot in
      Iarray.iteri
        (fun ordinal subtree ->
          Option.iter
            (fun (count, subtree) ->
              let constructor = info.constructors.(ordinal) in
              Option.iter
                (fun (branch, refined) ->
                  walk_constructor t split branch ordinal ~refined subtree)
                (select_constructor t split branch value constructor count))
            subtree)
        branches

and walk_body t branch term =
  match term with
  | Term.App (_, Term.Lam _)
    when calls_earlier_inline t term && is_independent t branch term ->
      ()
  | _ -> (
      match inline t branch 16 term with
      | Bind_input { input; body } ->
          let value = Shape.shape t.shapes branch.env input in
          walk t (push branch value) (Term.Body body)
      | Result (Term.Lam (_, body)) ->
          (* A lambda at the start of the body is one more parameter. *)
          walk t (bind_parameter t branch) (Term.Body body)
      | Result term -> inspect_leaf t branch term)

and walk_constructor t split branch ordinal ~refined subtree =
  let outer_dots = !(t.matrix.dot_heads) in
  let determined, env = refine_slots t split ordinal branch.env in
  let env =
    if refined || determined then
      Terms.refresh_environment t.state.core branch.size env
    else env
  in
  walk t { branch with env } subtree;
  t.matrix.dot_heads := outer_dots

(* Keep the runtime prefix positions, but give each defined slot its original
   value in the clause telescope. For example a captured [rest] can be
   [z ∷ ys], whose fields are the remaining fresh parameters. Its matrix row
   and column are both unknown. *)
let restore_captures t capture branch =
  let e = t.state in
  let shape =
    if Session.Ids.length e.session.higher_inductive = 0 then Shape.shape
    else Shape.forced_shape
  in
  let restore index original =
    Term.tick e.core;
    match Iarray.get capture (branch.size - 1 - index) with
    | None -> original
    | Some value ->
        let term = Eval.quote e.core branch.size value in
        { Term.operand_raw = shape t.shapes branch.env term }
  in
  { branch with env = List.mapi restore branch.env }

let rec bind_captured t arity branch tree =
  if branch.size = arity then (branch, tree)
  else
    match tree with
    | Term.Bind rest -> bind_captured t arity (bind_parameter t branch) rest
    | _ -> raise (Term.Internal "termination capture prefix")

(* Bind up to [limit] leading parameters at once, without reading their
   types. *)
let bind_prefix core branch type_ limit tree =
  let rec leading count = function
    | Term.Bind rest when count < limit -> leading (count + 1) rest
    | rest -> (count, rest)
  in
  let count, rest = leading 0 tree in
  match Eval.Application.telescope_body core type_ count with
  | Null -> (branch, tree)
  | This body ->
      Term.charge core count;
      let last = count - 1 in
      let levels = List.init last (fun index -> last - 1 - index) in
      let env =
        List.map
          (fun level -> { Term.operand_raw = Term.VRigid (level, []) })
          levels
      in
      let variable = Term.VRigid (last, []) in
      ( {
          branch with
          prefix = count;
          remaining = Some (Eval.instantiate_body core env body variable);
          env = { Term.operand_raw = variable } :: env;
          size = count;
          parameters = last :: levels;
        },
        rest )

(* Record the calls in every clause of [caller], whose case tree is [tree]. *)
let inspect_clauses t caller tree =
  let core = t.state.core in
  let type_ = (Term.global core caller).Term.type_value in
  let capture = List.assoc_opt caller t.captures in
  let start =
    {
      caller;
      prefix = 0;
      remaining = Some type_;
      types = [];
      env = [];
      size = 0;
      parameters = [];
      lets = [];
    }
  in
  let limit =
    match capture with
    | Some capture -> min (Iarray.length capture) 64
    | None -> 64
  in
  let branch, tree =
    if t.matrix.sized || core.faces.path >= 0 then (start, tree)
    else bind_prefix core start type_ limit tree
  in
  match capture with
  | None -> walk t branch tree
  | Some capture ->
      let branch, tree = bind_captured t (Iarray.length capture) branch tree in
      walk t (restore_captures t capture branch) tree
