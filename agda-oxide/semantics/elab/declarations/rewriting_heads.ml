(* A field has just the receiver at run time. Check the owning datatype
   and the exact number of omitted arguments before dropping a prefix. *)
let field_matches (e : Session.state) field projection count =
  match Session.Ids.find_opt e.session.fields projection with
  | Some (data, slot) when slot = field -> (
      match Session.datatype_of e data with
      | Some
          ({ Term.record = true; parameters; defined = true; eta = false; _ } as
           info) ->
          parameters = count && field >= 0
          && field < Array.length info.projections
          && info.projections.(field) = projection
          && not (Term.irrelevant_field info field)
      | _ -> false)
  | _ -> false

(* Only specialize the field type at a variable. The receiver pattern
   must recover that variable independently. A concrete parameter would
   impose an extra test that the evaluator cannot perform. *)
let rule_head e lhs =
  let head, args = Term.spine_view [] lhs in
  match (head, args) with
  | Term.Proj (record, field, projection), []
    when field_matches e field projection 0 ->
      (Term.Def projection, [ record ], [])
  | Term.Def projection, [ (Term.Var _ as parameter); record ] -> (
      match Session.Ids.find_opt e.session.fields projection with
      | Some (_, field) when field_matches e field projection 1 ->
          (head, [ record ], [ parameter ])
      | _ -> (head, args, []))
  | _ -> (head, args, [])

(* The side conditions below use the original endpoints. A transparent
   definition [x ≈ y = Id x y] preserves them only if its entire telescope
   is forwarded in order, including all implicit parameters. *)
let forwards_relation core alias relation arity =
  let rec applied index = function
    | Term.App (fn, Term.Var i) when i = index && index < arity ->
        Term.tick core;
        applied (index + 1) fn
    | Term.Def id -> id = relation && index = arity
    | _ -> false
  in
  let rec binds count = function
    | Term.Bind rest when count < arity ->
        Term.tick core;
        binds (count + 1) rest
    | Term.Body body when count = arity -> applied 0 body
    | _ -> false
  in
  alias >= 0
  && Term.rewrite_rules_for core alias = []
  &&
  match Term.global core alias with
  | {
   Term.definition = Term.Function { tree = Some tree; builtin = None; _ };
   sealed = false;
   _;
  } ->
      binds 0 tree
  | _ -> false

let same_arguments e ctx terms values =
  List.compare_lengths terms values = 0
  && List.for_all2
       (fun term value ->
         term == value
         || Unify.convertible e.Session.core ctx.Context.level term value)
       terms values

(* Comparing the whole receiver after evaluation would also accept
   [field (alias x)] when [alias x] reduces to [delay x]. Require
   the same postulate and compare the original arguments separately. *)
let unchanged_receiver (e : Session.state) ctx written id spine =
  let rec original current =
    Term.tick e.core;
    let source = Session.copied_from e.session current in
    if source >= 0 && source < current then original source else current
  in
  let applications =
    List.for_all (function Term.EApp _ -> true | Term.EProj _ -> false)
  in
  match written with
  | [ receiver ] -> (
      match Term.spine_view [] receiver with
      | Term.Def subject, args
        when subject >= 0 && id >= 0 && original subject = id -> (
          (Term.global e.core id).definition = Term.Axiom
          && applications spine
          &&
          match Eval.force e.core (Session.eval e ctx (Term.Def subject)) with
          | (Term.VDef (source, prefix) | Term.VBlocked (source, prefix, _))
            when source = id && applications prefix ->
              same_arguments e ctx
                (Eval.arguments_of e.core prefix
                @ List.map (Session.eval e ctx) args)
                (Eval.arguments_of e.core spine)
          | _ -> false)
      | _ -> false)
  | _ -> false

(* Agda's [makeProjection] excludes recursive definitions. A direct
   application in a checked clause suffices. Leave indirect calls and
   unrecognised or deep syntax to the conservative candidate check. *)
let directly_recursive core id tree =
  let rec calls depth term =
    Term.tick core;
    match term with
    | Term.App (Term.Def head, _) when head = id -> true
    | Term.App (fn, argument) when depth > 0 ->
        calls (depth - 1) fn || calls (depth - 1) argument
    | _ -> false
  in
  let rec branch depth tree =
    Term.tick core;
    match tree with
    | (Term.Bind rest | Term.Bound (_, rest)) when depth > 0 ->
        branch (depth - 1) rest
    | Term.Split { branches; _ } when depth > 0 ->
        Iarray.exists
          (function
            | None ->
                Term.tick core;
                false
            | Some (_, body) -> branch (depth - 1) body)
          branches
    | Term.Body body -> calls depth body
    | _ -> false
  in
  branch 32 tree

(* Agda's [eligibleForProjectionLike] requires a datatype, record or
   postulate applied to exactly the preceding arguments in order. *)
let projection_like_candidate (e : Session.state) id =
  let global = Term.global e.core id in
  (* A projection can only inspect its principal argument. Before
     the first split, consecutive binds preserve the telescope slots. *)
  let rec first_split = function
    | Term.Bind next ->
        Term.tick e.core;
        first_split next
    | Term.Split { slot; _ } | Term.Split_literal { slot; _ } -> Some slot
    | _ -> None
  in
  let split =
    match global.definition with
    | Term.Function { tree = Some tree; _ } -> first_split tree
    | _ -> None
  in
  let rec principal count index = function
    | Term.App (fn, Term.Var i) when index < count && index = i ->
        Term.tick e.core;
        principal count (index + 1) fn
    | Term.Def head when index = count && head >= 0 -> (
        match (Term.global e.core head).Term.definition with
        | Term.Datatype _ | Term.Axiom -> true
        | _ -> false)
    | _ -> false
  in
  let rec candidate count = function
    | Term.Pi (_, domain, body) ->
        count > 0
        && Option.fold ~none:true ~some:(( = ) count) split
        && principal count 0 domain
        || candidate (count + 1) body
    | _ -> false
  in
  Options.projection_like e.Session.options
  && (not (Session.Ids.mem e.session.not_projection_like id))
  && candidate 0 global.type_
  &&
  match global.definition with
  | Term.Function { tree = Some tree; builtin = None; _ } when not global.sealed
    ->
      not (directly_recursive e.core id tree)
  | _ -> true

(* Eta expansion leaves the head neutral when the case tree needs to
   inspect precisely the fresh argument. A split on a captured value
   could reduce instead, changing the pattern and its bindings. *)
let function_pattern core id spine =
  let rec split index spine tree =
    Term.tick core;
    match (spine, tree) with
    | _ :: rest, Term.Bind next -> split (index + 1) rest next
    | [], Term.Bind (Term.Split { slot; data; _ }) ->
        slot = index && not (Term.eta_record core data)
    | _ -> false
  in
  match (Term.global core id).Term.definition with
  | Term.Axiom -> true
  | Term.Function { tree = Some tree; builtin = None; _ } -> split 0 spine tree
  | _ -> false
