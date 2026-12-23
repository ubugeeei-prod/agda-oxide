module Components = Termination_components
module Mentions = Termination_mentions
module Terms = Termination_terms
module SizeChange = Size_change

(* The definition that a copattern function belongs to: the function of one
   field of a record. *)
type parent = { definition : int; record : int; field : int }

type t = {
  state : Session.state;
  functions : Mentions.member list;
  mentions : Mentions.t;
  components : Components.t;
  (* Whether Agda has confirmed that a component terminates: one without a
     cycle at once, another once it is checked. *)
  confirmed : (int, unit) Hashtbl.t;
  (* A definition by copatterns is defined by the functions of its fields. A
     call to it is a call to each of them, as Agda's clauses for those fields
     are clauses of the one function. *)
  copatterns : (int, int * int iarray) Hashtbl.t;
  parents : (int, parent) Hashtbl.t;
  (* Whether a function of the group is defined under recursive coinductive
     projections, which can then guard its calls. *)
  guarded_group : bool;
  cutoff : int;
}

(* Guardedness, as Agda checks it. A clause that defines a value by
   copatterns under k recursive projections of coinductive records, such as
   [tl (repeat a) = repeat a], may make a call that is eliminated by fewer
   such projections: the difference is how far the call is guarded. Agda
   adds it to every call matrix as one more parameter, compared only with
   itself, and counts it as evidence of termination only under
   --guardedness. A call in an argument of a function or a variable is not
   guarded at all. *)

let rec mentioned found = function
  | Term.Def id -> id :: found
  | Term.Var _ | Term.Con _ | Term.Meta _ | Term.Lit _
  | Term.Sort
      ( Term.Omega _ | Term.Strict_omega _ | Term.Proposition_omega _
      | Term.Interval_universe | Term.Level_universe | Term.Size_universe ) ->
      found
  | Term.Lam (_, body)
  | Term.Proj (body, _, _)
  | Term.Sort (Term.Universe body | Term.Proposition body | Term.Strict body) ->
      mentioned found body
  | Term.Pi (_, domain, body) -> mentioned (mentioned found domain) body
  | Term.App (fn, argument) -> mentioned (mentioned found fn) argument

(* Whether a field is a recursive projection of a coinductive record, which
   is what guards a call. [♭] always is. *)
let coinductive_projection e record field =
  Session.Ids.mem e.Session.session.coinductive record
  && (Session.builtin e "INFINITY" = Some record
     ||
     match Session.datatype_of e record with
     | Some info when field >= 0 && field < Array.length info.Term.projections
       ->
         let projection = info.projections.(field) in
         if Session.Ids.mem e.session.occurrences record then
           Session.Ids.mem e.session.guarding_projections projection
         else
           (* A definition in the record module can be checked before
              positivity closes the group (Agda #2975). Only a direct
              occurrence in the field type witnesses recursion here. *)
           let rec direct count = function
             | Term.Pi (_, _, body) when count > 0 -> direct (count - 1) body
             | term when count = 0 -> List.mem record (mentioned [] term)
             | _ -> false
           in
           direct (info.parameters + 1)
             (Term.global e.core projection).Term.type_
     | _ -> false)

let rec copattern_of = function
  | Term.Bind rest -> copattern_of rest
  | Term.Copattern { record; fields } -> Some (record, fields)
  | Term.Body _ | Term.Bound _ | Term.Split _ | Term.Split_literal _
  | Term.Unreachable ->
      None

(* Whether a type ends in a datatype or a record. Without K, Agda does not
   count the guardedness of a function whose result is not one. *)
let ends_in_data e type_ =
  let rec opens level value =
    Term.tick e.Session.core;
    match Eval.force e.core value with
    | Term.VPi (_, _, closure) ->
        opens (level + 1)
          (Eval.instantiate e.core closure (Term.VRigid (level, [])))
    | Term.VDef (id, _) as value -> (
        match Session.path_type e value with
        | Some (_, family, _, _) ->
            (* Agda's telViewPath also opens interval binders before
               setMasks classifies the final result. *)
            opens (level + 1)
              (Eval.apply e.core family (Term.VRigid (level, [])))
        | None -> Option.is_some (Session.datatype_of e id))
    | _ -> false
  in
  opens 0 type_

(* Calls are compared, and clauses read, without unfolding the functions being
   checked. *)
let withhold (e : Session.state) functions =
  List.iter
    (fun (id, _, (fn : Term.function_), _) ->
      match Session.Ids.find_opt e.session.let_values id with
      | Some Session.Inline_let -> ()
      | Some Session.Pattern_let | None -> fn.tree <- None)
    functions;
  Term.withhold_definitions e.core

let restore functions =
  List.iter
    (fun (_, _, (fn : Term.function_), tree) -> fn.tree <- Some tree)
    functions

let same_component group = Components.same group.components
let is_confirmed group root = Hashtbl.mem group.confirmed root

(* While Agda checks a component, it unfolds only the functions whose
   termination it has confirmed: none of the component, and those of the
   components it calls that passed. *)
let with_confirmed group evaluate =
  List.iter
    (fun (id, _, (fn : Term.function_), tree) ->
      match Hashtbl.find_opt group.components.component id with
      | Some root when is_confirmed group root -> fn.tree <- Some tree
      | _ -> ())
    group.functions;
  Fun.protect ~finally:(fun () -> withhold group.state group.functions) evaluate

(* A clause of [id] is recursive when it mentions a function of its own
   component. *)
let is_recursive group id count term =
  List.exists (same_component group id)
    (Mentions.add_term group.mentions count [] term)

(* Scan before reconstructing branch environments. Metavariables still need
   the regular walk to examine their instantiated terms. *)
let rec has_calls group tree =
  Term.tick group.state.core;
  match tree with
  | Term.Bind rest -> has_calls group rest
  | Term.Bound (term, rest) ->
      Terms.may_call group.functions term || has_calls group rest
  | Term.Split { branches; _ } ->
      Iarray.exists
        (function
          | Some (_, subtree) -> has_calls group subtree | None -> false)
        branches
  | Term.Split_literal { cases; fallback; _ } ->
      Iarray.exists (fun (_, subtree) -> has_calls group subtree) cases
      || has_calls group fallback
  | Term.Body term -> Terms.may_call group.functions term
  | Term.Unreachable | Term.Copattern _ -> false

(* The functions whose clauses define [id]. *)
let rec leaves group id =
  match Hashtbl.find_opt group.copatterns id with
  | None -> if Terms.group_member id group.functions then [ id ] else []
  | Some (_, fields) ->
      Iarray.fold_right
        (fun auxiliary found ->
          if auxiliary = Term.erased then found
          else leaves group auxiliary @ found)
        fields []

(* How many recursive coinductive projections define a function, and the
   function whose type Agda reads for it. *)
let rec guard_depth e parents id =
  match Hashtbl.find_opt parents id with
  | None -> (0, id)
  | Some { definition; record; field } ->
      let count, root = guard_depth e parents definition in
      ( (if coinductive_projection e record field then count + 1 else count),
        root )

(* Agda's guardedness of a call from [caller], the corner of its matrix:
   unknown in an argument of a function or a variable, and otherwise the
   number of recursive coinductive projections that define [caller] less the
   [projections] that eliminate the call. agx counts them in guarded groups
   only, where the corner can be evidence of termination. *)
let corner group ~guarded caller projections =
  if not guarded then SizeChange.unknown
  else if not group.guarded_group then SizeChange.decrease ~usable:true 0
  else
    let e = group.state in
    let count, root = guard_depth e group.parents caller in
    if
      Options.without_k e.options
      (* The copattern planner has checked the record after all interval
         patterns. Its declared type can still end in PathP. *)
      && (not (Hashtbl.mem group.copatterns root))
      && not (ends_in_data e (Term.global e.core root).Term.type_value)
    then SizeChange.unknown
    else SizeChange.decr ~cutoff:group.cutoff ~usable:true (count - projections)

let copattern_definitions (e : Session.state) functions =
  let copatterns = Hashtbl.create 4 in
  List.iter
    (fun (id, _, _, tree) ->
      match copattern_of tree with
      | Some found -> Hashtbl.replace copatterns id found
      | None ->
          (* An eta record's fields are defined by the same functions, though
             the definition is the constructor applied to them. *)
          Option.iter
            (fun (record, fields) ->
              let fields =
                Iarray.init (Array.length fields) (Array.get fields)
              in
              Hashtbl.replace copatterns id (record, fields))
            (Session.Ids.find_opt e.session.copattern_fields id))
    functions;
  copatterns

let field_parents copatterns =
  let parents = Hashtbl.create 4 in
  Hashtbl.iter
    (fun definition (record, fields) ->
      Iarray.iteri
        (fun field auxiliary ->
          if auxiliary <> Term.erased then
            Hashtbl.replace parents auxiliary { definition; record; field })
        fields)
    copatterns;
  parents

(* Withhold the case trees of [members], pairs of a function and its token,
   and find how they call one another. [restore] gives the trees back. *)
let create (e : Session.state) members =
  let functions =
    List.filter_map
      (fun (id, token) ->
        match (Term.global e.core id).Term.definition with
        | Term.Function ({ Term.tree = Some tree; _ } as fn) ->
            Some (id, token, fn, tree)
        | _ -> None)
      members
  in
  withhold e functions;
  let mentions = Mentions.create e functions in
  let components =
    try
      Components.find e.core
        (List.map
           (fun (id, _, _, tree) -> (id, Mentions.of_function mentions id tree))
           functions)
    with error ->
      restore functions;
      raise error
  in
  let copatterns = copattern_definitions e functions in
  let parents = field_parents copatterns in
  {
    state = e;
    functions;
    mentions;
    components;
    confirmed = Hashtbl.create 8;
    copatterns;
    parents;
    guarded_group =
      Options.guardedness e.options
      && List.exists
           (fun (id, _, _, _) -> fst (guard_depth e parents id) > 0)
           functions;
    cutoff = Options.termination_depth e.options - 1;
  }
