(* The definitions that display forms relate. *)

let require = Display_reader.require

let find scope name =
  match Scope.find scope name with
  | Some { entity = Session.Global { id; _ }; _ } -> Some id
  | _ -> None

let global scope name =
  match find scope name with
  | Some id -> id
  | None -> raise Display_reader.Unsupported

let owner_scope (e : Session.state) owner =
  match Scope.find_module e.scope [ owner ] with
  | Some scope when not scope.ambiguous -> scope
  | _ -> raise Display_reader.Unsupported

let is_original (e : Session.state) id = Session.copied_from e.session id < 0

let has_clauses (e : Session.state) id =
  match (Term.global e.core id).definition with
  | Term.Function { tree = Some _; _ } -> true
  | _ -> false

(* Whether [id] is the field [name] that the record [owner] declares. *)
let is_field_of_owner (e : Session.state) id ~owner ~name =
  match Session.Ids.find_opt e.session.fields id with
  | Some (record, _) ->
      record = global e.scope owner
      && String.equal (Term.global e.core id).name
           ((Term.global e.core record).name ^ "." ^ name)
  | None -> false

let require_variables (e : Session.state) variables =
  let is_free name =
    (not (String.contains name '_'))
    && Scope.find e.scope name = None
    && Scope.notations e.scope name = []
  in
  require
    (List.length (List.sort_uniq String.compare variables)
    = List.length variables);
  require (List.for_all is_free variables)

(* Resolve a right-hand side with the notations of source terms. *)
let resolve (e : Session.state) names =
  let item name =
    match Scope.notations e.scope name with
    | [] -> Mixfix.Atom name
    | parts ->
        require (Scope.find e.scope name = None);
        Mixfix.Part (name, name, parts)
  in
  try Mixfix.resolve (Array.of_list (List.map item names))
  with Mixfix.Resource_exhausted -> raise (Term.Resource_exhausted Term.Steps)

let leaves names = List.map (fun name -> Mixfix.Leaf name) names

(* Agda's addDisplayForm follows names on the right only. A checked
   form here has one such global. Follow all earlier alternatives for
   it, including forms from imports, before publishing a new edge.
   Return whether the form keeps the displays acyclic. *)
let add (e : Session.state) source target =
  let graph = e.session.display_targets in
  let targets id = Option.value (Session.Ids.find_opt graph id) ~default:[] in
  let tick () = Term.tick e.core in
  let seen = Session.Ids.create 4 in
  let push pending id =
    tick ();
    id :: pending
  in
  let rec reaches_source = function
    | [] -> false
    | id :: pending ->
        tick ();
        id = source
        ||
        if Session.Ids.mem seen id then reaches_source pending
        else (
          Session.Ids.add seen id ();
          reaches_source (List.fold_left push pending (targets id)))
  in
  let previous = targets source in
  let is_target id =
    tick ();
    id = target
  in
  List.exists is_target previous
  || (not (reaches_source [ target ]))
     &&
     (Session.Ids.replace graph source (target :: previous);
      true)

(* The postulate that a definition only applies to its hidden arguments.
   A hidden parameter can become a solved meta application by the time
   the clause is checked. Count hidden arguments without forcing them:
   display forms are syntax, and their arguments are not type checked. *)
let aliased_postulate core type_ tree =
  let rec head count = function
    | Term.App (fn, _) when count > 0 ->
        Term.tick core;
        head (count - 1) fn
    | Term.Def id
      when count = 0 && (Term.global core id).definition = Term.Axiom ->
        Some id
    | _ -> None
  in
  let rec hidden count type_ tree =
    Term.tick core;
    match (type_, tree) with
    | ( Term.Pi ({ visibility = Term.Implicit | Term.Instance; _ }, _, codomain),
        Term.Bind rest ) ->
        hidden (count + 1) codomain rest
    | _, Term.Body body -> head count body
    | _ -> None
  in
  hidden 0 type_ tree

(* A postulate can display through a function, but never through an
   alias of a postulate. Keep that restriction on all application
   targets to exclude indirect cycles through earlier functions. *)
let is_application_target ?owner (e : Session.state) name id =
  let global = Term.global e.core id in
  (* A qualified helper can live in a submodule publicly opened by
     its owner. Require the original definition under that owner and
     its exact short name, keeping the resolved identity for cycles. *)
  let is_owned_by owner =
    (not (String.equal name owner))
    && is_original e id
    && String.starts_with ~prefix:(Session.qualified e owner ^ ".") global.name
    && String.equal (Term.short_name global.name) (Term.short_name name)
  in
  (String.equal global.name (Session.qualified e name)
  || Option.fold ~none:false ~some:is_owned_by owner)
  &&
  match global.definition with
  | Term.Function { tree = Some tree; _ } ->
      aliased_postulate e.core global.type_ tree = None
  | _ -> false
