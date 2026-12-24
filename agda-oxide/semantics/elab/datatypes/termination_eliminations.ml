module Group = Termination_group
module Inline = Termination_inline

let group_member = Termination_terms.group_member

(* An elimination of a call: an argument, or the projection of a field of a
   record. *)
type elimination = Apply of Term.term | Project of int * int

(* The implicit arguments of a path's application to a point. *)
type path_type = {
  level : Term.term;
  family : Term.term;
  left : Term.term;
  right : Term.term;
}

(* A call through the function of a field. [paths] are the types of the paths
   that interval arguments eliminate, and [rest] eliminates the field. *)
type field_call = {
  callee : int;
  arguments : Term.term list;
  paths : path_type list;
  rest : elimination list;
}

(* A reflected dictionary of [arity] arguments that packs one function for
   each field, where a field has one. *)
type dictionary = { record : int; arity : int; workers : int option array }

type t = {
  state : Session.state;
  group : Group.t;
  dictionaries : (int * dictionary) list;
  (* Whether each projection asked for so far guards a call. *)
  guarding : (int * int, bool) Hashtbl.t;
}

(* Whether the terms are exactly the last [arity] variables in order. *)
let rec forwards arity = function
  | [] -> arity = 0
  | Term.Var index :: rest when index = arity - 1 -> forwards index rest
  | _ -> false

(* A reflected dictionary can be a single constructor wrapping a worker.
   Only redirect its projection if the worker takes the exact same prefix
   of variables. Other uses still call the dictionary itself. *)
let dictionary (e : Session.state) (group : Group.t) id tree =
  let core = e.core in
  let worker arity field =
    Term.tick core;
    match Term.spine_view [] (Unify.instantiate_solved core arity field) with
    | Term.Def target, arguments
      when target <> id && forwards arity arguments
           && Group.same_component group target id ->
        Some target
    | _ -> None
  in
  let rec read arity = function
    | Term.Bind tree ->
        Term.tick core;
        read (arity + 1) tree
    | Term.Body term -> (
        match Term.spine_view [] term with
        | Term.Con constructor, (_ :: _ as fields) ->
            let info = Term.constructor_info core constructor in
            let record = info.Term.datatype in
            if
              info.fields <> List.length fields
              || Session.Ids.mem e.session.coinductive record
              || not (Term.datatype_info core record).Term.record
            then None
            else
              let workers = Array.of_list (List.map (worker arity) fields) in
              Some { record; arity; workers }
        | _ -> None)
    | _ -> None
  in
  read 0 tree

let reflected_dictionaries (e : Session.state) (group : Group.t) =
  let registrations = e.session.instance_registrations in
  match group.functions with
  | _ :: _ :: _
    when (not group.guarded_group) && Session.Ids.length registrations > 0 ->
      List.filter_map
        (fun (id, _, _, tree) ->
          match Session.Ids.find_opt registrations id with
          | Some Session.Reflected_instance ->
              Option.map (fun found -> (id, found)) (dictionary e group id tree)
          | _ -> None)
        group.functions
  | _ -> []

let create state group =
  {
    state;
    group;
    dictionaries = reflected_dictionaries state group;
    guarding = Hashtbl.create 4;
  }

let is_guarding t record field =
  match Hashtbl.find_opt t.guarding (record, field) with
  | Some answer -> answer
  | None ->
      let answer = Group.coinductive_projection t.state record field in
      Hashtbl.replace t.guarding (record, field) answer;
      answer

let applied_arguments eliminations =
  List.filter_map
    (function Apply argument -> Some argument | Project _ -> None)
    eliminations

let is_application = function Apply _ -> true | Project _ -> false

(* What opening a record module makes of a field projects too, as
   [_==_ {{r}}] after [open Eq {{...}}] is Agda's [r .==]. A copy given a
   variable for the value no longer takes it. Answers the field with its
   record, and the position of the value. *)
let projected_field (e : Session.state) projection =
  if Session.Ids.mem e.session.bound_copies projection then None
  else
    match Session.projection_site e projection with
    | None -> None
    | Some (origin, position) ->
        Option.map
          (fun field -> (field, position))
          (Session.Ids.find_opt e.session.fields origin)

(* Whether a term only projects one of [count] bound variables. *)
let rec projects_variable e count term =
  Term.tick e.Session.core;
  match term with
  | Term.Var index -> index < count
  | Term.Proj (receiver, _, _) -> projects_variable e count receiver
  | Term.App _ -> (
      match Term.spine_view [] term with
      | Term.Def projection, arguments -> (
          match projected_field e projection with
          | Some (_, position)
            when List.compare_length_with arguments (position + 1) = 0 ->
              projects_variable e count (List.nth arguments position)
          | _ -> false)
      | _ -> false)
  | _ -> false

(* [module din = Din din] in a record [W] copies the fields of [Din] over a
   value of [W]. Agda opens such a copy before it reads the calls in a term,
   so [w .din.α n] projects [w] twice. Answers the application of the
   copy's body. *)
let opened_copy (e : Session.state) id arguments =
  if id < 0 || Session.copied_from e.session id < 0 then None
  else
    match Term.global e.core id with
    | {
     Term.definition = Term.Function { tree = Some tree; builtin = None; _ };
     sealed = false;
     _;
    } -> (
        match Inline.inline_body 0 tree with
        | Some (count, ((Term.Proj _ | Term.App _) as body))
          when count > 0
               && List.compare_length_with arguments count >= 0
               && projects_variable e count body ->
            let given = Array.of_list (Context.take count arguments) in
            Some
              (List.fold_left
                 (fun fn argument -> Term.App (fn, argument))
                 (Inline.substitute count given body)
                 (Context.drop count arguments))
        | _ -> None)
    | _ -> None

(* The head of a term and its eliminations in order. A projection is an
   elimination of its record whether it is written as a projection or as the
   application of the projection function. *)
let rec view (e : Session.state) term =
  let head, arguments = Term.spine_view [] term in
  let apply = List.map (fun argument -> Apply argument) in
  match head with
  | Term.Proj (receiver, field, projection) ->
      let record =
        match Session.Ids.find_opt e.session.fields projection with
        | Some (record, _) -> record
        | None -> -1
      in
      let head, eliminations = view e receiver in
      (head, eliminations @ (Project (record, field) :: apply arguments))
  | Term.Def projection -> (
      match projected_field e projection with
      | Some ((record, field), position) when List.length arguments > position
        ->
          let head, eliminations = view e (List.nth arguments position) in
          let rest = Context.drop (position + 1) arguments in
          (head, eliminations @ (Project (record, field) :: apply rest))
      | _ -> (
          match opened_copy e projection arguments with
          | Some opened -> view e opened
          | None -> (head, apply arguments)))
  | _ -> (head, apply arguments)

let is_path_apply core id =
  (Term.global core id).Term.definition = Term.Primitive Term.Path_apply

(* See through the applications of paths at the head. An interval pattern
   occupies a column, followed by the arguments of the family. The implicit
   arguments of each application are answered for their own calls, outside the
   guarded position, innermost application first. *)
let through_paths (e : Session.state) head eliminations =
  let rec visit head eliminations paths =
    match (head, eliminations) with
    | ( Term.Def id,
        Apply level
        :: Apply family
        :: Apply left
        :: Apply right
        :: Apply path
        :: Apply point
        :: rest )
      when is_path_apply e.core id ->
        Term.tick e.core;
        let head, prefix = view e path in
        visit head
          (prefix @ (Apply point :: rest))
          ({ level; family; left; right } :: paths)
    | _ -> (head, eliminations, paths)
  in
  visit head eliminations []

(* The function that defines [field] of the record that [callee] builds, when
   it is given [arity] arguments. *)
let field_function t callee ~arity record field =
  match Hashtbl.find_opt t.group.copatterns callee with
  | Some (_, fields)
    when field < Iarray.length fields && Iarray.get fields field <> Term.erased
    ->
      Some (Iarray.get fields field)
  | _ -> (
      match List.assoc_opt callee t.dictionaries with
      | Some dictionary
        when dictionary.record = record && field >= 0
             && field < Array.length dictionary.workers
             && dictionary.arity = arity ->
          dictionary.workers.(field)
      | _ -> None)

(* A projection of a call to a definition by copatterns is a call to the
   function of that field, given the arguments before and after the
   projection, as Agda's clauses for the field eliminate both: the recursive
   [xs == ys] in [_==_ {{eqList}} (x ∷ xs) (y ∷ ys)] calls the field's
   function with [xs] and [ys]. Guarded groups keep counting the projections
   that guard a call. *)
let through_fields t callee eliminations =
  (* [arguments] are those read so far, newest first. *)
  let rec visit callee arguments eliminations =
    match eliminations with
    | [] -> (callee, List.rev arguments, [])
    | Apply argument :: rest -> visit callee (argument :: arguments) rest
    | Project (record, field) :: rest -> (
        let arity = List.length arguments in
        match field_function t callee ~arity record field with
        | Some target -> visit target arguments rest
        | None -> (callee, List.rev arguments, eliminations))
  in
  visit callee [] eliminations

let projected_call t head eliminations =
  let functions = t.group.functions in
  match through_paths t.state head eliminations with
  | Term.Def callee, eliminations, paths when group_member callee functions ->
      let target, arguments, rest = through_fields t callee eliminations in
      if
        (target <> callee || (paths <> [] && rest = []))
        && group_member target functions
      then Some { callee = target; arguments; paths = List.rev paths; rest }
      else None
  | _ -> None

let rec applies_path core = function
  | Term.App (fn, _) -> applies_path core fn
  | Term.Def id -> is_path_apply core id
  | _ -> false

(* How a call that projects is compared: through the function of a field, or
   as any other term. *)
let field_call t term =
  let core = t.state.core in
  if t.group.guarded_group then None
  else
    match term with
    | Term.App _ when core.faces.path >= 0 && applies_path core term ->
        let head, eliminations = view t.state term in
        projected_call t head eliminations
    | (Term.App _ | Term.Proj _)
      when t.dictionaries <> [] || Hashtbl.length t.group.copatterns > 0 ->
        let head, eliminations = view t.state term in
        if List.for_all is_application eliminations then None
        else projected_call t head eliminations
    | _ -> None
