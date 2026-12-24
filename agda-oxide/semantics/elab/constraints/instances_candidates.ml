(* A family stuck on a variable has a known class. While a signature is
   being generalized, its frozen parameters stand for bound variables.
   Neither a pending inference variable nor a missing definition does. *)
let rigid_blocker e blocker =
  blocker = Term.rigid
  || blocker >= 0
     && Term.meta_frozen e.Session.core blocker
     && List.exists
          (fun (meta, _, _, _) ->
            Term.tick e.core;
            meta = blocker)
          e.session.bound_generalized

let target e type_ =
  match Eval.force e.Session.core type_ with
  | Term.VDef (head, _) -> (
      match Session.datatype_of e head with
      | Some { Term.defined = true; _ } -> Some head
      | _ -> None)
  | Term.VBlocked (head, _, blocker) when rigid_blocker e blocker -> Some head
  | _ -> None

(* An erased local is an instance candidate only in compile-time mode. *)
let usable_erasure e (binder : Term.binder) =
  e.Session.compile_time > 0 || not binder.erased

let scoped_parameter (binder : Term.binder) =
  (binder.visibility = Term.Implicit && not binder.irrelevant)
  || binder.visibility = Term.Instance

let register_scoped ?(irrelevant = false) e ctx token name id prefix =
  let _, type_ = Session.global_reference e ctx id prefix in
  let rec result level type_ =
    Term.tick e.Session.core;
    match Eval.force e.core type_ with
    | Term.VPi (binder, _, closure) when scoped_parameter binder ->
        result (level + 1)
          (Eval.instantiate e.core closure (Term.VRigid (level, [])))
    | type_ -> target e type_
  in
  match result ctx.Context.level type_ with
  | Some head ->
      e.scoped_instances <-
        {
          Session.instance_id = id;
          Session.instance_prefix = prefix;
          Session.instance_name = name;
          Session.instance_head = head;
          Session.instance_irrelevant = irrelevant;
        }
        :: e.scoped_instances
  | None ->
      Session.unsupported e token
        "a local instance without a direct datatype result"

exception Visible of int

(* Candidate identity is its global ID. Resolve scope entries as they are now,
   including names introduced by imports, openings, and aliases. The common
   case is a direct binding, and qualified traversal is charged to the budget.
   A visible candidate comes with the number of context variables its entry
   applies it to: within the parameterized module that declares it, the
   module's parameters, as Agda's [freeVarsToApply] gives them. *)
let rec entity_prefix e id = function
  | Session.Global { id = found; prefix; _ } when found = id -> Some prefix
  | Session.Constructors uses when List.mem id (Session.constructor_ids uses) ->
      Some 0
  | Session.Erased_alias target when e.Session.compile_time > 0 ->
      entity_prefix e id target
  (* An ambiguous name puts each of its meanings in scope. *)
  | Session.Ambiguous entities -> List.find_map (entity_prefix e id) entities
  | _ -> None

let iter_qualified e note =
  let rec visit scope =
    let depth = Term.depth e.Session.core in
    Term.tick e.core;
    Term.enter e.core;
    Scope.fold_names scope () (fun _ entry () ->
        Term.tick e.core;
        note entry.entity);
    Scope.fold_modules scope () (fun _ inner () -> visit inner);
    Term.restore_depth e.core depth
  in
  let depth = Term.depth e.core in
  match visit e.scope with
  | () -> ()
  | exception error ->
      Term.restore_depth e.core depth;
      raise error

(* Resolve qualified aliases in one walk when a class has several
   candidates. Keep the first prefix in scope order for each candidate.
   This table belongs to one search, never to a subsequent opening,
   module application or change of erasure. *)
let qualified_prefixes e candidates =
  let prefixes = Session.Ids.create 16 in
  List.iter
    (fun id ->
      Term.tick e.Session.core;
      Session.Ids.replace prefixes id None)
    candidates;
  let remaining = ref (Session.Ids.length prefixes) in
  let add id prefix =
    match Session.Ids.find_opt prefixes id with
    | Some None ->
        Session.Ids.replace prefixes id (Some prefix);
        decr remaining;
        if !remaining = 0 then raise Exit
    | _ -> ()
  in
  let rec note = function
    | Session.Global { id; prefix; _ } -> add id prefix
    | Session.Constructors uses ->
        List.iter (fun use -> add use.Session.constructor 0) uses
    | Session.Ambiguous entities -> List.iter note entities
    | Session.Erased_alias target when e.compile_time > 0 -> note target
    | _ -> ()
  in
  (try iter_qualified e note with Exit -> ());
  prefixes

let visible_candidates e candidates =
  let hits = ref None in
  fun id ->
    let name = Term.short_name (Term.global e.Session.core id).Term.name in
    let matches = entity_prefix e id in
    match
      Option.bind (Scope.find e.scope name) (fun entry -> matches entry.entity)
    with
    | Some _ as prefix -> prefix
    | None -> (
        match candidates with
        | [] | [ _ ] -> (
            let note entity =
              match matches entity with
              | Some prefix -> raise (Visible prefix)
              | None -> ()
            in
            match iter_qualified e note with
            | () -> None
            | exception Visible prefix -> Some prefix)
        | _ ->
            let prefixes =
              match !hits with
              | Some map -> map
              | None ->
                  let map = qualified_prefixes e candidates in
                  hits := Some map;
                  map
            in
            Session.Ids.find prefixes id)

(* As in Agda 2.8.0, compare candidates with fresh hidden arguments in
   reversible trials. Resolve overlap before searching the winner's
   premises one level deeper. *)
type head = Head_def of int | Head_var of int

type instance_candidate = {
  candidate_term : Term.term;
  candidate_type : Term.value;
  (* A constructor takes its datatype's parameters from its type only. *)
  candidate_parameters : int;
  candidate_global : int option;
  candidate_overlap : Session.overlap option;
}

let overlapping (c : instance_candidate) =
  match c.candidate_overlap with
  | Some (Session.Overlapping | Session.Overlaps | Session.Incoherent _) -> true
  | _ -> false

let overlappable (c : instance_candidate) =
  match c.candidate_overlap with
  | Some (Session.Overlappable | Session.Overlaps | Session.Incoherent _) ->
      true
  | _ -> false

let incoherent (c : instance_candidate) =
  match c.candidate_overlap with
  | Some (Session.Incoherent _) -> true
  | _ -> false

let hidden (binder : Term.binder) = binder.visibility <> Term.Explicit

(* Apply [term] to an argument for each hidden binder of its type. Instance
   binders are returned with their arguments, in order, to be searched for. *)
let instantiate ?tactics e ctx ~fresh candidate =
  let rec go term type_ parameters instances =
    Term.tick e.Session.core;
    match Eval.force e.core type_ with
    | Term.VPi (binder, domain, closure) when hidden binder ->
        let argument =
          if binder.Term.irrelevant then Term.Def Term.erased
          else fresh binder domain
        in
        (match (binder.tactic, tactics) with
        | Some action, Some tasks ->
            tasks := (binder, closure.env, action, argument, domain) :: !tasks
        | _ -> ());
        let term = if parameters > 0 then term else Term.App (term, argument) in
        (* Keep the original flexible head to check inferred premises. *)
        let value = Session.eval e ctx argument in
        let instances =
          if binder.visibility = Term.Instance then
            (binder, domain, value) :: instances
          else instances
        in
        go term
          (Eval.instantiate e.core closure value)
          (parameters - 1) instances
    | result -> (term, result, List.rev instances)
  in
  go candidate.candidate_term candidate.candidate_type
    candidate.candidate_parameters []

let open_family, infer_class_level, function_parameter =
  Instances_levels.(open_family, infer_class_level, function_parameter)

(* The class a type ends in, under its hidden binders. *)
let class_of e start type_ =
  let rec go level type_ =
    Term.tick e.Session.core;
    match Eval.force e.core type_ with
    | Term.VPi (binder, _, closure) when hidden binder ->
        go (level + 1)
          (Eval.instantiate e.core closure (Term.VRigid (level, [])))
    | Term.VDef (head, _) -> Some (Head_def head)
    (* As in Agda's [getOutputTypeName], a function stuck on a bound
       variable is itself the class. *)
    | Term.VBlocked (head, _, blocker) when rigid_blocker e blocker ->
        Some (Head_def head)
    | Term.VRigid (variable, _) when variable < start ->
        Some (Head_var variable)
    | _ -> None
  in
  go start type_

(* The type of a definition of a parameterized module under the first
   [prefix] of its binders: the module's parameters, which Agda's
   [addTypedInstance] keeps in the context rather than in the type. *)
let under_prefix e prefix type_ =
  let rec skip level type_ =
    if level >= prefix then type_
    else
      skip (level + 1)
        (Session.instantiate_pi e type_ (Term.VRigid (level, [])))
  in
  skip 0 type_

(* Registration follows checking the definition. Agda indexes an instance by
   the class its type ends in under hidden binders; one that takes an
   explicit argument, or ends in a variable or a sort, is never a candidate,
   which Agda reports only as a warning. An instance of a parameterized
   module is indexed under the [prefix] parameters, which outside the module
   it takes first. *)
(* The key of instances whose type ends in a function application stuck on
   a variable. Agda's discrimination tree files such a type under a
   wildcard, so the instance is a candidate for every class. *)
let unknown_class = -1

(* Whether a type ends, under its hidden binders, in a function application
   stuck on a variable. *)
let stuck_result e start type_ =
  let rec go level type_ =
    match Eval.force e.Session.core type_ with
    | Term.VPi (binder, _, closure) when hidden binder ->
        go (level + 1)
          (Eval.instantiate e.core closure (Term.VRigid (level, [])))
    | Term.VBlocked (_, _, blocker) -> blocker = Term.rigid
    | _ -> false
  in
  go start type_

let warn_instance e token id prefix type_ =
  (* Agda's [getOutputTypeName]: a visible binder after the hidden ones,
     or a variable or sort as the result. *)
  let rec visible_binder level type_ =
    Term.tick e.Session.core;
    match Eval.force e.core type_ with
    | Term.VPi (binder, _, closure) when hidden binder ->
        visible_binder (level + 1)
          (Eval.instantiate e.core closure (Term.VRigid (level, [])))
    | Term.VPi _ -> true
    | _ -> false
  in
  if visible_binder prefix type_ then
    Session.warn e token InstanceWithExplicitArg
      ("Instance declarations with explicit arguments are never considered by \
        instance search, so making "
      ^ Term.short_name (Term.global e.core id).Term.name
      ^ " into an instance has no effect.")
  else
    Session.warn e token WrongInstanceDeclaration
      "Instances should be of type {Γ} → C, where C evaluates to a postulated \
       name or the name of a data or record type, so `instance' is ignored \
       here."

(* The field type is already open under the record parameters and
   receiver. Only a field with a class can be an instance after the
   record module is applied. *)
let register_projection e token id level type_ =
  match class_of e level type_ with
  | Some (Head_def _) ->
      Session.Ids.replace e.Session.session.instance_projections id ()
  | Some (Head_var _) | None -> warn_instance e token id level type_

let register ?(prefix = 0) ?(copy = false) e token id =
  let definition = Term.global e.Session.core id in
  let type_ = under_prefix e prefix definition.Term.type_value in
  match class_of e prefix type_ with
  | Some (Head_def head) ->
      let registration =
        match e.sections with
        | (section, _) :: _
          when String.equal (Term.short_name definition.name) "_" ->
            Session.Anonymous_instance { prefix; section }
        | _ -> Session.Named_instance
      in
      Session.register_instance e ~copy id registration;
      let head = if stuck_result e prefix type_ then unknown_class else head in
      Session.happened e (Interface.Instance { head; candidate = id })
  | (Some (Head_var _) | None) when copy -> ()
  | Some (Head_var _) | None -> warn_instance e token id prefix type_

let is_instance e id =
  Session.Ids.mem e.Session.session.instance_registrations id
  || List.exists
       (fun scoped -> scoped.Session.instance_id = id)
       e.scoped_instances

(* Agda's [applySection] copies instances and instance projections
   under the [prefix] variables of the application. *)
let register_copy e token ~prefix ~member ~copy ~partial =
  let instances = e.Session.session.instance_registrations in
  let projections = e.session.instance_projections in
  let origin = Session.Ids.find_opt instances member in
  let projection = Session.Ids.mem projections member in
  if Option.is_some origin || projection then (
    register ~prefix ~copy:true e token copy;
    (* A copy that still takes the record is no candidate yet. Opening the
       copied record module at a record makes it one. *)
    if projection && not (Session.Ids.mem instances copy) then
      Session.Ids.replace projections copy ();
    (* Keep the declaration under unapplied module parameters. Only
       [register] indexes a candidate once its result has a class. *)
    if
      partial
      && origin = Some Session.Named_instance
      && not (Session.Ids.mem instances copy)
    then Session.register_instance e ~copy:true copy Session.Named_instance;
    (* The copy inherits the instance's overlap pragma. *)
    Option.iter
      (Session.Ids.replace e.session.overlap copy)
      (Session.Ids.find_opt e.session.overlap member))

let projected e spine =
  List.exists
    (fun elim ->
      Term.tick e.Session.core;
      match elim with Term.EProj _ -> true | Term.EApp _ -> false)
    spine

(* Candidate collection examines fields of eta pairs as well as bare
   locals. A pair's second domain can use an instance projection that is
   still pending under an enclosing application. Open the family with a
   fresh rigid only to recognize that earlier receiver. *)
let resolve_earlier ~resolve (e : Session.state) goal =
  let meta = Metas.instance_meta goal in
  let direct solved value =
    Term.tick e.core;
    match value with
    | Term.VFlex (prior, elims) when prior < meta && projected e elims ->
        resolve prior || solved
    | _ -> solved
  in
  let earlier solved domain =
    let domain = Eval.force e.core domain in
    match domain with
    | Term.VDef (sigma, [ Term.EApp family; Term.EApp first; _; _ ])
      when Session.builtin e "SIGMA" = Some sigma -> (
        let solved =
          direct solved (Eval.force e.core (Eval.force_operand e.core first))
        in
        match Eval.force e.core (Eval.force_operand e.core family) with
        | Term.VLam (_, closure) ->
            let second =
              Eval.instantiate e.core closure
                (Term.VRigid (goal.instance_ctx.level, []))
            in
            direct solved (Eval.force e.core second)
        | _ -> solved)
    | _ -> direct solved domain
  in
  List.fold_left earlier false (List.rev goal.instance_ctx.types)
