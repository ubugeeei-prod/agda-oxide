(* A family stuck on a variable has a known class. While a signature is
   being generalized, its frozen parameters stand for bound variables.
   Neither a pending inference variable nor a missing definition does. *)
let rigid_blocker e blocker =
  blocker = Core.rigid
  || blocker >= 0
     && Core.meta_frozen e.Session.core blocker
     && List.exists
          (fun (meta, _, _, _) ->
            Core.tick e.core;
            meta = blocker)
          e.session.bound_generalized

let target e type_ =
  match Core.force e.Session.core type_ with
  | Core.VDef (head, _) -> (
      match Session.datatype_of e head with
      | Some { Core.defined = true; _ } -> Some head
      | _ -> None)
  | Core.VBlocked (head, _, blocker) when rigid_blocker e blocker -> Some head
  | _ -> None

(* An erased local is an instance candidate only in compile-time mode. *)
let usable_erasure e (binder : Core.binder) =
  e.Session.compile_time > 0 || not binder.Core.erased

let scoped_parameter (binder : Core.binder) =
  (binder.Core.visibility = Core.Implicit && not binder.irrelevant)
  || binder.visibility = Core.Instance

let register_scoped ?(irrelevant = false) e ctx token name id prefix =
  let _, type_ = Session.global_reference e ctx id prefix in
  let rec result level type_ =
    Core.tick e.Session.core;
    match Core.force e.core type_ with
    | Core.VPi (binder, _, closure) when scoped_parameter binder ->
        result (level + 1)
          (Core.instantiate e.core closure (Core.VRigid (level, [])))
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
    let depth = Core.depth e.Session.core in
    Core.tick e.core;
    Core.enter e.core;
    Scope.fold_names scope () (fun _ entry () ->
        Core.tick e.core;
        note entry.entity);
    Scope.fold_modules scope () (fun _ inner () -> visit inner);
    Core.restore_depth e.core depth
  in
  let depth = Core.depth e.core in
  match visit e.scope with
  | () -> ()
  | exception error ->
      Core.restore_depth e.core depth;
      raise error

(* Resolve qualified aliases in one walk when a class has several
   candidates. Keep the first prefix in scope order for each candidate.
   This table belongs to one search, never to a subsequent opening,
   module application or change of erasure. *)
let qualified_prefixes e candidates =
  let prefixes = Session.Ids.create 16 in
  List.iter
    (fun id ->
      Core.tick e.Session.core;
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
    let name = Core.short_name (Core.global e.Session.core id).Core.name in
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

(* Instance search for a relevant goal, as Agda 2.8.0 does it: the goal is
   [{Γ} → C vs]; each candidate in scope whose type ends in [C] is applied to
   fresh metavariables for its hidden arguments and its result compared with
   [C vs], with every change undone. A definite mismatch discards it. A sole
   survivor is used; several, unless the overlap rules leave one, wait for
   the goal or the candidates to be known better. The instance arguments of
   the chosen candidate are searched for in turn, one level deeper. *)

type head = Head_def of int | Head_var of int

type instance_candidate = {
  candidate_term : Core.term;
  candidate_type : Core.value;
  (* A constructor takes its datatype's parameters from its type only. *)
  candidate_parameters : int;
  candidate_global : int option;
  candidate_overlap : Session.overlap option;
}

type outcome = Found of Core.term | Waiting of string

let hidden (binder : Core.binder) = binder.Core.visibility <> Core.Explicit

(* Apply [term] to an argument for each hidden binder of its type. Instance
   binders are returned with their arguments, in order, to be searched for. *)
let instantiate e ctx ~fresh candidate =
  let rec go term type_ parameters instances =
    Core.tick e.Session.core;
    match Core.force e.core type_ with
    | Core.VPi (binder, domain, closure) when hidden binder ->
        let argument =
          if binder.Core.irrelevant then Core.Def Core.erased
          else fresh binder domain
        in
        let term = if parameters > 0 then term else Core.App (term, argument) in
        let instances =
          if binder.visibility = Core.Instance then
            (binder, domain, argument) :: instances
          else instances
        in
        go term
          (Core.instantiate e.core closure (Session.eval e ctx argument))
          (parameters - 1) instances
    | result -> (term, result, List.rev instances)
  in
  go candidate.candidate_term candidate.candidate_type
    candidate.candidate_parameters []

(* The class a type ends in, under its hidden binders. *)
let class_of e start type_ =
  let rec go level type_ =
    Core.tick e.Session.core;
    match Core.force e.core type_ with
    | Core.VPi (binder, _, closure) when hidden binder ->
        go (level + 1)
          (Core.instantiate e.core closure (Core.VRigid (level, [])))
    | Core.VDef (head, _) -> Some (Head_def head)
    (* As in Agda's [getOutputTypeName], a function stuck on a bound
       variable is itself the class. *)
    | Core.VBlocked (head, _, blocker) when rigid_blocker e blocker ->
        Some (Head_def head)
    | Core.VRigid (variable, _) when variable < start ->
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
        (Session.instantiate_pi e type_ (Core.VRigid (level, [])))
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
    match Core.force e.Session.core type_ with
    | Core.VPi (binder, _, closure) when hidden binder ->
        go (level + 1)
          (Core.instantiate e.core closure (Core.VRigid (level, [])))
    | Core.VBlocked (_, _, blocker) -> blocker = Core.rigid
    | _ -> false
  in
  go start type_

let register ?(prefix = 0) ?(copy = false) e token id =
  let type_ =
    under_prefix e prefix (Core.global e.Session.core id).Core.type_value
  in
  match class_of e prefix type_ with
  | Some (Head_def head) ->
      Session.Ids.replace e.session.instance_prefixes id prefix;
      let head = if stuck_result e prefix type_ then unknown_class else head in
      Session.happened e (Interface.Instance { head; candidate = id })
  | (Some (Head_var _) | None) when copy -> ()
  | Some (Head_var _) | None ->
      (* Agda's [getOutputTypeName]: a visible binder after the hidden ones,
         or a variable or sort as the result. *)
      let rec visible_binder level type_ =
        match Core.force e.core type_ with
        | Core.VPi (binder, _, closure) when hidden binder ->
            visible_binder (level + 1)
              (Core.instantiate e.core closure (Core.VRigid (level, [])))
        | Core.VPi _ -> true
        | _ -> false
      in
      if visible_binder prefix type_ then
        Session.warn e token InstanceWithExplicitArg
          ("Instance declarations with explicit arguments are never considered \
            by instance search, so making "
          ^ Core.short_name (Core.global e.core id).Core.name
          ^ " into an instance has no effect.")
      else
        Session.warn e token WrongInstanceDeclaration
          "Instances should be of type {Γ} → C, where C evaluates to a \
           postulated name or the name of a data or record type, so `instance' \
           is ignored here."

let is_instance e id =
  Session.Ids.mem e.Session.session.instance_prefixes id
  || List.exists
       (fun scoped -> scoped.Session.instance_id = id)
       e.scoped_instances

(* Agda's [applySection] makes the copy of an instance an instance, and so
   the copy of the projection of a field declared [field instance]. The
   copy takes the context of the application, [prefix] variables, first. *)
let register_copy e token ~prefix ~member ~copy =
  if
    Session.Ids.mem e.Session.session.instance_prefixes member
    || Session.Ids.mem e.session.instance_projections member
  then (
    register ~prefix ~copy:true e token copy;
    (* Overlap pragmas belong to the instance even after its module
       arguments have been supplied. *)
    Option.iter
      (Session.Ids.replace e.session.overlap copy)
      (Session.Ids.find_opt e.session.overlap member))

let raw_meta e ctx _ _ = Context.fresh_meta e.Session.core ctx

(* An instance argument is solved by search, never by eta expansion, so it is
   no obligation of the ordinary kind. *)
let argument_meta e ctx token (binder : Core.binder) domain =
  if binder.Core.visibility = Core.Instance then
    Context.fresh_meta e.Session.core ctx
  else Metas.typed_meta e ctx token domain

(* Whether a metavariable of [term] satisfies [p]. *)
let rec exists_meta p = function
  | Core.Meta meta -> p meta
  | Core.Var _ | Core.Def _ | Core.Con _ | Core.Lit _
  | Core.Sort
      ( Core.Omega _ | Core.Strict_omega _ | Core.Proposition_omega _
      | Core.Interval_universe | Core.Level_universe | Core.Size_universe ) ->
      false
  | Core.Lam (_, body) -> exists_meta p body
  | Core.Pi (_, domain, body) -> exists_meta p domain || exists_meta p body
  | Core.App (fn, argument) -> exists_meta p fn || exists_meta p argument
  | Core.Proj (record, _, _) -> exists_meta p record
  | Core.Sort (Core.Universe level | Core.Proposition level | Core.Strict level)
    ->
      exists_meta p level

let mentions_fresh first term = exists_meta (fun meta -> meta >= first) term

(* The postponed equations, each with the metavariables it waits on. *)
let blockers e =
  List.map
    (fun (equation : Core.postponed) ->
      Core.tick e.Session.core;
      let found = ref [] in
      let note meta =
        if not (List.mem meta !found) then found := meta :: !found;
        false
      in
      let side value =
        ignore (exists_meta note (Core.quote e.core equation.Core.level value))
      in
      side equation.left;
      side equation.right;
      (equation, !found))
    (Core.postponed e.core)

(* A constant instance such as [fn {{p}} {{q}} = trust] has no
   dependencies in its witness. Compare that constructor even when the
   premises are pending. Committing the chosen candidate still requires
   every premise. Never reduce through a split or inspect an open field. *)
let constant_witness e term =
  let rec body count = function
    | Core.Body (Core.Con id as witness)
      when count = 0
           && (Core.constructor_info e.Session.core id).Core.fields = 0
           && Core.rewrite_rules_for e.core id = [] ->
        Some witness
    | Core.Bind tree when count > 0 ->
        Core.tick e.core;
        body (count - 1) tree
    | _ -> None
  in
  let rec head count = function
    | Core.App (fn, _) ->
        Core.tick e.core;
        head (count + 1) fn
    | Core.Def id when id >= 0 -> (
        match Core.global e.core id with
        | {
         Core.definition =
           Core.Function { Core.tree = Some tree; Core.builtin = None; _ };
         Core.sealed = false;
         _;
        }
          when Core.rewrite_rules_for e.core id = [] ->
            body count tree
        | _ -> None)
    | _ -> None
  in
  head 0 term

(* A failed candidate or one that only solves its own fresh parameters
   cannot wake an earlier equation. Discover dependencies only on the first
   assignment to an older meta, after rolling back to the original state.
   Keep eager readback when forcing can record operands or apply rewrites. *)
exception Need_blockers

let pending_blockers e =
  if Core.postponed e.Session.core = [] then ref (Some [])
  else if e.core.operand_capture <> None || Core.rewriting_active e.core then
    ref (Some (blockers e))
  else ref None

(* Compare a candidate with the goal, undoing every change. A candidate that
   fits also returns the solution it would give, unless that still mentions a
   metavariable the comparison made. *)
let check ?(arguments = fun _ -> ()) ?blocked e ctx candidate goal =
  let blocked = match blocked with Some b -> b | None -> pending_blockers e in
  let first = Core.meta_count e.Session.core in
  let solution = ref None in
  let attempt () =
    Core.trial ~commit:false e.core (fun () ->
        let term, result, instances =
          instantiate e ctx ~fresh:(raw_meta e ctx) candidate
        in
        Core.equate e.core ctx.Context.level result goal;
        (* As upstream's [checkCandidateForMeta], an equation postponed
           before the search may now fail and rule the candidate out. Only
           an equation that waited on a metavariable the comparison solved
           is woken: another one may still be decided otherwise later. *)
        (match !blocked with
        | Some [] -> ()
        | Some blocked ->
            let awake equation =
              match List.assq_opt equation blocked with
              | Some metas -> List.exists (Core.meta_solved e.core) metas
              | None -> false
            in
            Core.wake ~awake e.core
        | None ->
            let older (id, _) =
              Core.tick e.core;
              id < first
            in
            if List.exists older (Option.get e.core.solution_trail) then
              raise Need_blockers);
        arguments instances;
        (* Inspect the applied candidate before normalizing. A record
           body can hide a fresh dependency under a field. Only a direct
           constant constructor supplies a witness in that case. *)
        let rec open_meta meta =
          meta >= first
          && exists_meta
               (fun inner -> inner = meta || open_meta inner)
               (Core.quote e.core ctx.level
                  (Session.eval e ctx (Core.Meta meta)))
        in
        if not (exists_meta open_meta term) then
          solution :=
            Some (Core.quote e.core ctx.level (Session.eval e ctx term))
        else solution := constant_witness e term)
  in
  let trial =
    try attempt ()
    with Need_blockers ->
      blocked := Some (blockers e);
      attempt ()
  in
  (trial, !solution)

let fits e ctx candidate goal = fst (check e ctx candidate goal)

(* [specific] is strictly more specific than [general] when, with the hidden
   variables of [specific] fixed, [general] can be instantiated to it. *)
let specialises e ctx specific general =
  let rec peel ctx type_ =
    Core.tick e.Session.core;
    match Core.force e.core type_ with
    | Core.VPi (binder, domain, closure) when hidden binder ->
        peel
          (Session.bind e ctx binder.Core.name binder domain)
          (Core.instantiate e.core closure
             (Core.VRigid (ctx.Context.level, [])))
    | type_ -> (ctx, type_)
  in
  let inner, target = peel ctx specific.candidate_type in
  fits e inner general target <> Core.Different

let overlapping c =
  match c.candidate_overlap with
  | Some (Session.Overlapping | Session.Overlaps | Session.Incoherent) -> true
  | _ -> false

let overlappable c =
  match c.candidate_overlap with
  | Some (Session.Overlappable | Session.Overlaps | Session.Incoherent) -> true
  | _ -> false

let incoherent c = c.candidate_overlap = Some Session.Incoherent

let overlaps e ctx newer older =
  (overlapping newer || overlappable older)
  && specialises e ctx newer older
  && not (specialises e ctx older newer)

(* The insertion of Agda's [resolveInstanceOverlap] for any overlap
   relation: drop every candidate that a strictly more specific one
   overlaps, keeping overlapping candidates that lost as guards against
   later ones. [OverlapInsertion.resolve] in instances.agda transcribes it,
   and instances_test.ml compares the two on every small relation. *)
let insert_overlapping ~overlaps ~overlapping ~tick candidates =
  let rec insert_new (survivors, guards) newer = function
    | [] -> ([ newer ], guards)
    | older :: olds as old_items ->
        if overlaps newer older then
          let items, guards = insert_new (survivors, guards) newer olds in
          if (not (overlapping newer)) && overlapping older then (items, guards)
          else (items, older :: guards)
        else if overlaps older newer then
          if overlapping older || not (overlapping newer) then
            (old_items, guards)
          else
            ( List.filter (fun item -> not (overlaps newer item)) old_items,
              newer :: guards )
        else
          let items, guards = insert_new (survivors, guards) newer olds in
          (older :: items, guards)
  in
  let insert newer (survivors, guards) =
    tick ();
    if List.exists (fun guard -> overlaps guard newer) guards then
      (survivors, guards)
    else insert_new (survivors, guards) newer survivors
  in
  fst (List.fold_right insert candidates ([], []))

(* Agda's [resolveInstanceOverlap]. Incoherent candidates sink below the
   coherent survivors. *)
let resolve_overlap e ctx ~settled candidates =
  match candidates with
  | first :: _ when List.for_all incoherent candidates -> [ first ]
  | first :: _
    when List.for_all
           (fun c -> c.candidate_overlap = Some Session.Field_overlap)
           candidates ->
      [ first ]
  | _
    when List.for_all (fun c -> c.candidate_overlap = None) candidates
         || not settled ->
      candidates
  | _ ->
      let survivors =
        insert_overlapping ~overlaps:(overlaps e ctx) ~overlapping
          ~tick:(fun () -> Core.tick e.Session.core)
          candidates
      in
      let global c = c.candidate_global <> None in
      let sunk, coherent = List.partition incoherent survivors in
      if List.for_all global sunk then
        match coherent with [ c ] -> [ c ] | _ -> coherent @ sunk
      else survivors

let relevant_candidate e ~relevant irrelevant =
  (not irrelevant) || (not relevant) || e.Session.erasing > 0

let collect e ctx ~relevant head =
  let found = ref [] in
  let add c = found := c :: !found in
  let waiting = ref false in
  (* A generalizable variable being bound is frozen and stands for a bound
     variable, whose type is known. *)
  let bound meta =
    e.Session.session.bound_generalized <> [] && Core.meta_frozen e.core meta
  in
  let matches type_ =
    match class_of e ctx.Context.level type_ with
    | Some other -> other = head
    | None -> (
        match Core.force e.core type_ with
        | Core.VFlex (meta, _) when bound meta -> false
        | Core.VFlex _ | Core.VBlocked _ ->
            waiting := true;
            false
        | _ -> false)
  in
  let local term type_ =
    {
      candidate_term = term;
      candidate_type = type_;
      candidate_parameters = 0;
      candidate_global = None;
      candidate_overlap = None;
    }
  in
  (* The instance fields of a variable of an eta record type are candidates
     too, also those of its record fields, as in Agda's [instanceFields]. A
     variable whose type is not known yet may still have some. *)
  let rec fields depth term type_ irrelevant =
    Core.tick e.core;
    match Core.force e.core type_ with
    | Core.VFlex (meta, _) when bound meta -> ()
    | Core.VFlex _ -> waiting := true
    | Core.VDef (record, spine) when depth < 16 -> (
        match Session.datatype_of e record with
        | Some
            ({ Core.record = true; Core.eta = true; Core.defined = true; _ } as
             info)
          when Array.length info.Core.constructors = 1 ->
            let constructor = Core.global e.core info.constructors.(0) in
            let parameters =
              Context.take info.parameters (Session.arguments_of_spine e spine)
            in
            let rec walk index type_ =
              Core.tick e.core;
              match Core.force e.core type_ with
              | Core.VPi (binder, domain, closure)
                when index < Array.length info.projections ->
                  let field =
                    Core.Proj (term, index, info.projections.(index))
                  in
                  let irrelevant = irrelevant || binder.Core.irrelevant in
                  if
                    binder.visibility = Core.Instance
                    && relevant_candidate e ~relevant irrelevant
                    && matches domain
                  then
                    add
                      {
                        (local field domain) with
                        candidate_overlap =
                          Session.Ids.find_opt e.session.overlap
                            info.projections.(index);
                      };
                  fields (depth + 1) field domain irrelevant;
                  walk (index + 1)
                    (Core.instantiate e.core closure (Session.eval e ctx field))
              | _ -> ()
            in
            walk 0
              (List.fold_left (Session.instantiate_pi e)
                 constructor.Core.type_value parameters)
        | _ -> ())
    | _ -> ()
  in
  let rec locals index binders types env bound =
    match (binders, types, env, bound) with
    | ( (binder : Core.binder) :: binders,
        type_ :: types,
        value :: env,
        b :: bound ) ->
        let value = Core.force_operand e.Session.core value in
        Core.tick e.core;
        (* The domain of a non-dependent function type is no variable of
           the codomain's context in Agda: its slot is inaccessible. *)
        let arrow =
          (not b)
          &&
          match value with
          | Core.VRigid (level, []) -> level = ctx.level - 1 - index
          | _ -> false
        in
        if
          (not arrow)
          && binder.Core.visibility = Core.Instance
          && relevant_candidate e ~relevant binder.irrelevant
          && usable_erasure e binder && matches type_
        then add (local (Core.Var index) type_);
        (* Only variables: a let binding is no context variable in Agda. *)
        (match value with
        | Core.VRigid (level, [])
          when level = ctx.level - 1 - index
               && usable_erasure e binder && not arrow ->
            fields 0 (Core.Var index) type_ binder.irrelevant
        | _ -> ());
        locals (index + 1) binders types env bound
    | _ -> ()
  in
  locals 0 ctx.binders ctx.types ctx.env ctx.bound;
  List.iter
    (fun (meta, level, type_, binder) ->
      if level <= ctx.level && usable_erasure e binder then
        let rec applied slot term =
          if slot = level then term
          else
            applied (slot + 1)
              (Core.App (term, Core.Var (ctx.level - 1 - slot)))
        in
        (* While generalizing the signature, only instance fields are
           candidates. Instance hiding takes effect in the bound context
           of the definition. *)
        fields 0 (applied 0 (Core.Meta meta)) type_ binder.Core.irrelevant)
    e.session.bound_generalized;
  List.iter
    (fun scoped ->
      Core.tick e.core;
      if
        scoped.Session.instance_prefix <= ctx.level
        && relevant_candidate e ~relevant scoped.instance_irrelevant
        &&
        match scoped.instance_name with
        | None -> true
        | Some name -> (
            match Scope.find e.scope name with
            | Some { entity = Session.Global { id; _ }; _ } ->
                id = scoped.instance_id
            | _ -> false)
      then
        let term, type_ =
          Session.global_reference e ctx scoped.instance_id
            scoped.instance_prefix
        in
        if matches type_ then
          add
            {
              candidate_term = term;
              candidate_type = type_;
              candidate_parameters = 0;
              candidate_global = None;
              candidate_overlap = None;
            })
    e.scoped_instances;
  (match head with
  | Head_def head ->
      let candidates =
        match Interface.candidates e.session.view unknown_class with
        | [] -> List.rev (Interface.candidates e.session.view head)
        | unknown ->
            (* In the order of declaration, as Agda lists them. *)
            List.sort_uniq Int.compare
              (Interface.candidates e.session.view head @ unknown)
      in
      let qualified = visible_candidates e candidates in
      List.iter
        (fun id ->
          Core.tick e.core;
          let name = (Core.global e.core id).Core.name in
          let prefix =
            (* An anonymous instance is in scope only in its own module, as
               in Agda, under either option. *)
            if String.equal (Core.short_name name) "_" then
              if String.equal name (Session.qualified e "_") then
                Some
                  (Option.value ~default:0
                     (Session.Ids.find_opt e.session.instance_prefixes id))
              else None
            else if Options.qualified_instances e.options then qualified id
            else
              Option.bind
                (Scope.find e.scope (Core.short_name name))
                (fun (entry : Session.entity Scope.entry) ->
                  entity_prefix e id entry.entity)
          in
          match prefix with
          | None -> ()
          (* An irrelevant definition serves only an irrelevant goal, as
             Agda ignores [instance .a : A] for a relevant one. *)
          | Some _
            when not
                   (relevant_candidate e ~relevant
                      (Session.Ids.mem e.session.irrelevant id)) ->
              ()
          | Some prefix ->
              (* A constructor's term omits its datatype's parameters. *)
              let term, type_, parameters =
                match (Core.global e.core id).Core.definition with
                | Core.Constructor { Core.parameters; _ } ->
                    ( Core.Con id,
                      (Core.global e.core id).Core.type_value,
                      parameters )
                | _ ->
                    let term, type_ =
                      Session.global_reference e ctx id prefix
                    in
                    (term, type_, 0)
              in
              add
                {
                  candidate_term = term;
                  candidate_type = type_;
                  candidate_parameters = parameters;
                  candidate_global = Some id;
                  candidate_overlap = Session.Ids.find_opt e.session.overlap id;
                })
        candidates
  | Head_var _ -> ());
  if !waiting then None else Some (List.rev !found)

exception Depth_exhausted of string

(* Defer backtracking on an unknown argument to avoid searching recursively
   for a type that has no known head. A constructor fixes the head even if
   some fields are open. Comparing a candidate may determine those fields,
   including through an instance argument of its own. Levels and frozen
   generalizable variables do not block the search. *)
let non_rigid_argument e goal =
  let rec within value =
    Core.tick e.Session.core;
    match Core.force e.core value with
    | Core.VFlex (meta, spine) ->
        (not (Core.meta_frozen e.core meta)) || elims spine
    | Core.VDef (head, spine) ->
        arguments (Core.global e.core head).Core.type_value spine
    | Core.VRigid (_, spine) -> elims spine
    | Core.VCon _ -> false
    | _ -> false
  and elims spine =
    List.exists
      (function
        | Core.EApp value ->
            let value = Core.force_operand e.Session.core value in
            within value
        | Core.EProj _ -> false)
      spine
  and arguments type_ spine =
    match (spine, Core.force e.core type_) with
    | Core.EApp value :: rest, Core.VPi (_, domain, closure) ->
        let value = Core.force_operand e.Session.core value in
        let level =
          match Core.force e.core domain with
          | Core.VDef (id, []) -> id = Core.level_type
          | _ -> false
        in
        ((not level) && within value)
        || arguments (Core.instantiate e.core closure value) rest
    | _ -> elims spine
  in
  within goal

(* A candidate as Agda lists it among those left. *)
let candidate_name e ctx candidate =
  Session.show_term e ctx candidate.candidate_term

let rec search ?(bound = false) e ctx token ~depth ~relevant goal =
  Core.tick e.Session.core;
  match Core.force e.core goal with
  | Core.VPi (binder, domain, closure) when hidden binder -> (
      let inner = Session.bind e ctx binder.Core.name binder domain in
      let goal =
        Core.instantiate e.core closure (Core.VRigid (ctx.Context.level, []))
      in
      match search ~bound e inner token ~depth ~relevant goal with
      | Found body -> Found (Core.Lam (binder, body))
      | waiting -> waiting)
  | target -> (
      match class_of e ctx.level target with
      | None -> (
          match target with
          | Core.VFlex _ | Core.VBlocked _ ->
              Waiting
                (Session.show e ctx target ^ " (its type is not yet known)")
          | _ ->
              Session.fail e token
                ("instance search needs a goal whose type is a datatype, \
                  record, postulate, or variable, not "
               ^ Session.show e ctx target))
      | Some _
        when Options.backtracking_instance_search e.options
             && non_rigid_argument e target ->
          Waiting (Session.show e ctx target ^ " (an argument is not yet known)")
      | Some head -> (
          match collect e ctx ~relevant head with
          | None ->
              Waiting
                (Session.show e ctx target
               ^ " (the type of a candidate is not yet known)")
          | Some candidates ->
              choose ~bound e ctx token ~depth ~relevant target candidates))

(* [bound]: the goal's generalizable variables are bound now. They are
   frozen metavariables, so a comparison that waits on one is a mismatch, as
   it is in Agda against the bound variable. *)
and choose ?(bound = false) e ctx token ~depth ~relevant goal candidates =
  (* A candidate can introduce new inference variables of its own. Treat
     a nested goal as bound only once its remaining metas are frozen. *)
  let bound =
    bound
    && (depth = 0
       || not
            (exists_meta
               (fun meta -> not (Core.meta_frozen e.Session.core meta))
               (Core.quote e.core ctx.Context.level goal)))
  in
  if depth + 1 > Options.instance_search_depth e.options then
    raise
      (Depth_exhausted
         (Printf.sprintf "instance search depth exhausted (limit %d) for %s"
            (Options.instance_search_depth e.options)
            (Session.show e ctx goal)));
  (* With --backtracking-instance-search, a candidate is kept only if each of
     its instance arguments has a solution or may still get one. A failed
     search for one is a mismatch; an exhausted depth is not. *)
  let arguments instances =
    List.iter
      (fun ((binder : Core.binder), domain, argument) ->
        match
          Session.erased_position e binder.Core.erased (fun () ->
              search ~bound e ctx token ~depth:(depth + 1)
                ~relevant:(relevant && not binder.irrelevant)
                domain)
        with
        | Found term ->
            if not binder.irrelevant then
              Core.equate e.core ctx.level
                (Session.eval e ctx argument)
                (Session.eval e ctx term)
        | Waiting _ -> ()
        | exception Session.Error _ -> raise Core.Mismatch)
      instances
  in
  let backtracking = Options.backtracking_instance_search e.options in
  let blocked = pending_blockers e in
  let check candidate =
    if not backtracking then check ~blocked e ctx candidate goal
    else
      (* What the searches for arguments record is undone with the trial. *)
      let obligations = e.obligations and instances = e.instance_obligations in
      Fun.protect
        (fun () -> check ~arguments ~blocked e ctx candidate goal)
        ~finally:(fun () ->
          e.obligations <- obligations;
          e.instance_obligations <- instances)
  in
  let solutions = ref [] in
  let checked =
    List.filter_map
      (fun candidate ->
        match check candidate with
        | (Core.Different, _ | Core.Waits, _) when bound -> None
        | Core.Different, _ -> None
        | trial, solution ->
            solutions := (candidate, solution) :: !solutions;
            Some (candidate, trial))
      candidates
  in
  (* The same global reached through two scopes is one candidate. *)
  let rec distinct = function
    | [] -> []
    | ((c, _) as first) :: rest ->
        first
        :: distinct
             (List.filter
                (fun (other, _) ->
                  c.candidate_global = None
                  || other.candidate_global <> c.candidate_global)
                rest)
  in
  let checked = distinct checked in
  let settled = List.for_all (fun (_, trial) -> trial = Core.Fits) checked in
  let survivors = resolve_overlap e ctx ~settled (List.map fst checked) in
  (* Agda's [dropSameCandidates]: candidates after the first that give the
     same solution, or are incoherent, are dropped while they last. *)
  let survivors =
    match survivors with
    | first :: rest when relevant -> (
        match List.assq first !solutions with
        | Some solution ->
            let value = Session.eval e ctx solution in
            let rec drop = function
              | other :: rest
                when incoherent other
                     ||
                     match List.assq other !solutions with
                     | Some other ->
                         Core.convertible e.core ctx.level value
                           (Session.eval e ctx other)
                     | None -> false ->
                  drop rest
              | rest -> rest
            in
            first :: drop rest
        | None -> survivors)
    | _ -> survivors
  in
  match survivors with
  | [] ->
      Session.fail e token
        (Printf.sprintf "No instance of type %s was found in scope."
           (Session.show e ctx goal))
  | candidate :: _ when (not relevant) || List.length survivors = 1 ->
      (* Any candidate serves an irrelevant goal; one that fits outright is
         taken before one whose comparison waits, as on a frozen
         generalizable variable that Agda would already have bound. *)
      let candidate =
        if relevant then candidate
        else
          match
            List.find_opt
              (fun c ->
                List.exists
                  (fun (other, trial) -> other == c && trial = Core.Fits)
                  checked)
              survivors
          with
          | Some fits -> fits
          | None -> candidate
      in
      Found (commit e ctx token ~bound ~depth candidate goal)
  | _ ->
      Waiting
        (Printf.sprintf "%s; candidates %s" (Session.show e ctx goal)
           (String.concat ", " (List.map (candidate_name e ctx) survivors)))

and commit e ctx token ~bound ~depth candidate goal =
  (* Erased declarations still participate in ambiguity resolution. *)
  if
    e.Session.compile_time = 0
    && Session.erased_reference e candidate.candidate_term
  then
    Session.fail e token
      (Printf.sprintf
         "[MetaErasedSolution] Cannot use %s as a run-time instance because it \
          uses an erased definition"
         (candidate_name e ctx candidate));
  Core.set_origin e.core token;
  let term, result, instances =
    instantiate e ctx ~fresh:(argument_meta e ctx token) candidate
  in
  Session.unify e ctx token result goal;
  List.iter
    (fun ((binder : Core.binder), domain, argument) ->
      let meta =
        if binder.Core.irrelevant then Context.fresh_meta e.core ctx
        else argument
      in
      Session.erased_position e binder.erased (fun () ->
          require ~bound e ctx token ~depth:(depth + 1)
            ~relevant:(not binder.irrelevant) (Session.eval e ctx meta) domain))
    instances;
  term

(* Solve the metavariable [meta] of type [goal] by instance search now, or
   record the search to be repeated. *)
and require ?(bound = false) ?(deferred = false) e ctx token ~depth ~relevant
    meta goal =
  let obligation =
    {
      Session.instance_ctx = ctx;
      Session.instance_token = token;
      Session.instance_meta = meta;
      Session.instance_goal = goal;
      (* In an irrelevant position the goal is irrelevant too. *)
      Session.instance_relevant = relevant && e.Session.erasing = 0;
      Session.instance_depth = depth;
      Session.instance_path = e.path;
      Session.instance_tokens = e.tokens;
      Session.instance_scope = e.scope;
      Session.instance_scoped = e.scoped_instances;
      Session.instance_erasing = e.erasing;
      Session.instance_compile_time = e.compile_time;
      Session.instance_reason = "";
      (* A child of a generalized search can run immediately. If it has
         to wait, remember the same treatment of frozen variables. *)
      Session.instance_deferred = deferred || bound;
    }
  in
  if
    deferred || e.instance_postponing > 0
    || not (attempt e ~final:false obligation)
  then e.instance_obligations <- obligation :: e.instance_obligations

and attempt e ~final obligation =
  if
    (not final)
    && ((obligation.Session.instance_deferred && e.Session.generalizing <> None)
       || awaits_generalization e obligation)
  then (
    obligation.instance_reason <- "generalization is not finished";
    false)
  else attempt_now e ~final obligation

(* Agda searches only once the generalizable variables of a signature are
   bound: a goal that mentions one waits, so that no candidate can solve
   it, as [eqNat] would solve [x.A := Nat] for [Eq x.A]. *)
and awaits_generalization e obligation =
  match e.Session.generalizing with
  | None -> false
  | Some { Session.created = []; _ } -> false
  | Some { Session.created; _ } ->
      let ctx = obligation.Session.instance_ctx in
      let generalizable meta =
        List.exists (fun (variable, _, _) -> variable = meta) created
      in
      exists_meta generalizable
        (Core.quote e.core ctx.Context.level obligation.instance_goal)

(* [term] over the variables a metavariable made in [ctx] is applied to,
   the bound slots, with how many there are. A defined slot stands for its
   value, which mentions only earlier slots. *)
and over_bound e ctx term =
  let bound = Array.of_list (List.rev ctx.Context.bound) in
  let position = Array.make (ctx.level + 1) 0 in
  Array.iteri
    (fun level b ->
      position.(level + 1) <- (position.(level) + if b then 1 else 0))
    bound;
  let count = position.(ctx.level) in
  (* [outer] binders stand between the place of [term] and the context. *)
  let rec go outer depth term =
    Core.tick e.Session.core;
    match term with
    | Core.Var index when index < depth -> term
    | Core.Var index ->
        let level = ctx.level - 1 - (index - depth) in
        if bound.(level) then
          Core.Var (outer + depth + count - 1 - position.(level))
        else
          go (outer + depth) 0
            (Core.quote e.core ctx.level
               (Core.force_operand e.Session.core
                  (List.nth ctx.env (index - depth))))
    | Core.Def _ | Core.Con _ | Core.Meta _ | Core.Lit _
    | Core.Sort
        ( Core.Omega _ | Core.Strict_omega _ | Core.Proposition_omega _
        | Core.Interval_universe | Core.Level_universe | Core.Size_universe ) ->
        term
    | Core.Lam (binder, body) -> Core.Lam (binder, go outer (depth + 1) body)
    | Core.Pi (binder, domain, body) ->
        Core.Pi
          ( Core.map_binder_terms (go outer depth) binder,
            go outer depth domain,
            go outer (depth + 1) body )
    | Core.App (fn, argument) ->
        Core.App (go outer depth fn, go outer depth argument)
    | Core.Proj (record, field, projection) ->
        Core.Proj (go outer depth record, field, projection)
    | Core.Sort (Core.Universe level) ->
        Core.Sort (Core.Universe (go outer depth level))
    | Core.Sort (Core.Proposition level) ->
        Core.Sort (Core.Proposition (go outer depth level))
    | Core.Sort (Core.Strict level) ->
        Core.Sort (Core.Strict (go outer depth level))
  in
  (count, go 0 0 term)

and attempt_now e ~final obligation =
  let ctx = obligation.Session.instance_ctx in
  (* A metavariable that unification has solved is still searched for, and
     the solution must be what the search finds, as Agda's [findInstance]
     compares them. That holds for an irrelevant goal too, whose solution
     conversion may have taken from a checked witness; only proofs of a
     proposition are equal regardless. *)
  let unsolved () =
    match
      ( Core.force e.Session.core obligation.instance_meta,
        obligation.instance_meta )
    with
    | Core.VFlex (found, _), Core.VFlex (original, _) -> found = original
    | _ -> false
  in
  match
    search ~bound:obligation.instance_deferred e ctx obligation.instance_token
      ~depth:obligation.instance_depth ~relevant:obligation.instance_relevant
      obligation.instance_goal
  with
  | exception Depth_exhausted message ->
      Session.fail e obligation.instance_token message
  | Found term ->
      let assigned = unsolved () in
      if assigned || not (Session.proposition e ctx obligation.instance_goal)
      then (
        Core.set_origin e.core obligation.instance_token;
        let found = Session.eval e ctx term in
        match
          Core.equate e.core ctx.Context.level obligation.instance_meta found
        with
        | () -> ()
        | exception Core.Mismatch ->
            Session.fail e obligation.instance_token
              (Printf.sprintf "%s != %s of type %s"
                 (Session.show e ctx obligation.instance_meta)
                 (Session.show e ctx found)
                 (Session.show e ctx obligation.instance_goal)));
      (* Keep the term for the termination checker, unless a trial may still
         undo the assignment. *)
      (match obligation.instance_meta with
      | Core.VFlex (meta, _)
        when assigned && Option.is_none e.core.solution_trail ->
          Session.Ids.replace e.session.instance_terms meta
            (over_bound e ctx term)
      | _ -> ());
      true
  | Waiting reason ->
      if final then
        Session.fail e obligation.instance_token
          ("Failed to solve the following constraints: Resolve instance \
            argument of type " ^ reason)
      else (
        obligation.instance_reason <- reason;
        false)

(* Repeat the search where it was asked for, and carry back what it records. *)
let resolve_obligation e ~final obligation =
  let origin =
    {
      e with
      Session.path = obligation.Session.instance_path;
      Session.tokens = obligation.instance_tokens;
      Session.scope = obligation.instance_scope;
      Session.scoped_instances = obligation.instance_scoped;
      Session.erasing = obligation.instance_erasing;
      Session.compile_time = obligation.instance_compile_time;
    }
  in
  let solved = attempt origin ~final obligation in
  e.Session.obligations <- origin.Session.obligations;
  e.instance_obligations <- origin.instance_obligations;
  solved

(* An intermediate result type can compute its next binder from a field
   of an instance, for example an overloaded numeral used as an index.
   Search only for that blocker. Other operands can still constrain the
   remaining goals before the enclosing application finishes. *)
let try_blocker e blocker =
  match
    List.find_opt
      (fun goal ->
        Core.tick e.Session.core;
        Metas.instance_meta goal = blocker)
      e.instance_obligations
  with
  | Some goal when goal.Session.instance_relevant ->
      if resolve_obligation e ~final:false goal then (
        e.instance_obligations <-
          List.filter (( != ) goal) e.instance_obligations;
        `Resolved)
      else `Waiting
  | _ -> `Other

let resolve_blocker e blocker = try_blocker e blocker = `Resolved

(* The metavariable of an irrelevant instance argument, which stands under
   [Core.erased] in the application. Conversion can solve it from a checked
   witness, as Agda's [compareIrrelevant] assigns an irrelevant
   metavariable, and the search then compares what it finds with that
   solution. *)
let irrelevant_evidence e ctx token =
  Core.set_origin e.Session.core token;
  let id = Core.meta_count e.core in
  let meta = Context.fresh_meta e.core ctx in
  Core.mark_irrelevant_goal e.core id;
  meta

(* Inside a signature that is being generalized, an irrelevant goal waits
   until the generalizable variables are bound, as Agda's
   [computeGeneralization] runs under [postponeInstanceConstraints]: until
   then a candidate for [NonZero m] would fit [NonZero ?n] by unifying the
   two variables. *)
let resolve ?meta e ctx token ~irrelevant domain =
  let meta =
    match meta with
    | Some meta -> meta
    | None when irrelevant -> irrelevant_evidence e ctx token
    | None ->
        Core.set_origin e.Session.core token;
        Context.fresh_meta e.core ctx
  in
  Core.set_origin e.core token;
  require e ctx token ~depth:0 ~relevant:(not irrelevant)
    ~deferred:(irrelevant && e.generalizing <> None)
    (Session.eval e ctx meta) domain;
  meta

(* Capture the binder's quantity when creating the obligation. A deferred
   search restores this mode even after the application has been checked. *)
let resolve_binder ?meta e ctx token (binder : Core.binder) domain =
  Session.erased_position e binder.Core.erased (fun () ->
      resolve ?meta e ctx token ~irrelevant:binder.irrelevant domain)

(* Check an application with instance search postponed, then search for the
   instances it asked for, as Agda's [postponeInstanceConstraints] does. *)
let postponing e run =
  e.Session.instance_postponing <- e.Session.instance_postponing + 1;
  let result =
    Fun.protect run ~finally:(fun () ->
        e.instance_postponing <- e.instance_postponing - 1)
  in
  if e.instance_postponing = 0 then
    while Metas.settle_instances e do
      ()
    done;
  result
