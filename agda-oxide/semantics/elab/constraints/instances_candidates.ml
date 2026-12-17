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

(* Instance search for a relevant goal, as Agda 2.8.0 does it: the goal is
   [{Γ} → C vs]; each candidate in scope whose type ends in [C] is applied to
   fresh metavariables for its hidden arguments and its result compared with
   [C vs], with every change undone. A definite mismatch discards it. A sole
   survivor is used; several, unless the overlap rules leave one, wait for
   the goal or the candidates to be known better. The instance arguments of
   the chosen candidate are searched for in turn, one level deeper. *)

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
  | Some (Session.Overlapping | Session.Overlaps | Session.Incoherent) -> true
  | _ -> false

let overlappable (c : instance_candidate) =
  match c.candidate_overlap with
  | Some (Session.Overlappable | Session.Overlaps | Session.Incoherent) -> true
  | _ -> false

let incoherent (c : instance_candidate) =
  c.candidate_overlap = Some Session.Incoherent

let hidden (binder : Term.binder) = binder.visibility <> Term.Explicit

(* Apply [term] to an argument for each hidden binder of its type. Instance
   binders are returned with their arguments, in order, to be searched for. *)
let instantiate e ctx ~fresh candidate =
  let rec go term type_ parameters instances =
    Term.tick e.Session.core;
    match Eval.force e.core type_ with
    | Term.VPi (binder, domain, closure) when hidden binder ->
        let argument =
          if binder.Term.irrelevant then Term.Def Term.erased
          else fresh binder domain
        in
        let term = if parameters > 0 then term else Term.App (term, argument) in
        (* Matching the result can solve a premise before search begins.
           Retain its original flexible head so search can check the
           inferred witness even if the obligation is postponed. *)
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

let open_family st level = function
  | Term.EApp operand -> (
      match Eval.force st (Eval.force_operand st operand) with
      | Term.VFlex (m, args) ->
          List.compare_length_with args level > 0 && not (Term.meta_frozen st m)
      | _ -> false)
  | Term.EProj _ -> false

(* For a class taking a level and a carrier in Set at that level,
   the sort of a closed datatype fixes the level without any candidate.
   Solve it before a trial has to inspect unrelated pending equations. *)
let infer_class_level e ctx target =
  let st = e.Session.core in
  let constrain level carrier =
    match Eval.force st (Eval.force_operand st level) with
    | Term.VFlex (meta, _) as level when not (Term.meta_frozen st meta) -> (
        match Eval.force st (Eval.force_operand st carrier) with
        | Term.VDef (id, []) when id >= 0 -> (
            match Term.global st id with
            | {
             definition = Term.Datatype _;
             type_value =
               Term.VSort (Term.VUniverse (Term.VLevel (_, []) as actual));
             _;
            } ->
                ignore (Unify.try_equate st ctx.Context.level level actual)
            | _ -> ())
        | _ -> ())
    | _ -> ()
  in
  match target with
  | Term.VDef (head, [ Term.EApp carrier; Term.EApp level ])
    when head >= 0 && st.postponed <> [] && st.operand_capture = None
         && Options.cubical e.options <> `None
         && not (Options.cumulativity e.options || Eval.rewriting_active st)
    -> (
      match (Term.global st head).type_ with
      | Term.Pi
          (_, Term.Def l, Term.Pi (_, Term.Sort (Term.Universe (Term.Var 0)), _))
        when l = Term.level_type ->
          constrain level carrier
      | _ -> ())
  | _ -> ()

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
      Session.Ids.replace e.session.instance_registrations id registration;
      let head = if stuck_result e prefix type_ then unknown_class else head in
      Session.happened e (Interface.Instance { head; candidate = id })
  | (Some (Head_var _) | None) when copy -> ()
  | Some (Head_var _) | None -> warn_instance e token id prefix type_

let is_instance e id =
  Session.Ids.mem e.Session.session.instance_registrations id
  || List.exists
       (fun scoped -> scoped.Session.instance_id = id)
       e.scoped_instances

(* Agda's [applySection] makes the copy of an instance an instance, and so
   the copy of the projection of a field declared [field instance]. The
   copy takes the context of the application, [prefix] variables, first. *)
let register_copy e token ~prefix ~member ~copy =
  if
    Session.Ids.mem e.Session.session.instance_registrations member
    || Session.Ids.mem e.session.instance_projections member
  then (
    register ~prefix ~copy:true e token copy;
    (* Overlap pragmas belong to the instance even after its module
       arguments have been supplied. *)
    Option.iter
      (Session.Ids.replace e.session.overlap copy)
      (Session.Ids.find_opt e.session.overlap member))

let relevant_candidate e ~relevant irrelevant =
  (not irrelevant) || (not relevant) || e.Session.erasing > 0

let collect (e : Session.state) ctx ~relevant head =
  let found = ref [] in
  let add c = found := c :: !found in
  let waiting = ref false in
  (* A generalizable variable being bound is frozen and stands for a bound
     variable, whose type is known. *)
  let bound meta =
    e.session.bound_generalized <> [] && Term.meta_frozen e.core meta
  in
  let matches type_ =
    match class_of e ctx.Context.level type_ with
    | Some other -> other = head
    | None -> (
        match Eval.force e.core type_ with
        | Term.VFlex (meta, _) when bound meta -> false
        | Term.VFlex _ | Term.VBlocked _ ->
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
  (* Agda's [instanceFields] also projects a non-eta record once inside
     its own module. Check the active record identity and keep nested
     fields subject to the normal eta restriction. *)
  let expand_record depth record eta =
    eta
    || depth = 0
       &&
       match e.field_record with
       | Some (owner, _) -> owner = record
       | None -> false
  in
  let rec fields depth term type_ irrelevant =
    Term.tick e.core;
    match Eval.force e.core type_ with
    | Term.VFlex (meta, _) when bound meta -> ()
    | Term.VFlex _ -> waiting := true
    | Term.VDef (record, spine) when depth < 16 -> (
        match Session.datatype_of e record with
        | Some ({ Term.record = true; Term.defined = true; _ } as info)
          when Array.length info.Term.constructors = 1
               && expand_record depth record info.eta ->
            let constructor = Term.global e.core info.constructors.(0) in
            let parameters =
              Context.take info.parameters (Session.arguments_of_spine e spine)
            in
            let rec walk index type_ =
              Term.tick e.core;
              match Eval.force e.core type_ with
              | Term.VPi (binder, domain, closure)
                when index < Array.length info.projections ->
                  let field =
                    Term.Proj (term, index, info.projections.(index))
                  in
                  let irrelevant = irrelevant || binder.Term.irrelevant in
                  if
                    binder.visibility = Term.Instance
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
                    (Eval.instantiate e.core closure (Session.eval e ctx field))
              | _ -> ()
            in
            walk 0
              (List.fold_left (Session.instantiate_pi e)
                 constructor.Term.type_value parameters)
        | _ -> ())
    | _ -> ()
  in
  let rec locals index binders types env bound names =
    match (binders, types, env, bound, names) with
    | ( (binder : Term.binder) :: binders,
        type_ :: types,
        value :: env,
        b :: bound,
        name :: names ) ->
        let value = Eval.force_operand e.core value in
        Term.tick e.core;
        (* Neither an inaccessible arrow domain nor an unnamed scrutinee
           consumed by a constructor pattern is a local instance. An
           explicit as-pattern keeps the whole value available. *)
        let inaccessible =
          (not b)
          &&
          match value with
          | Term.VRigid (level, []) -> level = ctx.level - 1 - index
          | Term.VCon _ -> name = ""
          | _ -> false
        in
        if
          (not inaccessible)
          && binder.visibility = Term.Instance
          && relevant_candidate e ~relevant binder.irrelevant
          && usable_erasure e binder && matches type_
        then add (local (Term.Var index) type_);
        (* Only variables: a let binding is no context variable in Agda. *)
        (match value with
        | Term.VRigid (level, [])
          when level = ctx.level - 1 - index
               && usable_erasure e binder && not inaccessible ->
            fields 0 (Term.Var index) type_ binder.irrelevant
        | _ -> ());
        locals (index + 1) binders types env bound names
    | _ -> ()
  in
  locals 0 ctx.binders ctx.types ctx.env ctx.bound ctx.names;
  List.iter
    (fun (meta, level, type_, binder) ->
      if level <= ctx.level && usable_erasure e binder then
        let rec applied slot term =
          if slot = level then term
          else
            applied (slot + 1)
              (Term.App (term, Term.Var (ctx.level - 1 - slot)))
        in
        (* While generalizing the signature, only instance fields are
           candidates. Instance hiding takes effect in the bound context
           of the definition. *)
        fields 0 (applied 0 (Term.Meta meta)) type_ binder.irrelevant)
    e.session.bound_generalized;
  List.iter
    (fun scoped ->
      Term.tick e.core;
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
          Term.tick e.core;
          let name = (Term.global e.core id).Term.name in
          let prefix =
            (* Anonymous sibling modules can have identical qualified names.
               Only the declaring section and its descendants see the instance. *)
            if String.equal (Term.short_name name) "_" then
              match
                Session.Ids.find_opt e.session.instance_registrations id
              with
              | Some (Session.Anonymous_instance { prefix; section })
                when List.exists
                       (fun (enclosing, _) -> enclosing = section)
                       e.sections ->
                  Some prefix
              | _ -> None
            else if Options.qualified_instances e.options then qualified id
            else
              Option.bind
                (Scope.find e.scope (Term.short_name name))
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
                match (Term.global e.core id).Term.definition with
                | Term.Constructor { Term.parameters; _ } ->
                    ( Term.Con id,
                      (Term.global e.core id).Term.type_value,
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
