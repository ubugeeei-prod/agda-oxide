(* The candidates for an instance goal, from each place they can come from. *)

module Candidates = Instances_candidates

type search = {
  e : Session.state;
  ctx : Session.ctx;
  relevant : bool;
  head : Candidates.head;
  index_only : bool;  (** Pass over locals whose type is still open. *)
  mutable found : Candidates.instance_candidate list;  (** The latest first. *)
  mutable waiting : bool;  (** Whether a type is not known yet. *)
}

let add search candidate = search.found <- candidate :: search.found

let local_candidate term type_ : Candidates.instance_candidate =
  {
    candidate_term = term;
    candidate_type = type_;
    candidate_parameters = 0;
    candidate_global = None;
    candidate_overlap = None;
  }

let is_relevant { e; relevant; _ } ~irrelevant =
  (not irrelevant) || (not relevant) || e.erasing > 0

(* A generalizable variable being bound is frozen and stands for a bound
   variable, whose type is known. *)
let is_bound_variable (e : Session.state) meta =
  e.session.bound_generalized <> [] && Term.meta_frozen e.core meta

let matches ({ e; ctx; head; _ } as search) type_ =
  match Candidates.class_of e ctx.level type_ with
  | Some other -> other = head
  | None -> (
      match Eval.force e.core type_ with
      | Term.VFlex (meta, _) when is_bound_variable e meta -> false
      | Term.VFlex _ | Term.VBlocked _ ->
          search.waiting <- true;
          false
      | _ -> false)

(* Agda's [instanceFields] also projects a non-eta record once inside
   its own module. Check the active record identity and keep nested
   fields subject to the normal eta restriction. *)
let expands_record (e : Session.state) ~depth record ~eta =
  eta
  || depth = 0
     &&
     match e.field_record with
     | Some (owner, _) -> owner = record
     | None -> false

(* Whether an open type can be passed over instead of waiting for it. *)
let has_no_fields { e; ctx; index_only; _ } ~depth carrier meta spine =
  is_bound_variable e meta
  || Instances_frozen_parameters.frozen_field e meta spine
  (* A signature goal may acquire its carrier from the body after
     generalization. A frozen type variable has no instance fields. *)
  || (spine = []
     && Term.meta_frozen e.core meta
     &&
     match Session.type_of e ctx carrier with
     | Some (Term.VSort (Term.VUniverse _)) -> true
     | _ -> false)
  || depth = 0
     && Options.cubical e.options <> `None
     && Candidates.function_parameter e.core ctx.level meta spine
  (* A common constructor can expose the argument type of an action
     on an untyped local. Leave the evidence pending. Full search
     must still inspect this local's fields after the application. *)
  || index_only && depth = 0
     && List.for_all
          (fun elim ->
            Term.tick e.core;
            match elim with
            | Term.EApp { operand_raw = Term.VRigid (_, []) } | Term.EProj _ ->
                true
            | _ -> false)
          spine

(* Add the instance fields of [term], and those of its fields. *)
let rec add_fields ({ e; _ } as search) ~depth term type_ ~irrelevant =
  Term.tick e.core;
  match Eval.force e.core type_ with
  | Term.VFlex (meta, spine) as carrier ->
      if not (has_no_fields search ~depth carrier meta spine) then
        search.waiting <- true
  | Term.VDef (record, spine) when depth < 16 -> (
      match Session.datatype_of e record with
      | Some ({ Term.record = true; defined = true; _ } as info)
        when Array.length info.constructors = 1
             && expands_record e ~depth record ~eta:info.eta ->
          let constructor = Term.global e.core info.constructors.(0) in
          let parameters =
            Context.take info.parameters (Session.arguments_of_spine e spine)
          in
          let telescope =
            List.fold_left (Session.instantiate_pi e) constructor.type_value
              parameters
          in
          add_projections search ~depth term info.projections 0 telescope
            ~irrelevant
      | _ -> ())
  | _ -> ()

and add_projections ({ e; ctx; _ } as search) ~depth term projections index
    telescope ~irrelevant =
  Term.tick e.core;
  match Eval.force e.core telescope with
  | Term.VPi (binder, domain, closure) when index < Array.length projections ->
      let projection = projections.(index) in
      let field = Term.Proj (term, index, projection) in
      let field_irrelevant = irrelevant || binder.irrelevant in
      if
        binder.visibility = Term.Instance
        && is_relevant search ~irrelevant:field_irrelevant
        && matches search domain
      then
        add search
          {
            (local_candidate field domain) with
            candidate_overlap =
              Session.Ids.find_opt e.session.overlap projection;
          };
      add_fields search ~depth:(depth + 1) field domain
        ~irrelevant:field_irrelevant;
      add_projections search ~depth term projections (index + 1)
        (Eval.instantiate e.core closure (Session.eval e ctx field))
        ~irrelevant
  | _ -> ()

let add_locals ({ e; ctx; _ } as search) =
  let rec visit index binders types env bound names =
    match (binders, types, env, bound, names) with
    | ( (binder : Term.binder) :: binders,
        type_ :: types,
        value :: env,
        is_bound :: bound,
        name :: names ) ->
        let value = Eval.force_operand e.core value in
        Term.tick e.core;
        let is_variable =
          match value with
          | Term.VRigid (level, []) -> level = ctx.level - 1 - index
          | _ -> false
        in
        (* Neither an inaccessible arrow domain nor an unnamed scrutinee
           consumed by a constructor pattern is a local instance. An
           explicit as-pattern keeps the whole value available. *)
        let accessible =
          is_bound
          || match value with Term.VCon _ -> name <> "" | _ -> not is_variable
        in
        let irrelevant = binder.irrelevant in
        if
          accessible
          && binder.visibility = Term.Instance
          && is_relevant search ~irrelevant
          && Candidates.usable_erasure e binder
          && matches search type_
        then add search (local_candidate (Term.Var index) type_);
        (* Only variables: a let binding is no context variable in Agda. *)
        if is_variable && Candidates.usable_erasure e binder && accessible then
          add_fields search ~depth:0 (Term.Var index) type_ ~irrelevant;
        visit (index + 1) binders types env bound names
    | _ -> ()
  in
  visit 0 ctx.binders ctx.types ctx.env ctx.bound ctx.names

(* While generalizing the signature, only instance fields are
   candidates. Instance hiding takes effect in the bound context
   of the definition. *)
let add_generalized ({ e; ctx; _ } as search) =
  List.iter
    (fun (meta, level, type_, (binder : Term.binder)) ->
      if level <= ctx.level && Candidates.usable_erasure e binder then
        let rec applied slot term =
          if slot = level then term
          else
            applied (slot + 1)
              (Term.App (term, Term.Var (ctx.level - 1 - slot)))
        in
        add_fields search ~depth:0
          (applied 0 (Term.Meta meta))
          type_ ~irrelevant:binder.irrelevant)
    e.session.bound_generalized

let add_scoped ({ e; ctx; _ } as search) =
  let is_visible id = function
    | None -> true
    | Some name -> (
        match Scope.find e.scope name with
        | Some { entity = Session.Global global; _ } -> global.id = id
        | _ -> false)
  in
  List.iter
    (fun (scoped : Session.scoped_instance) ->
      Term.tick e.core;
      let id = scoped.instance_id and prefix = scoped.instance_prefix in
      if
        prefix <= ctx.level
        && is_relevant search ~irrelevant:scoped.instance_irrelevant
        && is_visible id scoped.instance_name
      then
        let term, type_ = Session.global_reference e ctx id prefix in
        if matches search type_ then add search (local_candidate term type_))
    e.scoped_instances

(* The section parameters that a visible registered instance takes. *)
let registered_prefix (e : Session.state) ~qualified id =
  let name = Term.short_name (Term.global e.core id).name in
  (* Anonymous sibling modules can have identical qualified names.
     Only the declaring section and its descendants see the instance. *)
  if String.equal name "_" then
    match Session.Ids.find_opt e.session.instance_registrations id with
    | Some (Session.Anonymous_instance { prefix; section })
      when List.exists (fun (enclosing, _) -> enclosing = section) e.sections ->
        Some prefix
    | _ -> None
  else if Options.qualified_instances e.options then qualified id
  else
    Option.bind (Scope.find e.scope name)
      (fun (entry : Session.entity Scope.entry) ->
        Candidates.entity_prefix e id entry.entity)

let add_registered ({ e; ctx; _ } as search) head =
  let registered = Interface.candidates e.session.view in
  let ids =
    match registered Candidates.unknown_class with
    | [] -> List.rev (registered head)
    | unknown ->
        (* In the order of declaration, as Agda lists them. *)
        List.sort_uniq Int.compare (registered head @ unknown)
  in
  let qualified = Candidates.visible_candidates e ids in
  List.iter
    (fun id ->
      Term.tick e.core;
      match registered_prefix e ~qualified id with
      | None -> ()
      | Some prefix ->
          (* An irrelevant definition serves only an irrelevant goal, as
             Agda ignores [instance .a : A] for a relevant one. *)
          let irrelevant = Session.Ids.mem e.session.irrelevant id in
          if is_relevant search ~irrelevant then
            let global = Term.global e.core id in
            (* A constructor's term omits its datatype's parameters. *)
            let (term, type_), parameters =
              match global.definition with
              | Term.Constructor { Term.parameters; _ } ->
                  ((Term.Con id, global.type_value), parameters)
              | _ -> (Session.global_reference e ctx id prefix, 0)
            in
            add search
              {
                candidate_term = term;
                candidate_type = type_;
                candidate_parameters = parameters;
                candidate_global = Some id;
                candidate_overlap = Session.Ids.find_opt e.session.overlap id;
              })
    ids

(* The candidates whose class is [head], or [None] while the type of a local
   is not known yet. *)
let collect ?(index_only = false) e ctx ~relevant head =
  let search =
    { e; ctx; relevant; head; index_only; found = []; waiting = false }
  in
  add_locals search;
  add_generalized search;
  add_scoped search;
  (match head with
  | Candidates.Head_def head -> add_registered search head
  | Head_var _ -> ());
  if search.waiting then None else Some (List.rev search.found)

let index_candidates e ctx head =
  let index_only = Options.cubical e.Session.options <> `None in
  collect ~index_only e ctx ~relevant:true (Candidates.Head_def head)
