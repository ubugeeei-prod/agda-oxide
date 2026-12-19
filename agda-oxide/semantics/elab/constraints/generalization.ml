include Generalized_dependencies

let binder_for g meta name =
  match List.assoc_opt meta g.Session.annotated_variables with
  | Some binder -> { binder with Term.name }
  | None -> { (Term.explicit name) with Term.visibility = Term.Implicit }

let open_variables e g =
  List.filter
    (fun (meta, _, _) -> not (Term.meta_solved e.Session.core meta))
    (List.rev g.Session.created)

let telescope e ctx g variables metas term =
  let arity = bound_arity ctx in
  let rec binders earlier = function
    | [] -> []
    | (meta, name, type_) :: rest ->
        ( binder_for g meta name,
          abstract_metas ~arity (List.rev earlier) (Session.quote e ctx type_)
        )
        :: binders (meta :: earlier) rest
  in
  List.fold_right
    (fun (binder, type_) body -> Term.Pi (binder, type_, body))
    (binders [] variables)
    (abstract_metas ~arity metas term)

(* The signature cannot abstract occurrences hidden behind a fresh
   helper definition. Give that definition its own parameters between
   the section and the local binders, leaving the actual metas visible at
   its call site. Do not freeze them until the whole signature is checked. *)
let signature_scope e (ctx : Session.ctx) (g : Session.generalization) =
  (* Implicit levels in the checked argument may still be aliases of a
     variable's level. Resolve those before replacing metas by binders. *)
  Metas.settle e;
  inherit_open_metas e g.outer g;
  let variables = order_variables e g.outer g.token (open_variables e g) in
  let metas = List.map (fun (meta, _, _) -> meta) variables in
  let close_type type_ =
    Context.close_above g.outer.level ctx type_
    |> zonk e g.outer
    |> telescope e g.outer g variables metas
    |> Context.close g.outer
  in
  let arity = bound_arity g.outer in
  let abstract inner term =
    let level = ctx.level + inner in
    let env =
      if inner = 0 then ctx.env
      else (
        Term.charge e.Session.core inner;
        let rec extend env i =
          if i = level then env
          else extend ({ Term.operand_raw = Term.VRigid (i, []) } :: env) (i + 1)
        in
        extend ctx.env ctx.level)
    in
    abstract_metas ~depth:(level - g.outer.level) ~arity metas
      (zonk e { ctx with Context.level; Context.env } term)
  in
  let arguments =
    List.map
      (fun meta ->
        Session.quote e ctx
          (Session.eval e g.outer (Context.meta_term g.outer meta)))
      metas
  in
  (abstract, close_type, arguments)

let capture_signature e ctx g body =
  let abstract, close_type, arguments = signature_scope e ctx g in
  (abstract 0 body, close_type, arguments)

(* Make hidden arguments of the metavariables for generalizable variables
   that the signature left unsolved, in the order they were made: a variable
   after the variables its type mentions. *)
let generalize_variables (e : Session.state) (ctx : Session.ctx)
    (g : Session.generalization) term =
  Generalized_constraints.projected_levels e ctx g;
  let variables = open_variables e g in
  (* A variable written in the signature can be solved to the instance
     made for another variable's type, as [K] to [q.K] when [q : K ⇨ K′]
     comes first. The argument keeps the written name, as in Agda, so that
     [{K = K}] still names it. *)
  let dependency name = String.contains name '.' in
  let variables =
    List.map
      (fun ((meta, name, type_) as variable) ->
        if not (dependency name) then variable
        else
          match
            List.find_opt
              (fun (other, written, _) ->
                (not (dependency written))
                && Term.meta_solved e.core other
                &&
                match
                  Eval.force e.core
                    (Session.eval e ctx (Context.meta_term ctx other))
                with
                | Term.VFlex (found, _) -> Int.equal found meta
                | _ -> false)
              g.created
          with
          | Some (_, written, _) -> (meta, written, type_)
          | None -> variable)
      variables
  in
  match variables with
  | [] -> (term, 0)
  | _ ->
      (* As upstream's [computeGeneralization], a metavariable made for a
         variable's type that a postponed equation mentions is not
         generalized at first: once the variables stand for bound ones,
         the equation may solve it, as [pr.xs := xs] from
         [fresh _ R pr.x pr.xs = fresh _ R x xs]. *)
      let held, variables =
        Generalized_constraints.partition e ctx ~dependency variables
      in
      (* These metavariables now stand for universally quantified arguments.
         Their applications can determine the remaining indices before those
         metavariables are moved into the generalized telescope. *)
      List.iter (fun (meta, _, _) -> Term.freeze_meta e.core meta) variables;
      let pending = Term.postponed e.core <> [] in
      let wait =
        pending && Generalized_constraints.wait_for_levels e g.mark held
      in
      let retry () =
        Metas.finish_declaration ~defer:true e (Term.meta_count e.core)
      in
      if wait then Metas.retry_equations e else if pending then retry ();
      let held = Generalized_constraints.remaining e ctx g held in
      List.iter (fun (meta, _, _) -> Term.freeze_meta e.core meta) held;
      if wait then retry ();
      (* A written family P must remain a parameter. In [p : P a]
         compared with [f x], solving [P] to [λ _ → f.P x] would
         silently replace a family by one fixed fibre. Inspect only a
         direct application at an outer argument. An eta expansion
         [λ a → f.P a] still passes its own bound variable. *)
      let fixed_fibre closure =
        let st = e.core in
        let arg = Term.VRigid (ctx.level, []) in
        match Eval.force st (Eval.instantiate st closure arg) with
        | Term.VFlex (h, Term.EApp index :: args)
          when st.metas.(h).kept
               && Rename.full_context ctx.level (Eval.observed_spine st args)
          -> (
            let index = Eval.force_operand e.core index in
            match Eval.force st index with
            | Term.VFlex (n, spine) ->
                st.metas.(n).kept
                && Rename.full_context ctx.level (Eval.observed_spine st spine)
            | _ -> false)
        | _ -> false
      in
      (* A written variable may be assigned to an implicit dependency.
         Two different written variables cannot use the same generalized
         argument. Check only assignments after settling the signature. *)
      List.iter
        (fun (index, value, _) ->
          Term.tick e.core;
          match value with
          | Term.VFlex (m, _) when Term.meta_solved e.core m -> (
              match Eval.force e.core value with
              | Term.VFlex (h, args)
                when Rename.full_context ctx.level
                       (Eval.observed_spine e.core args) ->
                  List.iter
                    (fun (other, alias, _) ->
                      Term.tick e.core;
                      if index <> other then
                        match Eval.force e.core alias with
                        | Term.VFlex (n, args)
                          when h = n
                               && Rename.full_context ctx.level
                                    (Eval.observed_spine e.core args) ->
                            Session.fail e g.token
                              "distinct generalized variables cannot be \
                               identified"
                        | _ -> ())
                    g.instances
              | Term.VLam (binder, closure)
                when (not (binder.erased || binder.irrelevant))
                     && fixed_fibre closure ->
                  Session.fail e g.token
                    "a generalized family cannot be fixed at a single index"
              | _ -> ())
          | _ -> ())
        g.instances;
      let variables =
        match held with [] -> variables | _ -> variables @ held
      in
      let variables = order_variables e ctx g.token variables in
      let metas = List.map (fun (meta, _, _) -> meta) variables in
      (* A relevant instance argument that waited for the variables is
         searched for now that they stand for bound ones, before the other
         open metavariables take them as arguments. *)
      let waiting =
        List.filter
          (fun obligation ->
            obligation.Session.instance_deferred && obligation.instance_relevant
            && Metas.instance_meta obligation >= g.mark)
          e.instance_obligations
      in
      if waiting <> [] then (
        let outer = e.session.bound_generalized in
        e.session.bound_generalized <-
          List.map
            (fun (meta, name, _) ->
              let { Session.kept_level = level; kept_type = type_; _ } =
                Session.Ids.find e.session.kept_types meta
              in
              (meta, level, type_, binder_for g meta name))
            variables
          @ outer;
        Fun.protect
          ~finally:(fun () -> e.session.bound_generalized <- outer)
          (fun () ->
            let resolved = ref false in
            List.iter
              (fun obligation ->
                if
                  List.memq obligation e.instance_obligations
                  && Instances.resolve_obligation e ~final:false obligation
                then (
                  e.instance_obligations <-
                    List.filter (( != ) obligation) e.instance_obligations;
                  resolved := true))
              waiting;
            (* Constructor operands can now determine the candidate's
               premises while the generalized variables are still bound. *)
            if !resolved then Metas.settle_pending ~defer:true e));
      let term = rescope e ctx ~mark:g.mark metas term in
      (telescope e ctx g variables metas term, List.length variables)

(* Retry the goals created in this signature or telescope once its
   generalizable variables stand for bound variables. *)
let defer_instances (e : Session.state) first =
  match e.instance_obligations with
  | [] -> ()
  | obligations ->
      e.instance_obligations <-
        List.map
          (fun obligation ->
            if
              Metas.instance_meta obligation >= first
              && not obligation.Session.instance_deferred
            then { obligation with Session.instance_deferred = true }
            else obligation)
          obligations

let generalize e ctx g term =
  defer_instances e g.Session.mark;
  inherit_open_metas e ctx g;
  generalize_variables e ctx g term

let variable_parameters e (g : Session.generalization) mark name term =
  (* A level that the type leaves open, as in [Whatever : Set _], is
     generalized with the variable. *)
  List.iter
    (fun obligation ->
      match open_level e g.outer mark obligation with
      | Some (meta, arity)
        when not
               (List.exists
                  (fun (other, _, _) -> Int.equal other meta)
                  g.created) ->
          let type_ = Term.VDef (Term.level_type, []) in
          Session.keep_meta_type e meta ~level:g.outer.level ~arity type_;
          Session.Ids.replace e.session.meta_names meta (name ^ ".ℓ");
          g.created <- (meta, name ^ ".ℓ", type_) :: g.created
      | _ -> ())
    (List.rev e.obligations);
  (* In [variable v : V _ _], insert the open parameters before
     [v] and before any independent variable encountered later. *)
  if Term.meta_count e.core > mark then
    inherit_dependencies e g.outer g name (open_metas e (zonk e g.outer term))

let variable_spelling aliases index variable =
  Option.value (List.assoc_opt index aliases) ~default:variable.Session.variable

(* The metavariable that stands for a generalizable variable in the
   signature being elaborated. The variables its type mentions are made for
   it alone, and named after it. *)
let instance e index =
  match e.Session.generalizing with
  | None -> raise (Term.Internal "no signature is being generalized")
  | Some g -> (
      match
        List.find_opt
          (fun (other, _, _) -> Int.equal other index)
          g.Session.instances
      with
      | Some (_, meta, type_) -> (meta, type_)
      | None ->
          let variable = e.session.generalizables.(index) in
          let name =
            if g.owner = "" then
              variable_spelling g.telescope_aliases index variable
            else g.owner ^ "." ^ variable.Session.variable
          in
          let instances = g.instances and owner = g.owner in
          g.instances <- [];
          g.owner <- name;
          let mark = Term.meta_count e.core in
          (* Settle only what the variable's type leaves. An implicit
             argument made earlier in the signature may be solved by this
             variable; expanding it first would solve the variable to a
             record of unrelated field metavariables. *)
          let outer_obligations = e.obligations in
          e.obligations <- [];
          let term =
            in_source e variable (fun origin ->
                let captured = captured_context origin variable g.outer in
                fst
                  (Expression.check_type origin captured variable.variable_type))
          in
          g.instances <- instances;
          g.owner <- owner;
          (* Keep the open parameters of [x : D _] before settling its
             obligations. The record index may still unify with a written
             variable [c] in [T {c} x]. Eta expansion would replace [c]
             with independent field arguments and lose its binder name. *)
          variable_parameters e g mark name term;
          Metas.settle e;
          e.obligations <- e.obligations @ outer_obligations;
          let type_ = Session.eval e g.outer term in
          Term.set_origin e.core g.token;
          let meta =
            Session.eval e g.outer (Metas.typed_meta e g.outer g.token type_)
          in
          (match meta with
          | Term.VFlex (id, spine) ->
              Session.keep_meta_type e id ~level:g.outer.level
                ~arity:(List.length spine) type_;
              Session.Ids.replace e.session.meta_names id name;
              g.created <- (id, name, type_) :: g.created;
              let binder = variable.variable_binder in
              if
                binder.Term.erased || binder.irrelevant
                || binder.visibility = Term.Instance
              then
                g.annotated_variables <- (id, binder) :: g.annotated_variables
          | _ -> raise (Term.Internal "a generalizable variable's metavariable"));
          g.instances <- (index, meta, type_) :: g.instances;
          (meta, type_))

let new_scope ?(telescope_aliases = []) ~mark outer token =
  {
    Session.outer;
    Session.token;
    Session.mark;
    Session.instances = [];
    Session.telescope_aliases;
    Session.created = [];
    Session.annotated_variables = [];
    Session.owner = "";
    Session.captured_references = None;
  }

let written_variable e (g : Session.generalization) meta =
  List.exists
    (fun (_, value, _) ->
      Term.tick e.Session.core;
      match Eval.force e.core value with
      | Term.VFlex (written, _) -> meta = written
      | _ -> false)
    g.instances

(* A constructor result can determine a dependency of a variable's type.
   In [c : D A] with [A : Set ℓ], the omitted parameter of [D] fixes
   [A.ℓ] before it becomes a separate field. A variable written in the
   signature stays rigid here, including when solved to a dependency.
   The complete result check still runs after generalization. *)
let constrain_constructor (e : Session.state) (ctx : Session.ctx)
    (g : Session.generalization) id term =
  let dependency meta =
    List.exists
      (fun (other, _, _) ->
        Term.tick e.core;
        other = meta)
      g.created
    && not (written_variable e g meta)
  in
  (* A record parameter may have expanded to a constructor before
     generalization. Its fields can include both inherited indices and
     ordinary implicits. Do not solve the fields of a written variable. *)
  let inferred_record level head value =
    match
      Session.datatype_of e (Session.constructor_of e head).Term.datatype
    with
    | Some { Term.record = true; eta = true; defined = true; _ } ->
        let fields = open_metas e (Eval.quote e.core level value) in
        let written (_, variable, _) =
          Term.tick e.core;
          match Eval.force e.core variable with
          | Term.VFlex (meta, _) -> Unify.contains e.core meta fields
          | Term.VCon _ as record ->
              List.exists
                (fun h -> Unify.contains e.core h fields)
                (open_metas e (Session.quote e ctx record))
          | _ -> false
        in
        List.exists dependency fields && not (List.exists written g.instances)
    | _ -> false
  in
  (* An implicit result parameter may have been created under a local
     binder and then weakened under more fields. Its original arguments
     are still variables, with gaps for inaccessible binders. *)
  let weakened spine =
    List.compare_length_with spine ctx.level > 0
    && List.for_all
         (function
           | Term.EApp { operand_raw = Term.VRigid (_, []); _ } ->
               Term.tick e.core;
               true
           | _ -> false)
         (Eval.observed_spine e.core spine)
  in
  (* Even without local fields an omitted parameter can block a family
     such as [T (allowed ?v)]. Fix it before the index in a generalized
     witness [p : T _] becomes a separate rigid field. *)
  let fresh_parameter meta spine =
    Term.postponed e.core <> []
    && Term.meta_birth e.core meta >= g.mark
    && (Rename.full_context ctx.level (Eval.observed_spine e.core spine)
       || weakened spine)
    && not (written_variable e g meta)
  in
  let rec result level value =
    Term.tick e.core;
    match Eval.force e.core value with
    | Term.VPi (_, _, body) ->
        result (level + 1)
          (Eval.instantiate e.core body (Term.VRigid (level, [])))
    | Term.VDef (target, spine) when target = id ->
        List.iteri
          (fun slot argument ->
            if slot < ctx.level then
              let inferred =
                match Eval.force e.core argument with
                | Term.VFlex (meta, spine) ->
                    dependency meta || fresh_parameter meta spine
                | Term.VCon (head, _) as record ->
                    inferred_record level head record
                | _ -> false
              in
              if inferred then
                ignore
                  (Unify.try_equate e.core level argument
                     (Context.slot_value e.core ctx slot)))
          (Session.arguments_of_spine e spine)
    | _ -> ()
  in
  (* Each named instance contributed one entry. Only dependencies can
     have contributed any more. *)
  if ctx.level > 0 && List.compare_lengths g.created g.instances > 0 then
    result ctx.level (Session.eval e ctx term)

(* Overloaded points and untyped endpoint fields can both leave the
   carrier of a path constructor open. Use the declared parameters to
   constrain a fresh carrier. Datatypes still checks the full
   result, endpoints and positivity after generalization. *)
let constrain_path_carrier e (ctx : Session.ctx) g first id term =
  let rec result level value =
    Term.tick e.Session.core;
    match Eval.force e.core value with
    | Term.VPi (_, _, closure) ->
        result (level + 1)
          (Eval.instantiate e.core closure (Term.VRigid (level, [])))
    | other -> (
        match Session.path_type e other with
        | None -> ()
        | Some (_, family, _, _) -> (
            match
              Eval.force e.core
                (Eval.apply e.core family (Term.VRigid (level, [])))
            with
            | Term.VFlex (meta, _) as carrier
              when meta >= first && not (written_variable e g meta) ->
                let target =
                  Term.VDef (id, List.map (fun cell -> Term.EApp cell) ctx.env)
                in
                ignore (Unify.try_equate e.core (level + 1) carrier target)
            | nested when Option.is_some (Session.path_type e nested) ->
                (* An overloaded line inside a square waits for the
                   innermost path's carrier, under both coordinates. *)
                result (level + 1) nested
            | _ -> ()))
  in
  match Session.datatype_of e id with
  | Some info when info.Term.indices = 0 && info.parameters = ctx.level ->
      result ctx.level (Session.eval e ctx term)
  | _ -> ()

(* Elaborate a signature in the section context and return its type over that
   context. The generalizable variables it mentions are metavariables while
   it is elaborated; those that are left become hidden arguments. *)
(* A type signature is checked in compile-time mode, except, without K, the
   type of a constructor or a field ([compile_time] false). *)
let signature ?(sorts = false) ?(compile_time = true) ?variable ?constructor
    (e : Session.state) (ctx : Session.ctx) (type_ : Parse.expr) =
  let enclosing = e.generalizing in
  let g = new_scope ~mark:(Term.meta_count e.core) ctx type_.first in
  e.generalizing <- Some g;
  (* [sorts]: the sort of the type is wanted, as for a record's field. *)
  let unused = e.sorts_unused in
  e.sorts_unused <- not sorts;
  let constructors = e.constructor_obligations in
  let instances = e.instance_obligations in
  let first = Term.meta_count e.core in
  let term, sort =
    Session.erased_position e compile_time (fun () ->
        match type_.form with
        | Parse.Underscore
          when (not sorts) && ctx.level = 0 && Option.is_none variable ->
            (* The whole signature can be inferred at Setω. Its sort
               is discarded, just as for an omitted binder domain. *)
            Term.set_origin e.core type_.first;
            let sort = Sizes.open_sort e (Metas.fresh_universe_level e ctx) in
            let term =
              Metas.typed_meta ~unused_domain_sort:true e ctx type_.first
                (Term.VSort sort)
            in
            (term, sort)
        | _ -> Expression.check_type e ctx type_)
  in
  e.sorts_unused <- unused;
  (* An inferred record index may be equal to a written variable once
     its projections have a common instance receiver. Retry before eta
     expansion replaces the variable by unrelated field arguments. *)
  if g.created <> [] && Term.postponed e.core <> [] then Metas.retry_equations e;
  if e.constructor_obligations == constructors then Metas.settle e;
  (match constructor with
  | Some id
    when Term.meta_count e.core > first && Options.cubical e.options = `Full ->
      constrain_path_carrier e ctx g first id term
  | _ -> ());
  (* A later argument may have removed a dependency that made an earlier
     equation wait. Retry it while the generalized metas are still writable. *)
  if
    e.constructor_obligations != constructors
    || e.instance_obligations != instances
    || Term.postponed e.core <> []
  then Metas.finish_declaration ~defer:true e (Term.meta_count e.core);
  (* Agda searches for an instance argument that still waits once the
     generalizable variables are bound, as [computeGeneralization] runs
     under [postponeInstanceConstraints]. *)
  defer_instances e first;
  e.generalizing <- enclosing;
  Option.iter (fun name -> variable_parameters e g first name term) variable;
  (* In [subst (λ z → x ≡ z → z ≡ x) xy id xy], the type of an endpoint
     [y : A] can become [A : Set (?ℓ Γ y)]. The pending [?ℓ Γ z = ?ℓ Γ y]
     already implies independence from the lambda variable [z]. Restrict
     only that local level before ordering the telescope, then retry the
     original constraints. Other holes keep their declared scope. *)
  let st = e.core in
  (if
     g.created <> []
     && Term.postponed st <> []
     && st.operand_capture = None
     && not (Eval.rewriting_active st)
   then
     let outer value =
       match Eval.force st value with
       | Term.VFlex (m, args)
         when Rename.full_context ctx.level (Eval.observed_spine st args) ->
           Some m
       | _ -> None
     in
     let kept_type h =
       if h < first || not st.metas.(h).kept then None
       else
         match Session.Ids.find_opt e.session.kept_types h with
         | Some { kept_level; kept_type = type_; _ } when kept_level = ctx.level
           ->
             Some (Eval.force st type_)
         | _ -> None
     in
     let cycle m endpoint =
       match kept_type endpoint with
       | Some (Term.VFlex (carrier, args))
         when Rename.full_context ctx.level (Eval.observed_spine st args) -> (
           match kept_type carrier with
           | Some (Term.VSort (Term.VUniverse level)) -> (
               match Eval.force st level with
               | Term.VFlex (h, Term.EApp arg :: rest)
                 when h = m
                      && Rename.full_context ctx.level
                           (Eval.observed_spine st rest) ->
                   let arg = Eval.force_operand e.core arg in
                   outer arg = Some endpoint
               | _ -> false)
           | _ -> false)
       | _ -> false
     in
     (* A solved dependency may stand for a written variable, but two
       different written variables must still be independent. *)
     let rec distinct seen = function
       | [] -> true
       | (_, value, _) :: rest -> (
           Term.tick st;
           match outer value with
           | Some h when not (Unify.contains st h seen) ->
               distinct (h :: seen) rest
           | _ -> false)
     in
     let restrict m x y =
       match (Eval.force st x, outer y) with
       | Term.VRigid (z, []), Some endpoint
         when z >= ctx.level && cycle m endpoint ->
           distinct [] g.instances
           && List.exists
                (fun o ->
                  Term.tick st;
                  match o.Session.obligation_meta with
                  | Term.VFlex (h, spine)
                    when h = m
                         && o.obligation_ctx.level = ctx.level + 1
                         && Rename.full_context (ctx.level + 1)
                              (Eval.observed_spine st spine) ->
                      Option.is_some (open_level e ctx first o)
                  | _ -> false)
                e.obligations
       | _ -> false
     in
     let resolve (q : Term.postponed) =
       Term.tick st;
       (not q.guarded)
       &&
       match (Eval.force st q.left, Eval.force st q.right) with
       | Term.VFlex (m, Term.EApp x :: xs), Term.VFlex (n, Term.EApp y :: ys)
         when m = n && m >= first
              && Term.meta_birth st m >= first
              && (not (st.metas.(m).kept || Term.meta_frozen st m))
              && (not (Unify.contains st m st.preserved_meta_scopes))
              && Rename.full_context ctx.level (Eval.observed_spine st xs)
              && Rename.full_context ctx.level (Eval.observed_spine st ys) ->
           let x = Eval.force_operand e.core x in
           let y = Eval.force_operand e.core y in
           restrict m x y || restrict m y x
       | _ -> false
     in
     if
       List.fold_left
         (fun changed q -> resolve q || changed)
         false (Term.postponed st)
     then Metas.finish_declaration ~defer:true e (Term.meta_count st));
  (* A solved dependency can expose a fresh index. In [W (lam t)] the
     type of [t] fixes its length to [suc ?n]. Inherit [?n] before the
     constructor target fixes it to the parameter of [W]. *)
  Generalized_constraints.projected_carrier e ctx g;
  if g.created <> [] then inherit_open_metas e ctx g;
  Option.iter
    (fun id ->
      let solved = Term.solved_count st in
      constrain_constructor e ctx g id term;
      if Term.solved_count st > solved && Term.postponed st <> [] then
        Metas.finish_declaration ~defer:true e (Term.meta_count st))
    constructor;
  check_written_variables e ~constructor:(Option.is_some constructor) g;
  match g.created with
  | [] -> (term, sort, 0)
  | _ ->
      let term, count = generalize_variables e ctx g term in
      (term, sort, count)
