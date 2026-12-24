include Generalized_names
include Generalized_terms
include Generalized_dependencies
include Generalized_variables
module Constraints = Generalized_constraints
module Independence = Generalized_independence
module Projections = Generalized_projections
module Results = Generalized_results
module Written = Generalized_written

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
          abstract_metas ~arity (List.rev earlier)
            (Session.quote_type e ctx type_) )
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
  let variables =
    Generalized_order.order_variables e g.outer g.token (open_variables e g)
  in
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

(* A relevant instance argument that waited for the variables is
   searched for now that they stand for bound ones, before the other
   open metavariables take them as arguments. *)
let resolve_waiting_instances (e : Session.state) (g : Session.generalization)
    variables =
  let waiting =
    List.filter
      (fun obligation ->
        obligation.Session.instance_deferred && obligation.instance_relevant
        && Metas.instance_meta obligation >= g.mark)
      e.instance_obligations
  in
  let bound (meta, name, _) =
    let { Session.kept_level = level; kept_type = type_; _ } =
      Session.Ids.find e.session.kept_types meta
    in
    (meta, level, type_, binder_for g meta name)
  in
  if waiting <> [] then (
    let outer = e.session.bound_generalized in
    e.session.bound_generalized <- List.map bound variables @ outer;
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
        if !resolved then Metas.settle_pending ~defer:true e))

(* Make hidden arguments of the metavariables for generalizable variables
   that the signature left unsolved, in the order they were made: a variable
   after the variables its type mentions. *)
let generalize_variables (e : Session.state) (ctx : Session.ctx)
    (g : Session.generalization) term =
  Generalized_records.projected_records e g;
  Projections.projected_levels e ctx g;
  Projections.inherited_families e ctx g;
  match List.map (Written.written_name e ctx g) (open_variables e g) with
  | [] -> (term, 0)
  | variables ->
      (* As upstream's [computeGeneralization], a metavariable made for a
         variable's type that a postponed equation mentions is not
         generalized at first: once the variables stand for bound ones,
         the equation may solve it, as [pr.xs := xs] from
         [fresh _ R pr.x pr.xs = fresh _ R x xs]. *)
      let held, variables =
        Constraints.partition e ctx ~dependency:Written.is_dependency variables
      in
      let freeze (meta, _, _) = Term.freeze_meta e.core meta in
      (* These metavariables now stand for universally quantified arguments.
         Their applications can determine the remaining indices before those
         metavariables are moved into the generalized telescope. *)
      List.iter freeze variables;
      let pending = Term.postponed e.core <> [] in
      let wait = pending && Constraints.wait_for_levels e g.mark held in
      let retry () =
        Metas.finish_declaration ~defer:true e (Term.meta_count e.core)
      in
      if wait then Metas.retry_equations e else if pending then retry ();
      let deferred, held = Constraints.remaining e ctx g held in
      List.iter freeze held;
      if wait then retry ();
      Written.check_assignments e ctx g;
      let variables =
        Generalized_order.order_variables e ctx g.token (variables @ held)
      in
      resolve_waiting_instances e g variables;
      let metas = List.map (fun (meta, _, _) -> meta) variables in
      let term =
        Generalized_holes.rescope e ctx ~mark:g.mark ~deferred metas term
      in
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

(* Elaborate a type, whose sort is wanted when [sorts]. *)
let check_signature_type (e : Session.state) (ctx : Session.ctx) ~sorts
    ~variable (type_ : Parse.expr) =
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
  | _ -> Expression.check_type e ctx type_

(* Settle a signature while its generalizable variables are still
   metavariables. [constructors] and [instances] are the obligations from
   before it. *)
let settle_signature (e : Session.state) ctx (g : Session.generalization)
    ~constructor ~constructors ~instances term =
  let has_postponed () = Term.postponed e.core <> [] in
  (* An inferred record index may be equal to a written variable once
     its projections have a common instance receiver. Retry before eta
     expansion replaces the variable by unrelated field arguments. *)
  if g.created <> [] && has_postponed () then Metas.retry_equations e;
  if e.constructor_obligations == constructors then Metas.settle e;
  (match constructor with
  | Some id
    when Term.meta_count e.core > g.mark && Options.cubical e.options = `Full ->
      Results.constrain_path_carrier e ctx g g.mark id term
  | _ -> ());
  (* A later argument may have removed a dependency that made an earlier
     equation wait. Retry it while the generalized metas are still writable. *)
  if
    e.constructor_obligations != constructors
    || e.instance_obligations != instances
    || has_postponed ()
  then Metas.finish_declaration ~defer:true e (Term.meta_count e.core);
  (* Agda searches for an instance argument that still waits once the
     generalizable variables are bound, as [computeGeneralization] runs
     under [postponeInstanceConstraints]. *)
  defer_instances e g.mark

(* Let the result of a constructor determine what its variables leave
   open. *)
let constrain_constructor (e : Session.state) ctx g term id =
  let solved = Term.solved_count e.core in
  Results.constrain_constructor e ctx g id term;
  if Term.solved_count e.core > solved && Term.postponed e.core <> [] then
    Metas.finish_declaration ~defer:true e (Term.meta_count e.core)

(* Elaborate a signature in the section context and return its type over that
   context. The generalizable variables it mentions are metavariables while
   it is elaborated; those that are left become hidden arguments.

   A type signature is checked in compile-time mode, except, without K, the
   type of a constructor or a field ([compile_time] false). [sorts]: the sort
   of the type is wanted, as for a record's field. *)
let signature ?(sorts = false) ?(compile_time = true) ?variable ?constructor
    (e : Session.state) (ctx : Session.ctx) (type_ : Parse.expr) =
  let enclosing = e.generalizing in
  let g = new_scope ~mark:(Term.meta_count e.core) ctx type_.first in
  e.generalizing <- Some g;
  let unused = e.sorts_unused in
  e.sorts_unused <- not sorts;
  let constructors = e.constructor_obligations in
  let instances = e.instance_obligations in
  let term, sort =
    Session.erased_position e compile_time (fun () ->
        check_signature_type e ctx ~sorts ~variable type_)
  in
  e.sorts_unused <- unused;
  settle_signature e ctx g ~constructor ~constructors ~instances term;
  e.generalizing <- enclosing;
  Option.iter (fun name -> variable_parameters e g g.mark name term) variable;
  Independence.resolve e ctx g;
  (* A solved dependency can expose a fresh index. In [W (lam t)] the
     type of [t] fixes its length to [suc ?n]. Inherit [?n] before the
     constructor target fixes it to the parameter of [W]. *)
  Projections.projected_carrier e ctx g;
  if g.created <> [] then inherit_open_metas e ctx g;
  Option.iter (constrain_constructor e ctx g term) constructor;
  Written.check_written_variables e ~constructor:(Option.is_some constructor) g;
  match g.created with
  | [] -> (term, sort, 0)
  | _ ->
      let term, count = generalize_variables e ctx g term in
      (term, sort, count)
