let share_annotation = Expression_context.share_annotation
let clause_operand = Expression_waiting.clause_operand

(* Whether the sort of a domain can be Prop, LevelUniv or IUniv. *)
let has_other_sorts (e : Session.state) =
  Options.prop e.options || e.core.level_universe
  || Options.cubical e.options <> `None

(* The sort of a domain that was left open until the codomain was checked. *)
let recovered_sort (e : Session.state) ctx name domain =
  (* The type of a projected domain can wait for the instance
     giving the receiver its carrier. Retry before introducing
     a fresh level which would escape the enclosing lambda. *)
  let inferred_type =
    match Session.type_of e ctx domain with
    | None
      when e.instance_obligations <> []
           && Options.cubical e.options <> `None
           && Option.is_none e.core.solution_trail
           && Metas.settle_instances e ->
        Metas.retry_equations e;
        Session.type_of e ctx domain
    | other -> other
  in
  match Option.map (Eval.force e.core) inferred_type with
  | Some (Term.VSort sort) -> sort
  | _ ->
      Term.set_origin e.core name;
      let sort = Term.VUniverse (Metas.fresh_universe_level e ctx) in
      Metas.expect_meta_type ~binder:true e ctx name domain (Term.VSort sort);
      sort

(* Pending equations from a nested quantifier can expose a rigid
   occurrence of this level. Replay them before strengthening
   would move the result level out of the binder's scope. *)
let settle_level_codomain (e : Session.state) ctx domain codomain_sort =
  if
    (not e.sorts_unused)
    && Term.postponed e.core <> []
    && (match Eval.force e.core domain with
       | Term.VDef (id, []) -> id = Term.level_type
       | _ -> false)
    && Session.open_codomain_level e ctx codomain_sort
  then Metas.settle_pending ~defer:true e

(* A binder's written type is checked in compile-time mode. *)
let rec annotation_type (rules : Expression_context.checker) e ctx annotation =
  Session.erased_position e true (fun () ->
      Session.eval e ctx (fst (check_type rules e ctx annotation)))

(* [A → B] without a name for the argument. [.A → B] is a function whose
   argument is irrelevant, [{A} → B] one whose argument is hidden,
   [{{A}} → B] one whose argument is an instance of
   [A], and [@0 A → B] one whose argument is erased: its domain is checked
   in compile-time mode. *)
and function_binder e depth count binder domain_sort codomain_sort =
  match (domain_sort, codomain_sort) with
  | Term.VUniverse d, Term.VUniverse c
    when Options.cubical e.Session.options <> `None -> (
      match (Eval.force e.core d, Eval.force e.core c) with
      | Term.VLevel (d, []), Term.VLevel (c, []) ->
          { binder with Term.transport_levels = Term.Closed_levels (d, c) }
      | d, c ->
          (* A nested arrow contributes a join. Its atoms must be available
             outside this Pi. Count the maxima and successors copied into
             each binder, including repeated joins in long arrow chains. *)
          let variable = function
            | Term.VRigid (i, []) -> i >= 0 && i < depth
            (* At the top level a generalized level has no arguments.
               Generalization abstracts the evidence along with the Pi. *)
            | Term.VFlex (id, []) -> (
                match e.generalizing with
                | Some g -> g.Session.outer.level = 0 && id >= g.mark
                | None -> false)
            (* A level inferred from a hidden argument can be waiting
               for its type obligation. Only copy its identity substitution
               on this context, or on the part of it that preceded the
               binders since entered, never an application to the Pi input. *)
            | Term.VFlex (id, (_ :: _ as spine))
              when depth < e.core.max_depth
                   && (not (Term.meta_frozen e.core id))
                   &&
                   match e.generalizing with
                   | Some g -> id >= g.Session.mark
                   | None -> true ->
                Term.charge e.core depth;
                let spine = Eval.observed_spine e.core spine in
                let size = List.length spine in
                size <= depth && Rename.full_context size spine
            | _ -> false
          in
          let available = function
            | Term.VLevel (constant, atoms) ->
                let rec fits remaining = function
                  | [] -> true
                  | (atom, offset) :: rest ->
                      remaining > offset && variable atom
                      &&
                      (Term.charge e.core (offset + 1);
                       fits (remaining - offset - 1) rest)
                in
                constant <= e.core.max_depth
                &&
                (Term.charge e.core constant;
                 fits (e.core.max_depth - constant) atoms)
            | value -> variable value
          in
          if available d && available c then
            (* Pending arrows insert [count] binders before this Pi. *)
            let line = Eval.quote e.core (depth + count) in
            {
              binder with
              Term.transport_levels = Term.Open_levels (line d, line c);
            }
          else binder)
  | _ -> binder

(* A nondependent arrow contributes a binder to the resulting Pi, but
   its codomain is checked outside that binder. Shift each component
   of a chain once, after checking it in the source context. *)
and under_arrows e ctx count term =
  if count = 0 || ctx.Context.level = 0 then term
  else
    Quotation.map_variables e.Session.core
      (fun bound index -> Term.var (bound + index + count))
      term

and arrow_type (rules : Expression_context.checker) e ctx count
    (expr : Parse.expr) ~erased ~flat (domain : Parse.expr) codomain =
  let domain, irrelevant =
    match domain.form with
    | Parse.Dot inner -> (inner, true)
    | _ -> (domain, false)
  in
  let domain, visibility =
    match domain.form with
    | Parse.Double_braces ({ form; _ } as inner)
      when match form with Parse.Named _ -> false | _ -> true ->
        (inner, Term.Instance)
    | Parse.Braces ({ form; _ } as inner)
      when match form with Parse.Named _ -> false | _ -> true ->
        (inner, Term.Implicit)
    | _ -> (domain, Term.Explicit)
  in
  let domain_term, domain_sort =
    let ctx = Context.argument_scope { (Term.explicit "_") with flat } ctx in
    Session.erased_position e erased (fun () -> check_type rules e ctx domain)
  in
  let domain_value = Session.eval e ctx domain_term in
  let irrelevant =
    irrelevant || Session.proposition_domain e ctx domain_sort domain_value
  in
  let binder =
    { (Term.explicit "_") with visibility; irrelevant; erased; flat }
  in
  let codomain_term, codomain_sort =
    arrow_tail rules e ctx (count + 1) codomain
  in
  let binder =
    function_binder e ctx.Context.level count binder domain_sort codomain_sort
  in
  ( Term.Pi (binder, under_arrows e ctx count domain_term, codomain_term),
    Metas.function_sort e ctx expr.first domain_sort codomain_sort )

and check_type rules e ctx expr = arrow_tail rules e ctx 0 expr

and arrow_tail rules e ctx count (expr : Parse.expr) =
  Term.set_origin e.Session.core expr.first;
  match expr.form with
  | Parse.Paren inner -> arrow_tail rules e ctx count inner
  | Parse.Erased_arrow (quantity, domain, codomain) ->
      (* [@ω A → B] is the plain arrow. *)
      let erased = Parse.is_erased (Some quantity) in
      let flat = Parse.is_flat (Some quantity) in
      arrow_type rules e ctx count expr ~erased ~flat domain codomain
  | Parse.Arrow (domain, codomain) ->
      arrow_type rules e ctx count expr ~erased:false ~flat:false domain
        codomain
  | _ when count > 0 ->
      let term, sort = check_type rules e ctx expr in
      (under_arrows e ctx count term, sort)
  | Parse.Pi (bindings, body) ->
      pi_type rules e ctx (Operators.lambda_names e bindings) body
  | _ -> (
      (* What is not a function type is a term; the sorts in it are used. *)
      let unused = e.sorts_unused in
      e.sorts_unused <- false;
      let term, type_ =
        if clause_operand expr then
          (* A lambda with clauses needs its whole type, which later
             operands can settle: checking against a type to be found
             lets it wait for them, as inference in order would not. *)
          let type_ = Session.eval e ctx (Session.fresh_meta e ctx) in
          let term = rules.check e ctx expr type_ in
          (term, type_)
        else
          let term, type_ = rules.infer e ctx expr in
          Heads.insert_implicit e ctx term type_
      in
      e.sorts_unused <- unused;
      match Eval.force e.core type_ with
      | Term.VSort sort -> (term, sort)
      | Term.VFlex _ ->
          let sort = Sizes.open_sort e (Metas.fresh_universe_level e ctx) in
          Session.unify e ctx expr.first type_ (Term.VSort sort);
          (term, sort)
      | other ->
          Session.fail e expr.first (Session.show e ctx other ^ " is not a sort")
      )

(* Agda's check of an instance binder's type ([getOutputTypeName]): under its
   hidden and instance binders it must end in a name or a variable, else
   instance search never uses it. *)
and instance_domain ?(parameter = false) e ctx (annotation : Parse.expr) domain
    =
  let rec instance_type_warning level type_ =
    match Eval.force e.Session.core type_ with
    | Term.VPi
        ({ Term.visibility = Term.Implicit | Term.Instance; _ }, _, closure) ->
        instance_type_warning (level + 1)
          (Eval.instantiate e.core closure (Term.VRigid (level, [])))
    | Term.VPi _ -> Some Warnings.InstanceArgWithExplicitArg
    | Term.VSort _ -> Some Warnings.InstanceNoOutputTypeName
    | Term.VDef _ | Term.VRigid _ -> None
    | _ when parameter ->
        Session.undecided e annotation.first InstanceArgWithExplicitArg;
        Session.undecided e annotation.first InstanceNoOutputTypeName;
        None
    | _ -> None
  in
  match instance_type_warning ctx.Context.level domain with
  | Some Warnings.InstanceArgWithExplicitArg ->
      Session.warn e annotation.first InstanceArgWithExplicitArg
        "Instance arguments with explicit arguments are never considered by \
         instance search, so having this instance argument has no effect."
  | Some warning ->
      Session.warn e annotation.first warning
        "Instance arguments whose type is not {Γ} → C, where C evaluates to a \
         postulated type, a parameter type or the name of a data or record \
         type, are never considered by instance search, so having this \
         instance argument has no effect."
  | None -> ()

(* The domain of a binder: its term, its sort unless it is still open, its
   value, and what the later binders of a group with one annotation share. *)
and binder_domain (rules : Expression_context.checker) ~shared e ctx
    (bound : Operators.bound_name) rest =
  (* One written hole covers the whole group. As with an omitted
     domain, its sort may be Prop, LevelUniv or IUniv. A use of the
     binder in the codomain can determine it, so recover the sort after
     checking the codomain. *)
  let open_domain () =
    let term = Session.fresh_meta e ctx in
    (term, None, Session.eval e ctx term)
  in
  match bound.annotation with
  | Some annotation ->
      let term, sort, domain =
        match shared with
        | Some (previous, (domain, sort)) when previous == annotation ->
            (Session.quote_type e ctx domain, sort, domain)
        | _ when has_other_sorts e && annotation.form = Parse.Underscore ->
            Term.set_origin e.core annotation.first;
            open_domain ()
        | _ ->
            let term, sort = check_type rules e ctx annotation in
            (term, Some sort, Session.eval e ctx term)
      in
      if bound.visibility = Term.Instance then
        instance_domain e ctx annotation domain;
      (term, sort, domain, share_annotation annotation (domain, sort) rest)
  | None when has_other_sorts e ->
      let term, sort, domain = open_domain () in
      (term, sort, domain, None)
  | None ->
      let sort = Sizes.open_sort e (Metas.fresh_universe_level e ctx) in
      let term =
        Metas.typed_meta ~unused_domain_sort:e.sorts_unused e ctx bound.token
          (Term.VSort sort)
      in
      (term, Some sort, Session.eval e ctx term, None)

and pi_type (rules : Expression_context.checker) ?(shared = None) e ctx names
    body =
  match names with
  | [] -> check_type rules e ctx body
  | (bound : Operators.bound_name) :: rest ->
      let { Operators.token = name; spelling; visibility; _ } = bound in
      Term.set_origin e.Session.core name;
      let erased = Parse.is_erased bound.quantity in
      let flat = Parse.is_flat bound.quantity in
      (* Agda's [checkTacticAttribute]: a tactic is checked against
         [Term → TC ⊤] before the domain, in the context of the binder. *)
      let tactic =
        Option.map
          (fun (tactic : Parse.expr) ->
            rules.check e ctx tactic
              (Session.eval e ctx (Quotation.tactic_type e tactic.first)))
          (Metas.hidden_tactic e visibility bound.tactic)
      in
      (* The domain of an erased argument is checked in compile-time mode. *)
      let domain_term, known_sort, domain, shared =
        let ctx = Context.argument_scope { (Term.explicit "") with flat } ctx in
        Session.erased_position e erased (fun () ->
            binder_domain rules ~shared e ctx bound rest)
      in
      let irrelevant =
        bound.irrelevant
        ||
        match known_sort with
        | Some sort -> Session.proposition_domain e ctx sort domain
        | None -> false
      in
      let label, pattern =
        match bound.pattern with
        | Some { Parse.form = Parse.Named (label, _); _ } ->
            (Session.text e label, None)
        | pattern -> (spelling, pattern)
      in
      let binder =
        {
          (Term.explicit label) with
          visibility;
          irrelevant;
          erased;
          flat;
          tactic;
        }
      in
      Metas.refuse_tactic_binder e name binder;
      let inner =
        Session.bind e ctx
          (if spelling = "_" then "" else spelling)
          binder domain
      in
      let check_codomain inner = pi_type rules ~shared e inner rest body in
      let codomain_term, codomain_sort =
        match pattern with
        | None -> check_codomain inner
        | Some pattern ->
            Binders.scoped_pattern e inner pattern domain check_codomain
      in
      settle_level_codomain e ctx domain codomain_sort;
      let domain_sort =
        match known_sort with
        | Some sort -> sort
        | None -> recovered_sort e ctx name domain
      in
      let binder =
        if
          Option.is_none known_sort && Options.prop e.options
          && Session.proposition_domain e ctx domain_sort domain
        then { binder with Term.irrelevant = true }
        else binder
      in
      let binder =
        function_binder e ctx.Context.level 0 binder domain_sort codomain_sort
      in
      ( Term.Pi (binder, domain_term, codomain_term),
        Metas.function_sort e ctx name domain_sort codomain_sort )
