let share_annotation, pending_interval_argument =
  Expression_context.(share_annotation, pending_interval_argument)

let path_boundary = Expression_systems.path_boundary

let postpone_lambda, clause_operand =
  Expression_waiting.(postpone_lambda, clause_operand)

(* Agda's [TacticAttributeNotAllowed]: only a function type's binders take
   a tactic. One on an explicit or instance binder is ignored first. *)
let rec refuse_tactic e visibility tactic =
  match Metas.hidden_tactic e visibility tactic with
  | None -> ()
  | Some (tactic : Parse.expr) ->
      Session.fail e tactic.first "The @tactic attribute is not allowed here"

and check_lambda (rules : Expression_context.checker) ?continuation
    ?(shared = None) e ctx token names body expected =
  match names with
  | [] -> (
      match continuation with
      | None -> rules.check e ctx body expected
      | Some rest -> rest ctx expected)
  | ( name,
      spelling,
      visibility,
      annotation,
      irrelevant,
      quantity,
      pattern,
      tactic )
    :: rest -> (
      refuse_tactic e visibility tactic;
      (* [λ {A = X} → …] binds the hidden argument named [A]. *)
      let argument, pattern =
        match pattern with
        | Some { Parse.form = Parse.Named (argument, _); _ } ->
            (Some (Session.text e argument), None)
        | _ -> (None, pattern)
      in
      let matches (binder : Term.binder) =
        binder.Term.visibility = visibility
        &&
        match argument with
        | None -> true
        | Some argument -> String.equal binder.name argument
      in
      match Eval.force e.Session.core expected with
      | Term.VPi (binder, domain, closure) ->
          if
            matches binder && Option.is_some quantity
            && Parse.is_erased quantity <> binder.erased
          then
            Session.fail e name
              (if binder.erased then
                 "[WrongQuantityInLambda] an unrestricted lambda binder cannot \
                  bind an erased argument"
               else
                 "[WrongQuantityInLambda] an erased lambda binder for an \
                  argument that is not erased")
          else if matches binder && irrelevant && not binder.Term.irrelevant
          then
            Session.fail e name
              "[WrongIrrelevanceInLambda] an irrelevant lambda binder cannot \
               bind a relevant argument"
          else if matches binder then (
            let shared =
              match annotation with
              | None -> None
              | Some annotation ->
                  let written =
                    match shared with
                    | Some (previous, written) when previous == annotation ->
                        written
                    | _ -> annotation_type rules e ctx annotation
                  in
                  Session.unify e ctx name written domain;
                  share_annotation annotation written rest
            in
            Sizes.require_inhabited_domain e ctx token domain;
            let inner =
              Session.bind e ctx
                (if spelling = "_" then "" else spelling)
                { binder with Term.name = spelling }
                domain
            in
            let expected =
              Eval.instantiate e.core closure
                (Term.VRigid (ctx.Context.level, []))
            in
            let term =
              match pattern with
              | None ->
                  check_lambda_tail rules ?continuation ~shared e inner token
                    rest body expected
              | Some pattern ->
                  if irrelevant || binder.irrelevant then
                    Session.unsupported e name
                      "an irrelevant pattern in a lambda binder";
                  Binders.scoped_pattern ~lambda:true e inner pattern domain
                    (fun inner ->
                      check_lambda rules ?continuation ~shared e inner token
                        rest body expected)
            in
            Term.Lam ({ binder with Term.name = spelling }, term))
          else if binder.visibility <> Term.Explicit then
            let inner = Session.bind e ctx "" binder domain in
            Term.Lam
              ( binder,
                check_lambda rules ?continuation ~shared e inner token names
                  body
                  (Eval.instantiate e.core closure
                     (Term.VRigid (ctx.level, []))) )
          else
            Session.fail e name
              "this binder is hidden but the expected argument is not"
      | Term.VBlocked (_, _, blocker)
        when blocker >= 0
             && (Instances.resolve_blocker e blocker
                || visibility = Term.Explicit
                   && Metas.function_clause e ctx blocker expected) ->
          check_lambda rules ?continuation ~shared e ctx token names body
            expected
      | Term.VFlex _ when Option.is_some argument ->
          Session.fail e name
            "a named lambda binder needs a known function type"
      | Term.VFlex _ as flexible -> (
          match
            Metas.refine_to_function e ctx name
              {
                Term.name = spelling;
                visibility;
                irrelevant = false;
                erased = Parse.is_erased quantity;
                tactic = None;
                transport_levels = Term.Unknown_levels;
              }
              flexible
          with
          | Some expected ->
              check_lambda rules ?continuation ~shared e ctx token names body
                expected
          | None ->
              Session.fail e name
                ("a lambda cannot have the type " ^ Session.show e ctx flexible)
          )
      | other when Session.path_type e other <> None ->
          let _, family, x, y = Option.get (Session.path_type e other) in
          if annotation <> None then
            Session.fail e name
              ("a lambda with a typed binder is a function, but the expected \
                type is the path type " ^ Session.show e ctx other);
          if
            visibility <> Term.Explicit
            || irrelevant || Option.is_some argument || Option.is_some pattern
          then
            Session.fail e name
              "a path lambda binds one explicit interval variable";
          let binder = { (Term.explicit spelling) with Term.name = spelling } in
          let inner =
            Session.bind e ctx
              (if spelling = "_" then "" else spelling)
              binder
              (Session.interval_type e name)
          in
          let target = Eval.apply e.core family (Term.VRigid (ctx.level, [])) in
          let body =
            check_lambda_tail rules ?continuation ~shared e inner token rest
              body target
          in
          path_boundary e ctx name family body x y;
          Term.Lam (binder, body)
      | other ->
          Session.fail e name
            ("a lambda cannot have the type " ^ Session.show e ctx other))

and check_lambda_tail (rules : Expression_context.checker) ?continuation ~shared
    e inner token rest body target =
  match rest with
  | (name, _, Term.Explicit, None, false, None, None, None) :: more
    when Options.cubical e.Session.options <> `None
         && Option.is_none continuation
         && (match Eval.force e.core target with
            | Term.VFlex _ -> true
            | t when more = [] && Option.is_some (Session.path_type e t) -> (
                (* A grouped [λ p i → f (p i)] needs the same check as
                   [λ p → λ i → f (p i)]. Its result is already a path,
                   but a later operand can decide whether [p] is one too. *)
                match body.form with
                | Parse.Raw_app ({ form = Parse.Ident; _ } :: args) ->
                    let pending =
                      pending_interval_argument e inner (Session.text e name)
                    in
                    pending body || List.exists pending args
                | _ -> false)
            | _ -> false)
         && List.for_all
              (fun binder ->
                Term.tick e.core;
                match binder with
                | _, _, Term.Explicit, None, false, None, None, None -> true
                | _ -> false)
              more ->
      (* Check [λ i j k → t] like [λ i → λ j k → t]. A later
         operand may determine the dimension of the entire tail. *)
      let binding : Parse.binding =
        {
          visibility = Explicit;
          names = name :: List.map (fun (n, _, _, _, _, _, _, _) -> n) more;
          type_ = None;
          irrelevant = false;
          erasure = None;
          tactic = None;
          pattern = None;
          local = None;
        }
      in
      let tail : Parse.expr =
        { first = name; last = body.last; form = Lambda ([ binding ], body) }
      in
      postpone_lambda e inner tail target
  | _ -> check_lambda rules ?continuation ~shared e inner token rest body target

(* A binder's written type is checked in compile-time mode. *)
and annotation_type rules e ctx annotation =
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
               on this outer context, never an application to the Pi input. *)
            | Term.VFlex (id, (_ :: _ as spine))
              when depth < e.core.max_depth
                   && (not (Term.meta_frozen e.core id))
                   &&
                   match e.generalizing with
                   | Some g -> id >= g.Session.mark
                   | None -> true ->
                Term.charge e.core depth;
                Rename.full_context depth (Eval.observed_spine e.core spine)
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

and arrow_type rules e ctx count (expr : Parse.expr) ~erased
    (domain : Parse.expr) codomain =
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
    Session.erased_position e erased (fun () -> check_type rules e ctx domain)
  in
  let domain_value = Session.eval e ctx domain_term in
  let irrelevant =
    irrelevant || Session.proposition_domain e ctx domain_sort domain_value
  in
  let binder = { (Term.explicit "_") with visibility; irrelevant; erased } in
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
      arrow_type rules e ctx count expr ~erased domain codomain
  | Parse.Arrow (domain, codomain) ->
      arrow_type rules e ctx count expr ~erased:false domain codomain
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

and pi_type rules ?(shared = None) e ctx names body =
  match names with
  | [] -> check_type rules e ctx body
  | ( name,
      spelling,
      visibility,
      annotation,
      irrelevant,
      quantity,
      pattern,
      tactic )
    :: rest ->
      Term.set_origin e.Session.core name;
      let erased = Parse.is_erased quantity in
      (* Agda's [checkTacticAttribute]: a tactic is checked against
         [Term → TC ⊤] before the domain, in the context of the binder. *)
      let tactic =
        Option.map
          (fun (tactic : Parse.expr) ->
            rules.check e ctx tactic
              (Session.eval e ctx (Quotation.tactic_type e tactic.first)))
          (Metas.hidden_tactic e visibility tactic)
      in
      let domain_term, domain_sort, domain, shared =
        (* The domain of an erased argument is checked in compile-time mode. *)
        Session.erased_position e erased @@ fun () ->
        match annotation with
        | Some annotation ->
            let term, sort, domain =
              match shared with
              | Some (previous, (domain, sort)) when previous == annotation ->
                  (Session.quote e ctx domain, sort, domain)
              (* One written hole covers the whole group. As with an omitted
                 domain, its sort may be Prop, LevelUniv or IUniv. Recover the
                 sort after checking the codomain below. *)
              | _
                when (Options.prop e.options || e.core.level_universe
                     || Options.cubical e.options <> `None)
                     && annotation.Parse.form = Parse.Underscore ->
                  Term.set_origin e.core annotation.first;
                  let term = Session.fresh_meta e ctx in
                  (term, None, Session.eval e ctx term)
              | _ ->
                  let term, sort = check_type rules e ctx annotation in
                  (term, Some sort, Session.eval e ctx term)
            in
            if visibility = Term.Instance then
              instance_domain e ctx annotation domain;
            (term, sort, domain, share_annotation annotation (domain, sort) rest)
        | None
          when Options.prop e.options || e.core.level_universe
               || Options.cubical e.options <> `None ->
            (* A use of the binder in the codomain can determine its domain
               to be a proposition, Level or the interval. *)
            let term = Session.fresh_meta e ctx in
            (term, None, Session.eval e ctx term, None)
        | None ->
            let sort = Sizes.open_sort e (Metas.fresh_universe_level e ctx) in
            let term =
              Metas.typed_meta ~unused_domain_sort:e.sorts_unused e ctx name
                (Term.VSort sort)
            in
            (term, Some sort, Session.eval e ctx term, None)
      in
      let irrelevant =
        irrelevant
        ||
        match domain_sort with
        | Some sort -> Session.proposition_domain e ctx sort domain
        | None -> false
      in
      let label, pattern =
        match pattern with
        | Some { Parse.form = Parse.Named (label, _); _ } ->
            (Session.text e label, None)
        | _ -> (spelling, pattern)
      in
      let binder =
        { (Term.explicit label) with visibility; irrelevant; erased; tactic }
      in
      Metas.refuse_tactic_binder e name binder;
      let inner =
        Session.bind e ctx
          (if spelling = "_" then "" else spelling)
          binder domain
      in
      let codomain_term, codomain_sort =
        match pattern with
        | None -> pi_type rules ~shared e inner rest body
        | Some pattern ->
            Binders.scoped_pattern e inner pattern domain (fun inner ->
                pi_type rules ~shared e inner rest body)
      in
      (* Pending equations from a nested quantifier can expose a rigid
         occurrence of this level. Replay them before strengthening
         would move the result level out of the binder's scope. *)
      if
        (not e.sorts_unused)
        && Term.postponed e.core <> []
        && (match Eval.force e.core domain with
           | Term.VDef (id, []) -> id = Term.level_type
           | _ -> false)
        && Session.open_codomain_level e ctx codomain_sort
      then Metas.settle_pending ~defer:true e;
      let inferred = Option.is_none domain_sort in
      let domain_sort =
        match domain_sort with
        | Some sort -> sort
        | None -> (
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
                Metas.expect_meta_type ~binder:true e ctx name domain
                  (Term.VSort sort);
                sort)
      in
      let binder =
        if
          inferred && Options.prop e.options
          && Session.proposition_domain e ctx domain_sort domain
        then { binder with Term.irrelevant = true }
        else binder
      in
      let binder =
        function_binder e ctx.Context.level 0 binder domain_sort codomain_sort
      in
      ( Term.Pi (binder, domain_term, codomain_term),
        Metas.function_sort e ctx name domain_sort codomain_sort )

and infer_lambda (rules : Expression_context.checker) ?(shared = None) e ctx
    token names body =
  match names with
  | [] -> (
      (* Agda checks the body against a new metavariable, which inserts the
         trailing hidden and instance arguments of a name or application. *)
      let term, type_ = rules.infer e ctx body in
      match body.form with
      | Parse.Ident | Parse.Raw_app _ -> Heads.insert_implicit e ctx term type_
      | _ -> (term, type_))
  | ( name,
      spelling,
      visibility,
      annotation,
      irrelevant,
      quantity,
      pattern,
      tactic )
    :: rest ->
      refuse_tactic e visibility tactic;
      Term.set_origin e.Session.core name;
      let domain, shared =
        match annotation with
        | Some annotation ->
            let domain =
              match shared with
              | Some (previous, domain) when previous == annotation -> domain
              | _ -> annotation_type rules e ctx annotation
            in
            (domain, share_annotation annotation domain rest)
        | None -> (Session.eval e ctx (Context.fresh_meta e.core ctx), None)
      in
      Sizes.require_inhabited_domain e ctx token domain;
      let binder =
        {
          (Term.explicit spelling) with
          visibility;
          irrelevant;
          erased = Parse.is_erased quantity;
        }
      in
      let inner =
        Session.bind e ctx
          (if spelling = "_" then "" else spelling)
          binder domain
      in
      (* [λ {A = X} → …] binds [X] for the hidden argument named [A]. *)
      let binder, pattern =
        match pattern with
        | Some { Parse.form = Parse.Named (argument, _); _ } ->
            ({ binder with Term.name = Session.text e argument }, None)
        | _ -> (binder, pattern)
      in
      let body_term, body_type =
        match pattern with
        | None -> infer_lambda rules ~shared e inner token rest body
        | Some pattern ->
            if binder.irrelevant then
              Session.unsupported e name
                "an irrelevant pattern in a lambda binder";
            Binders.scoped_pattern ~lambda:true e inner pattern domain
              (fun inner -> infer_lambda rules ~shared e inner token rest body)
      in
      ( Term.Lam (binder, body_term),
        Term.VPi
          ( binder,
            domain,
            {
              Term.env = ctx.Context.env;
              body = Binders.lambda_codomain e inner body_type;
            } ) )

(* Infer a transported lambda before inserting hidden arguments. *)
let check_operand (rules : Expression_context.checker) (e : Session.state) ctx
    tree expected =
  let hidden (expr : Parse.expr) =
    match expr.form with
    | Parse.Paren
        { form = Parse.Lambda ({ visibility = Implicit; _ } :: _, _); _ } ->
        true
    | _ -> false
  in
  let transport = function
    | Mixfix.Leaf { Parse.form = Parse.Paren call; _ } -> (
        match call.form with
        | Parse.Raw_app
            [ { form = Parse.Ident; _ }; { form = Parse.Underscore; _ }; _; fn ]
          ->
            hidden fn
        | _ -> false)
    | Mixfix.Apply
        ( Mixfix.Leaf { form = Parse.Ident; _ },
          [ Mixfix.Leaf { form = Parse.Underscore; _ }; _; Mixfix.Leaf fn ] ) ->
        hidden fn
    | _ -> false
  in
  let implicit = function
    | Term.VPi ({ visibility = Term.Implicit; _ }, _, _) -> true
    | _ -> false
  in
  if transport tree && implicit (Eval.force e.core expected) then (
    let term, inferred = rules.infer_tree e ctx tree in
    Session.unify e ctx (Operators.tree_token e tree) inferred expected;
    term)
  else
    match Heads.pending_macro e ctx tree expected with
    | Some atom -> postpone_lambda ~tree e ctx atom expected
    | None -> rules.check_tree ~as_operand:true e ctx tree expected
