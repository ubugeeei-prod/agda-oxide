module Values = Reflection_values
module Queries = Reflection_queries
module Declarations = Reflection_declarations

(* Reading back an instance can collapse [suc zero] and [1] into
   the same number. Hide the entire reflected [Term] for each such
   literal. The interpreter can unquote the closed natural at its
   checked type, but cannot distinguish the two spellings. *)
let withhold_numbers (r : Values.run) ctx source =
  let e = r.e and kit = r.kit in
  let ty = lazy (Term.VDef (Values.need e r.token "NATURAL", [])) in
  let rec visit term =
    Term.tick e.core;
    match term with
    | Term.App
        ( Term.Con lit,
          Term.App (Term.Con nat, Term.Lit ((Term.Nat _ | Term.Wide_nat _) as n))
        )
      when lit = kit.lit && nat = kit.literal_nat ->
        Session.quote e ctx (Values.withhold r ctx (Term.VLit n) ty)
    | Term.App (head, arg) ->
        let depth = Term.depth e.core in
        Term.enter e.core;
        let result = Term.App (visit head, visit arg) in
        Term.restore_depth e.core depth;
        result
    | _ -> term
  in
  visit source

(* A checked instance can contain a lambda with an opaque body. Expose
   the binder, but only replay the body under that same telescope. *)
let instance_term (r : Values.run) (ctx : Session.ctx) kit term ty =
  let e = r.e in
  let reflect source expected =
    Quotation.reflect_tc_term ~operand:true e ctx kit source (lazy expected)
  in
  match reflect term ty with
  | Some _ as found -> found
  | None -> (
      let exception Unavailable in
      let core = e.core in
      let argument source domain =
        match reflect source domain with
        | Some t -> t
        | None -> (
            match (source, Eval.force core domain) with
            | Term.Lam (written, body), Term.VPi (binder, input, result)
              when (not (binder.erased || binder.irrelevant))
                   && (not (Quotation.contains_stand_in core body))
                   && not (Instances.exists_meta (fun _ -> true) body) ->
                let binder = { binder with Term.name = written.name } in
                let scope = Session.bind e ctx binder.name binder input in
                let value = Session.eval e scope body in
                let codomain =
                  lazy
                    (Eval.instantiate core result (Term.VRigid (ctx.level, [])))
                in
                let opaque =
                  Values.withhold_as (Values.Instance_body scope) r scope value
                    codomain
                in
                let visibility =
                  match binder.visibility with
                  | Term.Explicit -> kit.visible
                  | Term.Implicit -> kit.hidden
                  | Term.Instance -> kit.instance
                in
                Quotation.construct kit.lam
                  [
                    Term.Con visibility;
                    Quotation.abstraction kit binder
                      (Session.quote e scope opaque);
                  ]
            | _ -> raise Unavailable)
      in
      let rec go acc type_ = function
        | [] -> List.rev acc
        | arg :: rest -> (
            Term.tick core;
            match Eval.force core type_ with
            | Term.VPi (binder, domain, next) ->
                let quoted = Quotation.arg kit binder (argument arg domain) in
                go (quoted :: acc)
                  (Eval.instantiate core next (Session.eval e ctx arg))
                  rest
            | _ -> raise Unavailable)
      in
      match Term.spine_view [] term with
      | Term.Def id, args
        when id >= 0 && ctx.env == r.origin.env && r.kit.order = None
             && r.inserted = [] && r.clause = None
             && (not (Session.Ids.mem e.session.fields id))
             && Quotation.free_parameters e kit id = 0
             && Option.is_some
                  (reflect (Term.Def id) (Term.global core id).type_value) -> (
          match go [] (Term.global core id).type_value args with
          | quoted ->
              Some
                (Quotation.construct kit.def
                   [
                     Term.Lit (Term.Name (Term.Defined_name id));
                     Quotation.list kit quoted;
                   ])
          | exception Unavailable -> None)
      | _ -> None)

(* Reconstruct the hidden parameters of a constructor checked against
   a written datatype. Preserve unreduced arguments, including through
   a transparent definition with a single unsplit body. *)
let reconstructed (r : Values.run) (ctx : Session.ctx) term ty =
  let e = r.e in
  let core = e.core and kit = r.kit in
  let refuse () =
    Session.unsupported e r.token "reconstructing this constructor"
  in
  let view arg = Values.view r (Eval.force_operand core arg) in
  let supplied =
    match Values.view r term with
    | Term.VCon (tag, [ name; args ]) when tag = kit.con ->
        (* A speculative constructor check may not introduce field holes. *)
        (if r.speculating then
           match
             (Term.global core (Values.name r (Eval.force_operand core name)))
               .definition
           with
           | Term.Constructor info when info.fields = 0 -> ()
           | _ -> refuse ());
        Values.items r (Eval.force_operand core args)
    | _ -> refuse ()
  in
  let unknown arg =
    match Values.view r arg with
    | Term.VCon (tag, [ _; t ]) when tag = kit.arg -> (
        match view t with Term.VCon (id, []) -> id = kit.unknown | _ -> false)
    | _ -> false
  in
  if not (List.for_all unknown supplied) then refuse ();
  (* An inferred hole can still rule out a nullary constructor inside
     catchTC. Never expose the withheld type or reconstruct from it. *)
  let visible = Queries.can_reflect r ty in
  (if not visible then
     match Values.view r ty with
     | Term.VDef (id, [ Term.EApp key ])
       when id = Term.erased && r.speculating && r.handled -> (
         match Eval.force_operand core key with
         | Term.VLit (Term.Metavariable k) -> (
             match Hashtbl.find_opt r.stand_ins k with
             | Some (_, _, level, Values.Inferred_hole) when level = ctx.level
               ->
                 ()
             | _ -> refuse ())
         | _ -> refuse ())
     | _ -> refuse ());
  let source = fst (Reflected_terms.type_of r ctx ty) in
  let expected = Session.eval e ctx source in
  let first = Term.meta_count core in
  let checked = Reflected_terms.unreflect r ctx term expected in
  if not visible then refuse ();
  let substitute = Quotation.substitute ~lambda_annotations:true core in
  let instantiated t = Unify.instantiate_solved core ctx.level t in
  (* Ordinary quotation drops constructor and projection parameters.
     Reuse it only when the nested terms have none to reconstruct. *)
  let rec direct term =
    Term.tick core;
    let depth = Term.depth core in
    Term.enter core;
    let result =
      match term with
      | Term.App (fn, arg) -> direct fn && direct arg
      | Term.Lam (_, body) -> direct body
      | Term.Def id ->
          id >= 0
          && (not (Session.Ids.mem e.session.fields id))
          && Quotation.free_parameters e kit id = 0
      | Term.Con id -> id >= 0 && (Term.constructor_info core id).parameters = 0
      | Term.Var _ | Term.Lit _ -> true
      | _ -> false
    in
    Term.restore_depth core depth;
    result
  in
  let rec parameters fuel data count source =
    Term.tick core;
    match Term.spine_view [] source with
    | Term.Def owner, args
      when owner = data && List.compare_length_with args count >= 0 ->
        Context.take count args
    | Term.Def fn, args when fuel > 0 -> (
        match
          Reflected_clauses.restricted_clause ~alias:true e ctx.level [] fn args
        with
        | Some direct -> parameters (fuel - 1) data count direct
        | None -> refuse ())
    | _ -> refuse ()
  in
  match (Term.spine_view [] checked, Eval.force core expected) with
  | (Term.Con id, fields), Term.VDef (data, spine) when id >= 0 && data >= 0 ->
      let info = Term.constructor_info core id in
      if
        info.datatype <> data
        || Quotation.free_parameters e kit id <> 0
        || List.compare_length_with fields info.fields <> 0
        || List.compare_length_with supplied (info.parameters + info.fields)
           <> 0
        || Term.rewrite_rules_for core id <> []
      then refuse ();
      let params = parameters 2 data info.parameters (instantiated source) in
      let actual =
        Context.take info.parameters (Session.arguments_of_spine e spine)
      in
      if
        List.compare_lengths params actual <> 0
        || not
             (List.for_all2
                (fun written value ->
                  direct written
                  && Unify.convertible core ctx.level
                       (Session.eval e ctx written)
                       value)
                params actual)
      then refuse ();
      let rec args previous sig_ params fields acc =
        Term.tick core;
        match sig_ with
        | Term.Pi (binder, raw, body)
          when (not (binder.erased || binder.irrelevant))
               && binder.visibility <> Term.Instance -> (
            let domain = substitute previous raw in
            let domain =
              match domain with
              | Term.App (Term.Lam (_, body), arg) -> substitute [ arg ] body
              | _ -> domain
            in
            let ty = Session.eval e ctx domain in
            let append term rest fields t =
              args (term :: previous) body rest fields
                (Quotation.arg kit binder t :: acc)
            in
            match (params, fields) with
            | p :: rest, _ -> (
                match Quotation.reflect_tc_term e ctx kit p (lazy ty) with
                | Some t -> append p rest fields t
                | None -> refuse ())
            | [], f :: rest -> (
                match Term.spine_view [] f with
                | Term.Meta k, _
                  when k >= first && not (Term.meta_solved core k) ->
                    let reflected =
                      Reflection_holes.local_hole r ctx f ty (Some domain)
                    in
                    append f [] rest (Session.quote e ctx reflected)
                | _ -> refuse ())
            | _ -> refuse ())
        | _ when params = [] && fields = [] -> List.rev acc
        | _ -> refuse ()
      in
      let arguments = args [] (Term.global core id).type_ params fields [] in
      let head = Term.Lit (Term.Name (Term.Defined_name id)) in
      Session.eval e ctx
        (Quotation.construct kit.con [ head; Quotation.list kit arguments ])
  | _ -> refuse ()

(* The only supported reconstruction is checkType on a constructor.
   A caller may surround this operation with inert normalisation and
   reduction settings. Reject every other computation. *)
let reconstruct (r : Values.run) ctx flag computation =
  let e = r.e in
  let refuse () =
    Session.unsupported e r.token "this withReconstructed computation"
  in
  let rec inspect fuel value =
    Term.tick e.core;
    if fuel <= 0 then refuse ()
    else
      match Eval.force e.core value with
      | Term.VDef (id, spine) -> (
          match (List.assoc_opt id r.operations, Values.arguments r spine) with
          | Some "AGDATCMWITHNORMALISATION", [ _; _; n; next ]
            when not (Queries.boolean r n) ->
              inspect (fuel - 1) next
          | Some "AGDATCMWITHREDUCEDEFS", [ _; _; opts; next ]
            when Declarations.exclusions r opts = Values.No_exclusions ->
              inspect (fuel - 1) next
          | Some "AGDATCMCHECKTYPE", [ term; ty ] -> reconstructed r ctx term ty
          | _ -> refuse ())
      | _ -> refuse ()
  in
  if
    (not (Queries.boolean r flag))
    || r.excluded <> Values.No_exclusions
    || !(r.normalising) || r.inserted <> [] || r.clause <> None
    || r.kit.order <> None
    || ctx.Context.env != r.origin.env
  then refuse ();
  inspect 3 computation

let rec plain e = function
  | Term.Pi (_, domain, body) ->
      Term.tick e.Session.core;
      let depth = Term.depth e.core in
      Term.enter e.core;
      let simple = plain e domain && plain e body in
      Term.restore_depth e.core depth;
      simple
  | Term.Def head when head >= 0 -> Option.is_some (Session.datatype_of e head)
  | _ -> false

let closed (r : Values.run) ctx checked value sort ~normalising =
  let e = r.e in
  let written =
    if normalising || r.excluded <> Values.No_exclusions then None
    else
      match checked with
      | Term.Pi _ when plain e checked -> (
          match Session.quote e ctx value with
          | Term.Sort (Term.Universe _) as ty ->
              Quotation.reflect_tc_term e ctx r.kit ty sort
          | _ -> None)
      | Term.Con id when id >= 0 -> (
          match (Term.global e.core id).type_ with
          | Term.Def _ as ty
            when plain e ty
                 && Unify.convertible e.core ctx.level (Session.eval e ctx ty)
                      value ->
              Quotation.reflect_tc_term e ctx r.kit ty sort
          | _ -> None)
      | _ -> None
  in
  match written with
  | Some term -> Session.eval e ctx term
  | None -> Queries.quote_value r ctx ~normalising value sort

(* Recover the checked domain before unfolding aliases. getContext
   sees only preceding binders, inferType sees all direct slots. *)
let direct (r : Values.run) (ctx : Session.ctx) slot scope value sort =
  let e = r.e in
  let core = e.core in
  match e.clause_source with
  | This ({ rows = row :: _; _ } as p)
    when r.excluded = Values.No_exclusions
         && r.kit.order = None && r.clause = None && r.inserted = []
         && e.instance_obligations = []
         && p.owner >= 0 && p.flexible = 0 && p.boundaries = []
         && p.ctx.env == ctx.env && r.origin.env == ctx.env && slot >= 0
         && Reflection_checks.direct_goal r ctx p.target
         && slot < ctx.level
         && Option.fold ~none:false
              ~some:(fun (expr : Parse.expr) -> expr.first = r.token)
              row.rhs.node.body
         && Reflected_clauses.direct_slots p
         && Quotation.variable_slot core ctx.level ctx.env (ctx.level - 1 - slot)
    -> (
      let signature = (Term.global core p.owner).type_ in
      match Quotation.signature_in_context core scope slot signature with
      | Some (Term.Pi (_, domain, _))
        when plain e domain
             && Unify.convertible core scope.level
                  (Session.eval e scope domain)
                  value ->
          Quotation.reflect_tc_term e scope r.kit domain sort
      | _ -> None)
  | _ -> None

(* For dependent products preserve the checked arguments before any
   reduction. Substitute only rigid variables and datatype applications
   to those variables, then verify conversion against the inferred type. *)
let signature (r : Values.run) (ctx : Session.ctx) checked value sort =
  let core = r.e.core in
  let head, inputs = Term.spine_view [] checked in
  let rigid = function
    | Term.Var i when i < ctx.level && i >= 0 ->
        Quotation.variable_slot core ctx.level ctx.env i
    | _ -> false
  in
  let written arg =
    Term.tick core;
    match Term.spine_view [] arg with
    | Term.Def id, (_ :: _ as args)
      when id >= 0 && Option.is_some (Session.datatype_of r.e id) ->
        List.for_all rigid args
    | _ -> rigid arg
  in
  let receiver_type arg =
    Reflection_holes.receiver_type core ~level:ctx.level ~rigid arg
  in
  let field supplied result =
    match (head, List.rev inputs) with
    | Term.Def id, arg :: params
      when r.origin.level = 0
           && r.excluded = Values.No_exclusions
           && r.kit.order = None && r.clause = None -> (
        match
          (Session.Ids.find_opt r.e.session.fields id, receiver_type arg)
        with
        | Some (record, _), Some ty
          when supplied = (Term.datatype_info core record).parameters + 1 -> (
            match Term.spine_view [] ty with
            | Term.Def data, actual
              when record = data
                   && List.length actual = List.length params
                   && List.for_all2
                        (fun a b ->
                          Unify.convertible core ctx.level
                            (Session.eval r.e ctx a) (Session.eval r.e ctx b))
                        (List.rev params) actual ->
                let source =
                  Quotation.substitute ~lambda_annotations:true core
                    (arg :: List.rev actual) result
                in
                if
                  Unify.convertible core ctx.level
                    (Session.eval r.e ctx source)
                    value
                then Quotation.reflect_tc_term r.e ctx r.kit source sort
                else None
            | _ -> None)
        | _ -> None)
    | _ -> None
  in
  let rec apply supplied arguments signature =
    Term.tick core;
    match (arguments, signature) with
    | [], Term.Def id
      when supplied > 0 && id >= 0
           && r.excluded = Values.No_exclusions
           && Option.is_some (Session.datatype_of r.e id) ->
        Quotation.reflect_tc_term r.e ctx r.kit signature sort
    | [], Term.Pi _ when not (Term.free_in_prefix supplied signature) ->
        Quotation.reflect_tc_term r.e ctx r.kit signature sort
    | [], Term.Pi _
      when r.excluded = Values.No_exclusions
           && r.kit.order = None && r.inserted = [] && r.clause = None
           && r.origin.env == ctx.env
           && List.for_all written inputs ->
        let result =
          Quotation.substitute ~lambda_annotations:true core (List.rev inputs)
            signature
        in
        if Unify.convertible core ctx.level (Session.eval r.e ctx result) value
        then Quotation.reflect_tc_term r.e ctx r.kit result sort
        else None
    | [], _ when supplied > 0 -> field supplied signature
    | _ :: rest, Term.Pi (_, _, body) -> apply (supplied + 1) rest body
    | _ -> None
  in
  match (head, inputs) with
  | Term.Def id, arguments when id <> Term.erased -> (
      let signature = (Term.global core id).Term.type_ in
      match (arguments, signature) with
      | [], Term.Sort (Term.Universe _)
        when id >= 0
             && r.excluded = Values.No_exclusions
             && Option.is_some (Session.datatype_of r.e id) ->
          Quotation.reflect_tc_term r.e ctx r.kit signature sort
      | [], Term.App _ ->
          Reflection_checks.global_equality r ctx id signature value sort
      | _ -> apply 0 arguments (Unify.instantiate_solved core 0 signature))
  | _ -> None

let hole (r : Values.run) (ctx : Session.ctx) checked value sort =
  let fallback () = Reflection_checks.clause_type r ctx checked value sort in
  match Term.spine_view [] checked with
  | Term.Meta id, _ when r.excluded = Values.No_exclusions -> (
      match Session.Generated.find_opt id !(r.holes) with
      | Some (original, _, scope, Some source)
        when original == checked
             && (not (Term.meta_solved r.e.core id))
             && scope.level = ctx.level
             && Unify.convertible r.e.core ctx.level
                  (Session.eval r.e ctx source)
                  value -> (
          match Quotation.reflect_tc_term r.e ctx r.kit source sort with
          | Some _ as term -> term
          | None -> (
              (* The carrier of two constructor endpoints can still
                 contain a fresh parameter. Keep the checked fields
                 available while withholding incomplete arguments. *)
              let constructor t =
                match Term.spine_view [] t with
                | Term.Con _, _ -> true
                | _ -> false
              in
              match Term.spine_view [] source with
              | Term.Def id, [ _; _; x; y ]
                when Session.builtin r.e "EQUALITY" = Some id
                     && r.origin.env == ctx.env
                     && r.excluded = Values.No_exclusions
                     && (not (Eval.rewriting_active r.e.core))
                     && constructor x && constructor y ->
                  let withhold v t =
                    Session.quote r.e ctx (Values.withhold r ctx v (lazy t))
                  in
                  Quotation.reflect_fields r.e ctx r.kit r.token ~withhold
                    ~domain:true source (Lazy.force sort)
              | _ -> None))
      | _ -> fallback ())
  | _ -> fallback ()

let inferred (r : Values.run) (ctx : Session.ctx) checked value sort =
  let written =
    match checked with
    | Term.Var index -> direct r ctx (ctx.level - 1 - index) ctx value sort
    | _ -> None
  in
  match written with
  | Some _ -> written
  | None -> Reflection_checks.clause_type r ctx checked value sort

(* Reordered entries need the full environment but only their own
   prefix of the reflected telescope. Withhold escaping domains when
   that order is unavailable. *)
let context (r : Values.run) (ctx : Session.ctx) =
  let e = r.e in
  let pair = Declarations.sigma_pair r in
  let entry slot (binder : Term.binder) type_ =
    Term.tick e.core;
    let name = if binder.name = "" then "_" else binder.name in
    let type_ = Lazy.force type_ in
    let inner = Context.truncate ctx slot in
    let value = Session.eval e inner type_ in
    let normalising =
      r.excluded = Values.No_exclusions
      && !(r.normalising)
      && Queries.can_reflect r value
    in
    let domain =
      match r.kit.order with
      | Some order -> (
          let kit =
            {
              r.kit with
              order = Some { order with prefix = order.ranks.(slot) };
            }
          in
          match
            if normalising then
              Quotation.reflect_normal_form e ctx kit value
                (lazy (Queries.sort_of r ctx value))
            else None
          with
          | Some term -> term
          | None -> Eval.quote e.core ctx.level (Values.withheld_value r))
      | None -> (
          let escapes = ref false in
          Context.iter_free_levels ctx.level
            (fun i -> if i >= slot then escapes := true)
            (Eval.quote e.core ctx.level value);
          if !escapes then Eval.quote e.core ctx.level (Values.withheld_value r)
          else
            let sort = lazy (Queries.reflected_sort r inner type_) in
            let written =
              if !(r.normalising) then None
              else
                match
                  Reflection_checks.parameter_domain r ctx slot inner value sort
                with
                | Some _ as term -> term
                | None -> direct r ctx slot inner value sort
            in
            match written with
            | Some term -> term
            | None ->
                Eval.quote e.core ctx.level
                  (Queries.quote_value r inner ~normalising value sort))
    in
    Quotation.construct pair
      [ Term.Lit (Term.text name); Quotation.arg r.kit binder domain ]
  in
  Quotation.list r.kit (Values.context_entries r ctx entry)

(* A proper projection can reduce to a literal, a bound variable, or a
   path proof applied to atoms. In those cases weak head reduction also
   determines the syntax of each argument without normalising a redex. *)
let reduced_head (r : Values.run) ctx checked value type_ =
  let e = r.e in
  let core = e.core in
  let field term =
    match Term.spine_view [] term with
    | Term.Def id, _ | Term.Proj (_, _, id), _ ->
        Session.Ids.mem e.session.fields id
    | _ -> false
  in
  let atom = function
    | Term.VLit (Term.Nat _) | Term.VCon (_, []) -> true
    | Term.VRigid (slot, []) when slot >= 0 && slot < ctx.Context.level ->
        Quotation.variable_slot core ctx.level ctx.env (ctx.level - 1 - slot)
    | _ -> false
  in
  let rec simple nested = function
    | Term.EProj _ -> false
    | Term.EApp arg -> (
        Term.tick core;
        match Eval.force_operand core arg with
        | Term.VLevel (_, []) | Term.VDef (_, []) -> true
        | Term.VDef (id, args) when id >= 0 && not nested ->
            List.for_all (simple true) args
        | Term.VLam (_, family) when not nested -> (
            match
              Eval.instantiate core family (Term.VRigid (ctx.level, []))
            with
            | Term.VDef (id, []) -> id >= 0
            | _ -> false)
        | v -> atom v)
  in
  match Declarations.reduced_head r ctx checked value type_ with
  | Some _ as head -> head
  | None
    when r.excluded = Values.No_exclusions
         && (not (Eval.rewriting_active core))
         &&
         match checked with
         | Some term -> (
             match Term.spine_view [] term with
             | Term.Meta id, _ ->
                 Session.Generated.mem id !(r.holes) && Term.meta_solved core id
             | _ -> false)
         | None -> false -> (
      (* A solved hole with a nullary constructor has no argument syntax
         left for weak head reduction to preserve. *)
      match Eval.force core value with
      | Term.VCon (id, []) -> (
          match (Term.global core id).definition with
          | Term.Constructor info when info.fields = 0 ->
              Option.map (Session.eval e ctx)
                (Quotation.reflect_tc_term e ctx r.kit (Term.Con id) type_)
          | _ -> None)
      | _ -> None)
  | None
    when r.excluded = Values.No_exclusions
         && r.kit.order = None
         && (not (Eval.rewriting_active core))
         && Option.fold ~none:false ~some:field checked ->
      let head = Eval.force core value in
      let ready =
        match head with
        | Term.VDef (id, spine) when id >= 0 ->
            Option.is_some (Session.path_type e (Lazy.force type_))
            && List.for_all (simple false) spine
        | v -> atom v
      in
      if ready then
        Option.map (Session.eval e ctx)
          (Quotation.reflect_tc_term e ctx r.kit
             (Eval.quote core ctx.level head)
             type_)
      else None
  | None -> None

let reduce r ctx source term value type_ =
  if Queries.can_reflect r source then
    match
      Reflection_definitions.applied_field ~reduce:true r ctx term value type_
    with
    | Some _ as field -> Option.map (Session.eval r.e ctx) field
    | None ->
        reduced_head r ctx
          (Some (Reflection_checks.equality_copies r ctx term))
          value type_
  else
    match Reflection_checks.reduced_equality r ctx source term value with
    | Some _ as result -> result
    | None -> (
        match Reflection_checks.open_product r ctx source value with
        | Some _ as result -> result
        | None -> reduced_head r ctx None value type_)
