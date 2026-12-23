module Values = Reflection_values
module Queries = Reflection_queries

let direct_goal (r : Values.run) (ctx : Session.ctx) target =
  match Session.Generated.min_binding_opt !(r.holes) with
  | Some (_, (_, goal, scope, _)) -> scope.env == ctx.env && goal == target
  | None -> false

(* The closed signature may have unfolded an alias. A split can also
   rebuild the environment spine. Use the saved annotation only at
   its original level, with the entire prefix still made of variables. *)
let parameter_domain (r : Values.run) (ctx : Session.ctx) slot
    (inner : Session.ctx) value sort =
  let e = r.e in
  let core = e.core in
  let rec rigid n = function
    | [] -> n = 0
    | cell :: rest -> (
        Term.tick core;
        match Eval.force_operand core cell with
        | Term.VRigid (level, []) when level = n - 1 -> rigid level rest
        | _ -> false)
  in
  let source (cell, (saved : Term.closure)) =
    Term.tick core;
    match cell with
    | { Term.operand_raw = Term.VRigid (level, []) } :: prefix
      when level = slot && prefix == saved.env && rigid slot prefix
           && rigid slot inner.env
           && Unify.convertible core slot
                (Session.eval e inner saved.body)
                value ->
        Some saved.body
    | _ -> None
  in
  if
    r.excluded <> Values.No_exclusions
    || ctx.env != r.origin.env || r.kit.order <> None || r.inserted <> []
    || r.clause <> None || r.speculating || Eval.rewriting_active core
    || e.instance_obligations <> []
  then None
  else
    Option.bind (List.find_map source e.parameter_domains) (fun body ->
        try
          Option.bind (Quotation.macro_source e r.token slot inner.env body)
            (fun term -> Quotation.reflect_tc_term e inner r.kit term sort)
        with
        | Session.Error d
        when String.starts_with ~prefix:"unsupported:" d.Session.message
        ->
          None)

(* Rechecking an equality for reduce exposes applications of module
   members with their fixed arguments. Ordinary quotation still sees
   the name of the copy. *)
let equality_copies (r : Values.run) (ctx : Session.ctx) term =
  let e = r.e in
  let core = e.core in
  let expand head args =
    match head with
    | Term.Def id when id >= 0 && Session.copied_from e.session id >= 0 -> (
        let member = Session.copied_from e.session id in
        let copy = Term.global core id in
        match copy.definition with
        | Term.Function { tree = Some (Term.Body body); builtin = None; _ }
          when member < id && (not copy.sealed)
               && not (Session.Ids.mem e.session.field_names id) -> (
            match Term.spine_view [] body with
            | Term.Def target, _ :: _ when target = member ->
                let prefix =
                  try Quotation.macro_source e r.token 0 [] body
                  with
                  | Session.Error d
                  when String.starts_with ~prefix:"unsupported:"
                         d.Session.message
                  ->
                    None
                in
                Option.map
                  (fun term ->
                    List.fold_left
                      (fun f x ->
                        Term.tick core;
                        Term.App (f, x))
                      term args)
                  prefix
            | _ -> None)
        | _ -> None)
    | _ -> None
  in
  match Term.spine_view [] term with
  | Term.Def id, [ _; _; _; _ ]
    when Session.builtin e "EQUALITY" = Some id
         && r.excluded = Values.No_exclusions
         && ctx.env == r.origin.env && r.inserted = [] && r.clause = None
         && not (Eval.rewriting_active core) ->
      Quotation.map_variables ~expand core (fun n i -> Term.var (n + i)) term
  | _ -> term

let pending_type (e : Session.state) (ctx : Session.ctx) id value =
  let core = e.core in
  let matching (o : Session.obligation) =
    Term.tick core;
    match o.obligation_meta with
    | Term.VFlex (m, _)
      when m = id
           && o.obligation_ctx.env == ctx.env
           && Term.equal_terms
                (Session.quote e ctx value)
                (Session.quote e ctx o.obligation_meta) ->
        Some (Eval.force core o.obligation_type)
    | _ -> None
  in
  List.find_map matching e.obligations

(* A freshly supplied family can still be waiting for unification.
   Split just its last application from the captured context. *)
let applied_sort (r : Values.run) (ctx : Session.ctx) id index prefix =
  let core = r.e.core in
  if ctx.env != r.origin.env then None
  else
    match pending_type r.e ctx id (Term.VFlex (id, prefix)) with
    | Some (Term.VPi (binder, _, body))
      when binder.visibility = Term.Explicit
           && not (binder.irrelevant || binder.erased) -> (
        match
          Eval.force core
            (Eval.instantiate core body (Eval.force_operand core index))
        with
        | Term.VSort (Term.VUniverse _) as sort -> Some sort
        | _ -> None)
    | _ -> None

(* The pending obligation can describe the carrier itself rather than
   a family applied to one more argument. Keep the exact context spine. *)
let pending_sort (r : Values.run) (ctx : Session.ctx) id spine =
  if ctx.env != r.origin.env then None
  else
    match pending_type r.e ctx id (Term.VFlex (id, spine)) with
    | Some (Term.VSort (Term.VUniverse _) as sort) -> Some sort
    | _ -> (
        match spine with
        | Term.EApp index :: prefix -> applied_sort r ctx id index prefix
        | _ -> None)

(* A checked family can range over a carrier whose type is recorded
   by a pending obligation. Use its sort only for that exact application
   in its original context. Leave the obligation for the solver. *)
let component_sort (r : Values.run) (ctx : Session.ctx) value =
  let e = r.e and core = r.e.core in
  let fallback () = Queries.sort_of r ctx value in
  match Eval.force core value with
  | Term.VFlex (id, spine) -> (
      match pending_sort r ctx id spine with
      | Some sort -> sort
      | None -> fallback ())
  | Term.VPi (_, domain, body) when ctx.env == r.origin.env -> (
      match
        ( Eval.force core domain,
          Eval.force core
            (Eval.instantiate core body (Term.VRigid (ctx.level, []))) )
      with
      | (Term.VFlex (id, _) as carrier), Term.VSort (Term.VUniverse level)
        when not (Term.free_in 0 (Eval.quote core (ctx.level + 1) level)) -> (
          match pending_type e ctx id carrier with
          | Some (Term.VSort (Term.VUniverse _ as sort)) ->
              Term.VSort
                (Unify.pi_sort core ctx.level sort
                   (Term.VUniverse (Eval.level_successor core level)))
          | _ -> fallback ())
      | _ -> fallback ())
  | _ -> fallback ()

(* A helper can lose the syntax of a product even with a known domain.
   A telescope can bind a family over a pending carrier and then use
   that family at a pending index. Keep each component in its scope. *)
let open_product (r : Values.run) (ctx : Session.ctx) source value =
  let e = r.e and kit = r.kit in
  let core = e.core in
  match source with
  | Term.VDef (id, [ Term.EApp key ])
    when id = Term.erased
         && r.excluded = Values.No_exclusions
         && kit.order = None && r.clause = None && r.inserted = []
         && not (r.speculating || Eval.rewriting_active core) -> (
      match (Eval.force_operand core key, Eval.force core value) with
      | Term.VLit (Term.Metavariable index), Term.VPi (binder, input, body)
        when binder.visibility = Term.Explicit
             && not (binder.irrelevant || binder.erased) -> (
          let scoped = function
            | Values.Original_context -> ctx.env == r.origin.env
            | Values.Product_component _ as origin ->
                Reflection_holes.check_scope r ctx origin;
                true
            | _ -> false
          in
          let available domain =
            (not (Instances.exists_meta (fun _ -> true) domain))
            ||
            match Eval.force core input with
            | Term.VFlex (id, spine) ->
                Option.is_some (pending_sort r ctx id spine)
            | Term.VPi (b, _, _) ->
                b.visibility = Term.Explicit && not (b.irrelevant || b.erased)
            | Term.VRigid (slot, [ Term.EApp x ])
              when slot >= 0 && slot < ctx.level
                   && Quotation.variable_slot core ctx.level ctx.env
                        (ctx.level - 1 - slot) -> (
                match Eval.force_operand core x with
                | Term.VFlex _ -> true
                | _ -> false)
            | _ -> false
          in
          match Hashtbl.find_opt r.stand_ins index with
          | Some (Term.Pi (b, domain, _), _, level, origin)
            when level = ctx.level && scoped origin && b.name = binder.name
                 && b.visibility = binder.visibility
                 && (not (b.irrelevant || b.erased))
                 && available domain ->
              let scope = Session.bind e ctx binder.name binder input in
              let result =
                Eval.instantiate core body (Term.VRigid (level, []))
              in
              let opaque scope value =
                let sort = lazy (component_sort r scope value) in
                Session.quote e scope
                  (Values.withhold_as (Values.Product_component scope) r scope
                     value sort)
              in
              let domain = Quotation.arg kit binder (opaque ctx input) in
              let codomain =
                Quotation.abstraction kit binder (opaque scope result)
              in
              Some
                (Session.eval e ctx
                   (Quotation.construct kit.pi [ domain; codomain ]))
          | _ -> None)
      | _ -> None)
  | _ -> None

(* Weak head reduction preserves the checked endpoints of an equality.
   Their visible arguments can have syntax even if the two implicit
   arguments contain stand-ins. Never read those back as syntax. *)
let reduced_equality (r : Values.run) (ctx : Session.ctx) source term value =
  let e = r.e and kit = r.kit in
  let constructor x =
    match Term.spine_view [] x with Term.Con _, _ -> true | _ -> false
  in
  match Term.spine_view [] term with
  | Term.Def id, [ _; _; x; y ]
    when Session.builtin e "EQUALITY" = Some id
         && constructor x && constructor y && r.origin.env == ctx.env
         && r.excluded = Values.No_exclusions
         && r.kit.order = None && r.clause = None && r.inserted = []
         && not (Eval.rewriting_active e.core) -> (
      match (Values.view r source, Eval.force e.core value) with
      | ( Term.VCon (tag, [ _; fields ]),
          Term.VDef
            (head, [ Term.EApp _; Term.EApp _; Term.EApp ty; Term.EApp lvl ]) )
        when tag = kit.def && head = id -> (
          match Values.items r (Eval.force_operand e.core fields) with
          | [ _; _; a; b ]
            when Queries.can_reflect r a && Queries.can_reflect r b -> (
              let level = Eval.force_operand e.core lvl in
              let carrier = Eval.force_operand e.core ty in
              let endpoint t =
                Quotation.reflect_tc_term ~operand:true e ctx kit t
                  (lazy carrier)
              in
              match (endpoint x, endpoint y) with
              | Some x, Some y ->
                  let prefix =
                    Reflected_clauses.opaque_arguments r ctx
                      (Term.global e.core id).type_value [ level; carrier ]
                  in
                  let field = Quotation.arg kit (Term.explicit "_") in
                  let args =
                    Quotation.list kit (prefix @ [ field x; field y ])
                  in
                  let name = Term.Lit (Term.Name (Term.Defined_name id)) in
                  Some
                    (Session.eval e ctx
                       (Quotation.construct kit.def [ name; args ]))
              | _ -> None)
          | _ -> None)
      | _ -> None)
  | _ -> None

(* Check a standalone constructor split and its total variable alternative.
   The terms in both branches are holes, so no auxiliary definition is
   needed or available. Keep only the checked telescope and the first hole
   for an observation in the same reversible action. *)
let pattern (r : Values.run) ctx first term type_ =
  let e = r.e and core = r.e.core and kit = r.kit in
  let exception Unsupported in
  let refuse () = raise Unsupported in
  let require b = if not b then refuse () in
  let force = Eval.force_operand core in
  let explicit = function
    | { Term.visibility = Term.Explicit; irrelevant = false; erased = false; _ }
      ->
        true
    | _ -> false
  in
  let fields tag value =
    Term.tick core;
    match Values.view r value with
    | Term.VCon (id, args) when id = tag -> List.map force args
    | _ -> refuse ()
  in
  let rec items limit value =
    Term.tick core;
    match Values.view r value with
    | Term.VCon (nil, []) when nil = kit.nil -> []
    | Term.VCon (cons, [ head; tail ]) when cons = kit.cons && limit > 0 ->
        force head :: items (limit - 1) (force tail)
    | _ -> refuse ()
  in
  let argument x =
    match fields kit.arg x with
    | [ info; value ] when Values.argument_info r info = Term.Explicit -> value
    | _ -> refuse ()
  in
  let pair = Reflection_declarations.sigma_pair r in
  let name x =
    match fields pair x with
    | [ n; a ] when fields kit.unknown (argument a) = [] -> Values.text_of r n
    | _ -> refuse ()
  in
  let variable x i =
    match fields (Values.need e r.token "AGDAPATVAR") x with
    | [ index ] when Values.natural r index = i -> ()
    | _ -> refuse ()
  in
  let clause = Values.need e r.token "AGDACLAUSECLAUSE" in
  let read x =
    match fields clause x with
    | [ tel; pats; body ] when fields kit.unknown body = [] -> (
        let tel = List.map name (items 8 tel) in
        match items 1 pats with [ p ] -> (tel, argument p) | _ -> refuse ())
    | _ -> refuse ()
  in
  let plain scope v =
    match Eval.force core v with
    | Term.VRigid (i, []) when i >= 0 && i < ctx.Context.level ->
        Term.var (scope.Context.level - i - 1)
    | _ -> refuse ()
  in
  try
    require
      (r.speculating && !(r.catching) = 1 && (not r.strict) && (not r.handled)
     && (not !(r.normalising))
      && (not (Options.two_level e.options))
      && Options.cubical e.options = `None
      && r.excluded = Values.No_exclusions
      && r.clause = None && r.inserted = [] && r.kit.order = None
      && ctx.env == r.origin.env
      && not (Eval.rewriting_active core));
    let p, q =
      match fields (Lazy.force r.pattern_lambda) term with
      | [ clauses; nil ] when fields kit.nil nil = [] -> (
          match items 2 clauses with
          | [ p; q ] -> (read p, read q)
          | _ -> refuse ())
      | _ -> refuse ()
    in
    (match q with [ "_" ], x -> variable x 0 | _ -> refuse ());
    let id, args =
      match fields (Values.need e r.token "AGDAPATCON") (snd p) with
      | [ n; xs ] -> (Values.name r n, items 8 xs)
      | _ -> refuse ()
    in
    require
      (id >= 0
      && id < core.scope.completed_globals
      && Term.rewrite_rules_for core id = []);
    let c =
      match (Term.global core id).definition with
      | Term.Constructor c -> c
      | _ -> refuse ()
    in
    require
      (c.datatype < core.scope.completed_globals
      && (not (Term.global core c.datatype).sealed)
      && Term.rewrite_rules_for core c.datatype = []);
    let data = Term.datatype_info core c.datatype in
    require
      (c.ordinal >= 0
      && c.ordinal < Array.length data.constructors
      && data.constructors.(c.ordinal) = id
      && (not (Session.Ids.mem e.session.higher_inductive c.datatype))
      && (not (Session.Ids.mem e.session.coinductive c.datatype))
      && (not (Session.Ids.mem e.session.unmatchable c.datatype))
      && (not (Session.Ids.mem e.session.irrelevant id))
      && Indices.datatype_sort_is e c.datatype (function
           | Term.VUniverse _ -> true
           | _ -> false));
    let names = fst p in
    let n = List.length args in
    require
      (data.defined && data.indices = 0
      && data.parameters = c.parameters
      && n = c.fields && n > 0 && n <= 8 && c.parameters <= 16
      && List.length names = n
      && not (Term.global core id).sealed);
    List.iteri (fun j a -> variable (argument a) (n - 1 - j)) args;
    let binder, domain, body =
      match Eval.force core type_ with
      | Term.VPi (binder, domain, body) when explicit binder ->
          (binder, domain, body)
      | _ -> refuse ()
    in
    let params =
      match Eval.force core domain with
      | Term.VDef (d, es) when d = c.datatype -> Values.arguments r es
      | _ -> refuse ()
    in
    require
      (List.length params = c.parameters
      && not
           (Instances.exists_meta
              (fun m -> not (Term.meta_solved core m))
              (Eval.quote core ctx.level domain)));
    let ty =
      List.fold_left
        (fun t x ->
          match Eval.force core t with
          | Term.VPi (_, _, k) -> Eval.instantiate core k x
          | _ -> refuse ())
        (Term.global core id).type_value params
    in
    let rec collect scope ty values tel = function
      | [] ->
          require (Unify.convertible core scope.Context.level ty domain);
          let target = Eval.instantiate core body (Term.VCon (id, values)) in
          (scope, target, plain scope target, Quotation.list kit (List.rev tel))
      | text :: rest -> (
          match Eval.force core ty with
          | Term.VPi (b, t, k) when explicit b ->
              let v = Term.VRigid (scope.Context.level, []) in
              let source = plain scope t in
              let ty =
                Quotation.reflect e kit scope.level scope.env
                  (List.map Option.some scope.types)
                  source None
              in
              let name =
                Quotation.construct pair
                  [ Term.Lit (Term.text text); Quotation.arg kit b ty ]
              in
              collect
                (Session.bind e scope text b t)
                (Eval.instantiate core k v)
                ({ Term.operand_raw = v } :: values)
                (name :: tel) rest
          | _ -> refuse ())
    in
    let scope, target, source, telescope = collect ctx ty [] [] names in
    let other = Session.bind e ctx "_" binder domain in
    let fallback = Eval.instantiate core body (Term.VRigid (ctx.level, [])) in
    ignore (plain other fallback);
    let next = Term.meta_count core in
    require
      (next > first
      && next <= first + 16
      && Term.meta_solved core first
      && core.postponed = []);
    let earlier = e.obligations in
    let hole = Metas.typed_meta e scope r.token target in
    let reflected =
      Reflection_holes.local_hole r scope hole target (Some source)
    in
    ignore (Metas.typed_meta e other r.token fallback);
    (match e.obligations with
    | one :: two :: tail
      when tail == earlier
           && Term.meta_count core = next + 2
           && one.obligation_ctx.env == other.env
           && two.obligation_ctx.env == scope.env ->
        r.local_domains :=
          Session.Generated.add first
            (Values.Pattern (one, two))
            !(r.local_domains)
    | _ ->
        Session.unsupported e r.token "changed speculative branch obligations");
    let hidden = Term.Def Term.erased in
    r.withheld := true;
    let first =
      Quotation.construct clause
        [ telescope; hidden; Session.quote e scope reflected ]
    in
    let clauses = Quotation.construct kit.cons [ first; hidden ] in
    let syntax =
      Quotation.construct
        (Lazy.force r.pattern_lambda)
        [ clauses; Term.Con kit.nil ]
    in
    Some (Session.eval e ctx syntax)
  with Unsupported -> None

(* A checked global without arguments keeps its name in the result of
   checkType. Evaluating it first can turn a record builder into a large
   constructor with no trace of the source definition. *)
let check_type (r : Values.run) (ctx : Session.ctx) term expected =
  let e = r.e in
  if Values.restricts_functions r then Reflection_declarations.restricted r;
  let normalising = !(r.normalising) && Queries.can_reflect r term in
  let first = Term.meta_count e.core in
  let type_ =
    Session.eval e ctx (fst (Reflected_terms.type_of r ctx expected))
  in
  let trial =
    if not r.speculating then None
    else
      match Values.view r term with
      | Term.VCon (id, [ _; _ ])
        when Some id = Session.builtin e "AGDATERMEXTLAM" ->
          pattern r ctx first term type_
      | _ -> None
  in
  match trial with
  | Some value -> value
  | None -> (
      let checked = Reflected_terms.unreflect r ctx term type_ in
      let result =
        match checked with
        | Term.Def id
          when id >= 0
               && id < e.core.scope.completed_globals
               && (not !(r.normalising))
               && r.excluded = Values.No_exclusions
               && r.kit.order = None
               && (not (Eval.rewriting_active e.core))
               && Reflected_terms.free_parameters r ctx id = 0 ->
            Quotation.reflect_tc_term e ctx r.kit checked (lazy type_)
        | _ -> None
      in
      match result with
      | Some source -> Session.eval e ctx source
      | None ->
          Queries.quote_value r ctx ~normalising
            (Session.eval e ctx checked)
            (lazy type_))

let equality (r : Values.run) (ctx : Session.ctx) domain value sort =
  let e = r.e in
  match Term.spine_view [] domain with
  | Term.Def id, [ _; _; _; _ ] when Session.builtin e "EQUALITY" = Some id ->
      let source = Unify.instantiate_solved e.core ctx.level domain in
      if Unify.convertible e.core ctx.level (Session.eval e ctx source) value
      then Quotation.reflect_tc_term e ctx r.kit source sort
      else None
  | _ -> None

(* A direct proof name has no operand substitutions. Retain the
   signatures of its endpoints even if they compute to the same value. *)
let global_equality (r : Values.run) (ctx : Session.ctx) id signature value sort
    =
  if
    id >= 0
    && id < r.e.core.scope.completed_globals
    && r.excluded = Values.No_exclusions
    && r.kit.order = None && r.clause = None && r.inserted = []
    && (not r.speculating) && r.origin.env == ctx.env
    && (not (Eval.rewriting_active r.e.core))
    && Reflected_terms.free_parameters r ctx id = 0
  then equality r ctx signature value sort
  else None

(* An operator's token need not begin the clause. Only the root of the
   resolved application can use the checked result of that clause. *)
let operator_goal (r : Values.run) (ctx : Session.ctx) (p : Session.problem)
    checked m =
  let e = r.e in
  match (p.rows, Session.Generated.min_binding_opt !(r.holes)) with
  | [ row ], Some (first, (hole, target, scope, _))
    when first = m && hole == checked
         && (not (Term.meta_solved e.core m))
         && scope.env == ctx.env && e.operand_goal = None
         && e.active_copatterns = []
         && Unify.convertible e.core ctx.level target p.target -> (
      match row.rhs.node.body with
      | Some ({ form = Parse.Raw_app _; _ } as expr) -> (
          match Operators.tree_of e ctx expr with
          | Mixfix.Operator (_, origin, _) -> origin.first = r.token
          | _ -> false)
      | _ -> false)
  | _ -> false

(* Keep both the application at the checked result and the dependent
   endpoints of an equality parameter. Require the same unsplit clause
   and verify conversion in the original environment. *)
let written (r : Values.run) (ctx : Session.ctx) term value sort =
  let e = r.e in
  let core = e.core in
  let reflect source =
    let source = Unify.instantiate_solved core ctx.level source in
    if Unify.convertible core ctx.level (Session.eval e ctx source) value then
      Quotation.reflect_tc_term e ctx r.kit source sort
    else None
  in
  match e.clause_source with
  | This p
    when p.owner >= 0 && p.boundaries = [] && p.ctx.env == ctx.env
         && r.origin.env == ctx.env
         && r.excluded = Values.No_exclusions
         && r.kit.order = None && r.clause = None && r.inserted = []
         && (not r.speculating)
         && e.instance_obligations = []
         && (not (Eval.rewriting_active core))
         && Reflected_clauses.direct_slots p -> (
      let signature = (Term.global core p.owner).type_ in
      match Term.spine_view [] term with
      | Term.Meta m, _ when p.flexible > 0 -> (
          match (p.rows, Session.Generated.min_binding_opt !(r.holes)) with
          | [ row ], Some (first, (hole, _, scope, _))
            when m = first && hole == term && scope.env == ctx.env
                 && (not (Term.meta_solved core m))
                 && e.operand_goal = None
                 && Option.fold ~none:false
                      ~some:(fun (expr : Parse.expr) -> expr.first = r.token)
                      row.rhs.node.body ->
              Option.bind
                (Quotation.signature_in_context core ctx ctx.level signature)
                (fun source ->
                  let source = Unify.instantiate_solved core ctx.level source in
                  if
                    Unify.convertible core ctx.level
                      (Session.eval e ctx source)
                      value
                  then
                    Reflection_definitions.applied_field ~reduce:false r ctx
                      source value sort
                  else None)
          | _ -> None)
      | Term.Meta m, _ when operator_goal r ctx p term m -> (
          match Quotation.signature_in_context core ctx ctx.level signature with
          | Some source -> (
              match Term.spine_view [] source with
              | Term.Def _, _ -> reflect source
              | _ -> None)
          | _ -> None)
      | Term.Var index, []
        when p.flexible = 0 && index >= 0 && index < ctx.level
             && Quotation.variable_slot core ctx.level ctx.env index -> (
          let slot = ctx.level - 1 - index in
          match Quotation.signature_in_context core ctx slot signature with
          | Some (Term.Pi (_, domain, _)) -> equality r ctx domain value sort
          | _ -> None)
      | _ -> None)
  | _ -> None

let clause_type r ctx checked value sort =
  match Clause_goals.recover r ctx checked value sort with
  | Some _ as result -> result
  | None -> written r ctx checked value sort
