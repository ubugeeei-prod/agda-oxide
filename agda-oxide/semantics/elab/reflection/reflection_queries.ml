module Values = Reflection_values
module Terms = Reflected_terms

let mentions_stand_in (r : Values.run) value =
  let e = r.e in
  let rec go value =
    Term.tick e.Session.core;
    match Eval.force e.core value with
    | Term.VCall _ | Term.VPending _ | Term.VField_transport _ -> assert false
    | Term.VDef (id, _) when id = Term.erased -> true
    | Term.VRigid (_, spine)
    | Term.VFlex (_, spine)
    | Term.VDef (_, spine)
    | Term.VBlocked (_, spine, _) ->
        List.exists
          (function
            | Term.EApp value -> go (Eval.force_operand e.core value)
            | Term.EProj _ -> false)
          spine
    | Term.VCon (_, fields) -> Eval.exists_value r.e.Session.core go fields
    | Term.VLam (_, closure) -> captures closure
    | Term.VPi (_, domain, closure) -> go domain || captures closure
    | Term.VSort _ | Term.VLit _ | Term.VLevel _ -> false
  and captures closure = Quotation.captures e.core go closure in
  go value

let mentions_level e value level =
  let quoted = Eval.quote e.Session.core (level + 1) value in
  Term.free_in 0 quoted

let completed_function core id =
  id >= 0
  &&
  match (Term.global core id).definition with
  | Term.Function { tree = Some (Term.Bind _); builtin = None; _ } -> true
  | _ -> false

let can_reflect (r : Values.run) value =
  (not !(r.withheld)) || not (mentions_stand_in r value)

let quote_value (r : Values.run) ctx ~normalising value type_ =
  let reflected =
    if normalising then Quotation.reflect_normal_form r.e ctx r.kit value type_
    else None
  in
  match reflected with
  | Some term -> Session.eval r.e ctx term
  | None -> Values.withhold r ctx value type_

let inferred (r : Values.run) ctx term =
  let e = r.e in
  let type_ = Session.eval e ctx (Session.fresh_meta e ctx) in
  let checked = Terms.unreflect ~infer:true r ctx term type_ in
  (checked, type_)

let reflected_sort (r : Values.run) ctx term =
  try Term.VSort (Kernel.core_sort r.e ctx term)
  with Kernel.Ill_typed reason ->
    Session.unsupported r.e r.token ("the sort of a reflected type: " ^ reason)

let sort_of (r : Values.run) ctx type_ =
  reflected_sort r ctx (Eval.quote r.e.core ctx.Context.level type_)

(* [getType] quotes the checked signature. Evaluating it first could
   unfold an alias before the tactic inspects its name. *)
let get_type (r : Values.run) (ctx : Session.ctx) id =
  let e = r.e in
  let free = Terms.free_parameters r ctx id in
  let _, type_ = Session.global_reference e ctx id free in
  let sort = lazy (sort_of r ctx type_) in
  let reflected =
    let signature = (Term.global e.core id).Term.type_ in
    let instantiated = Unify.instantiate_solved e.core 0 signature in
    match Quotation.signature_in_context e.core ctx free instantiated with
    | None -> None
    | Some term -> Quotation.reflect_tc_term e ctx r.kit term sort
  in
  match reflected with
  | Some term -> Session.eval e ctx term
  | None -> Values.withhold r ctx type_ sort

(* A name and a reflected [Arg Type] as a binder and its domain. *)
let context_entry (r : Values.run) ctx text argument =
  match Values.view r argument with
  | Term.VCon (id, [ info; type_ ]) when id = r.kit.arg ->
      let info = Eval.force_operand r.e.Session.core info in
      let type_ = Eval.force_operand r.e.Session.core type_ in
      let visibility, erased = Values.argument_mode r info in
      let domain, _ = Terms.type_of r ctx type_ in
      ( { (Term.explicit (Values.text_of r text)) with Term.visibility; erased },
        Session.eval r.e ctx domain )
  | value -> Values.non_canonical r ~value "argument"

let boolean (r : Values.run) value =
  match
    ( Values.view r value,
      Session.builtin r.e "TRUE",
      Session.builtin r.e "FALSE" )
  with
  | Term.VCon (id, []), Some found, _ when id = found -> true
  | Term.VCon (id, []), _, Some found when id = found -> false
  | value, _, _ -> Values.non_canonical r ~value "boolean"

let bool_value (r : Values.run) flag =
  Term.VCon (Values.need r.e r.token (if flag then "TRUE" else "FALSE"), [])

(* Agda's [getDefinition]. A function's clauses are withheld: agx's case
   trees are not the clauses Agda reflects. *)
let definition (r : Values.run) ctx id =
  let e = r.e in
  let constructor name fields =
    Term.VCon (Values.need e r.token name, Eval.rev_operands fields [])
  in
  let names ids =
    Session.eval e ctx
      (Quotation.list r.kit
         (List.map (fun id -> Term.Lit (Term.Name (Term.Defined_name id))) ids))
  in
  match (Term.global e.Session.core id).Term.definition with
  | Term.Datatype _ -> (
      let info = Term.datatype_info e.core id in
      let free =
        Quotation.free_parameters e { r.kit with outer = ctx.Context.level } id
      in
      match Session.datatype_of e id with
      | Some { Term.record = true; _ } ->
          let constructor_id = info.Term.constructors.(0) in
          let rec fields count type_ binders =
            if count = 0 then List.rev binders
            else
              match Eval.force e.core type_ with
              | Term.VPi (binder, _, closure) ->
                  fields (count - 1)
                    (Eval.instantiate e.core closure Quotation.left_out)
                    (binder :: binders)
              | _ -> raise (Term.Internal "record constructor telescope")
          in
          let _, rest =
            Quotation.skip e info.parameters
              (Term.global e.core constructor_id).Term.type_value
          in
          let binders = fields (Array.length info.projections) rest [] in
          let projections =
            List.mapi
              (fun index (binder : Term.binder) ->
                Quotation.arg r.kit binder
                  (Term.Lit
                     (Term.Name (Term.Defined_name info.projections.(index)))))
              binders
          in
          constructor "AGDADEFINITIONRECORDDEF"
            [
              Term.VLit (Term.Name (Term.Defined_name constructor_id));
              Session.eval e ctx (Quotation.list r.kit projections);
            ]
      | _ ->
          constructor "AGDADEFINITIONDATADEF"
            [
              Term.VLit (Term.Nat (info.parameters - free));
              names (Array.to_list info.constructors);
            ])
  | Term.Constructor _ ->
      let quantity =
        if Session.Ids.mem e.session.erased id then r.kit.quantity_zero
        else r.kit.quantity
      in
      let data = (Session.constructor_of e id).Term.datatype in
      constructor "AGDADEFINITIONDATACONSTRUCTOR"
        [
          Term.VLit (Term.Name (Term.Defined_name data));
          Term.VCon (quantity, []);
        ]
  | Term.Axiom -> constructor "AGDADEFINITIONPOSTULATE" []
  | Term.Function _ when id = e.session.set_id ->
      constructor "AGDADEFINITIONPRIMITIVE" []
  | Term.Primitive _ -> constructor "AGDADEFINITIONPRIMITIVE" []
  | Term.Function _ ->
      constructor "AGDADEFINITIONFUNDEF" [ Values.withheld_value r ]

(* Recover a field domain or the result of the clause telescope using
   the original checked syntax and the clause's rigid substitution. *)
let clause_type (r : Values.run) (ctx : Session.ctx) checked type_ sort =
  let e, core = (r.e, r.e.core) in
  let body owner =
    Quotation.signature_in_context core ctx ctx.level
      (Term.global core owner).type_
  in
  let exception Unavailable in
  let variable = function
    | Term.VRigid (slot, [])
      when slot >= 0 && slot < ctx.level
           && Quotation.variable_slot core ctx.level ctx.env
                (ctx.level - 1 - slot) ->
        Term.var (ctx.level - 1 - slot)
    | _ -> raise Unavailable
  in
  let argument slot =
    if slot < 0 || slot >= ctx.level then raise Unavailable;
    match Context.slot_value core ctx slot with
    | Term.VLit (Term.Nat 0) when core.nat_zero >= 0 -> Term.Con core.nat_zero
    | Term.VCon (id, xs) ->
        List.fold_left
          (fun t x ->
            Term.tick core;
            Term.App (t, variable (Eval.force_operand core x)))
          (Term.Con id) (List.rev xs)
    | v -> variable v
  in
  let rec domain ~result args signature = function
    | [] ->
        if result then Quotation.substitute core args signature
        else raise Unavailable
    | (slot : Session.exposed) :: rest -> (
        Term.tick core;
        match signature with
        | Term.Pi (binder, ty, body)
          when binder.visibility = slot.exposed_visibility ->
            if (not result) && rest = [] then Quotation.substitute core args ty
            else domain ~result (argument slot.exposed_slot :: args) body rest
        | _ -> raise Unavailable)
  in
  let rec parameter_prefix n args term =
    if n = 0 then (term, args)
    else
      match term with
      | Term.App (fn, arg) ->
          Term.tick core;
          parameter_prefix (n - 1) (arg :: args) fn
      | _ -> raise Unavailable
  in
  (* Keep the literal instance name before unfolding its record value. *)
  let expand head args =
    match head with
    | Term.Def id when r.excluded <> Values.No_exclusions -> (
        match Session.Ids.find_opt e.session.bound_copies id with
        | Some n when List.compare_length_with args n >= 0 ->
            Some (Quotation.let_body e r.token id args)
        | _ -> None)
    | Term.Meta m -> (
        match Session.Ids.find_opt e.session.instance_terms m with
        | Some (count, (Term.Def _ as found)) when List.length args = count ->
            Some found
        | _ -> None)
    | _ -> None
  in
  (* In [… {y z} → y ≡ z → x ≡ y → …], the continuation can supply
     the syntax of y. Its index moves from 1 to 2 under the proof binder.
     A written y retains precedence over the continuation. *)
  let shared_endpoint consumed previous expected domain =
    let equality term =
      match Term.spine_view [] term with
      | Term.Def id, [ _; _; left; right ]
        when Session.builtin e "EQUALITY" = Some id ->
          (left, right)
      | _ -> raise Unavailable
    in
    let rec result signature given = function
      | [] -> Quotation.substitute core given signature
      | arg :: args -> (
          Term.tick core;
          match signature with
          | Term.Pi (_, _, body) -> result body (arg :: given) args
          | _ -> raise Unavailable)
    in
    match (consumed, Term.spine_view [] previous) with
    | last :: endpoint :: rest, (Term.Def id, (_ :: _ as args))
      when id <> Term.erased -> (
        try
          match
            ( equality expected,
              snd (equality domain),
              Term.spine_view [] endpoint )
          with
          | (Term.Var 1, Term.Var 0), Term.Var 2, (Term.Meta m, _)
            when Term.meta_solved core m ->
              let written, _ =
                equality (result (Term.global core id).type_ [] args)
              in
              if
                Unify.convertible core ctx.level
                  (Session.eval e ctx endpoint)
                  (Session.eval e ctx written)
              then last :: written :: rest
              else consumed
          | _ -> consumed
        with Unavailable -> consumed)
    | _ -> consumed
  in
  let rec field args consumed signature =
    Term.tick core;
    match (args, signature) with
    | [], Term.Pi (_, ty, _) -> Quotation.substitute core consumed ty
    | [ previous ], Term.Pi (_, expected, Term.Pi (_, ty, _)) ->
        let consumed = shared_endpoint consumed previous expected ty in
        Quotation.substitute core (previous :: consumed) ty
    | arg :: args, Term.Pi (_, _, body) -> field args (arg :: consumed) body
    | _ -> raise Unavailable
  in
  let reflect written =
    let written =
      Quotation.map_variables ~expand core
        (fun bound index -> Term.var (bound + index))
        written
    in
    let written = Unify.instantiate_solved core ctx.level written in
    if Unify.convertible core ctx.level (Session.eval e ctx written) type_ then
      match Quotation.reflect_tc_term e ctx r.kit written sort with
      | Some _ as result -> result
      | None -> Terms.partial_type r ctx written type_ sort
    else None
  in
  let fixed_name id =
    let name = Term.Lit (Term.Name (Term.Defined_name id)) in
    let args = Session.quote e ctx (Values.withheld_value r) in
    Some (Term.App (Term.App (Term.Con r.kit.def, name), args))
  in
  let rec fixed_head ?(projection = false) signature slots =
    Term.tick core;
    match (signature, slots) with
    | Term.Pi (binder, _, body), (slot : Session.exposed) :: rest
      when binder.visibility = slot.exposed_visibility ->
        fixed_head ~projection body rest
    | _, [] -> (
        match (Term.spine_view [] signature, Eval.force core type_) with
        | (Term.Def id, _ :: _ | Term.Proj (_, _, id), _), _
          when projection && Session.Ids.mem e.session.field_names id ->
            Option.bind (Session.projection_origin e id) fixed_name
        | (Term.Def id, (_ :: _ as args)), _
          when projection && id >= 0
               && Option.is_none (Session.datatype_of e id) ->
            Option.bind (Values.forwarded_projection e id args) fixed_name
        | (Term.Def id, _ :: _), Term.VDef (actual, _)
          when id = actual && id <> Term.erased -> (
            match (Term.global core id).definition with
            | Term.Datatype _ -> fixed_name id
            | _ -> None)
        | _ -> None)
    | _ -> None
  in
  (* Fields come last first. Only fresh, distinct variables in telescope
     order identify a field unambiguously. *)
  let earlier_fields last upper slot fields =
    let rec earlier upper found = function
      | [] -> ( match found with Some xs -> xs | None -> raise Unavailable)
      | x :: rest -> (
          Term.tick core;
          match Eval.force_operand core x with
          | Term.VRigid (v, []) when v > last && v < upper ->
              earlier v (if v = slot then Some rest else found) rest
          | _ -> raise Unavailable)
    in
    earlier upper None fields
  in
  let wrapped_domain term =
    match Quotation.wrapped_domain core term with
    | None -> raise Unavailable
    | Some arg -> arg
  in
  (* A pattern can alias a function stored in a constructor. Use the
     predicate from the generated telescope before any later split. *)
  let pattern_domain (p : Session.problem) index =
    let rec binder n term =
      Term.tick core;
      match term with
      | Term.Pi (_, ty, _) when n = 0 -> ty
      | Term.Pi (_, _, body) when n > 0 -> binder (n - 1) body
      | _ -> raise Unavailable
    in
    if p.ctx.level > ctx.level then raise Unavailable;
    let last =
      match p.exposed with
      | s :: _ when s.exposed_slot >= 0 && s.exposed_slot < p.ctx.level ->
          s.exposed_slot
      | _ -> raise Unavailable
    in
    let slot =
      match Context.slot_value core ctx (ctx.level - 1 - index) with
      | Term.VRigid (v, []) when v > last && v < p.ctx.level -> v
      | _ -> raise Unavailable
    in
    let id, fields =
      match Context.slot_value core ctx last with
      | Term.VCon (id, fields) -> (id, fields)
      | _ -> raise Unavailable
    in
    let previous = earlier_fields last p.ctx.level slot fields in
    let info = Term.constructor_info core id in
    let position = info.parameters + List.length previous in
    let signature =
      match Session.Ids.find_opt e.session.constructor_signatures id with
      | Some ty -> ty
      | None -> raise Unavailable
    in
    let domain =
      match binder position signature with
      | Term.Pi (b, ty, _) when b.visibility = Term.Explicit -> ty
      | term -> wrapped_domain term
    in
    match
      ( Term.spine_view [] domain,
        Term.spine_view [] (binder last (Term.global core p.owner).type_) )
    with
    | (Term.Var i, [ _ ]), (Term.Def data, params)
      when data = info.datatype
           && i >= position - info.parameters
           && i < position -> (
        match List.nth_opt params (position - 1 - i) with
        | Some (Term.Lam (_, body)) -> fixed_head body []
        | _ -> None)
    | _ -> None
  in
  let direct ?(initial = false) target =
    match Term.spine_view [] checked with
    | Term.Meta m, _ -> (
        match Session.Generated.find_opt m !(r.holes) with
        | Some (_, ty, scope, _) ->
            scope.env == ctx.env
            && (ty == target
               || initial && scope.env == r.origin.env
                  && m = fst (Session.Generated.min_binding !(r.holes))
                  && Unify.convertible core ctx.level ty target)
        | _ -> false)
    | _ -> false
  in
  let clause_goal (p : Session.problem) (row : Session.row) =
    p.owner >= 0 && p.boundaries = [] && p.ctx.level = ctx.level
    && r.origin.env == ctx.env
    && Option.fold ~none:false
         ~some:(fun (expr : Parse.expr) -> expr.first = r.token)
         row.rhs.node.body
  in
  try
    match (e.operand_goal, e.clause_source, checked) with
    | _, This ({ rows = row :: _; _ } as p), _
      when r.excluded <> Values.No_exclusions
           && clause_goal p row
           && (Terms.direct_slots p || e.active_copatterns <> [])
           && direct ~initial:true p.target -> (
        let field = Reflected_clauses.copattern_goal e p ~argument in
        match Option.bind field reflect with
        | Some _ as goal -> goal
        | None when not (Terms.direct_slots p) -> None
        | None -> (
            match body p.owner with
            | Some term -> reflect term
            | None when p.flexible = 0 ->
                let ty = (Term.global core p.owner).type_ in
                reflect (domain ~result:true [] ty (List.rev p.exposed))
            | None -> None))
    | Some (token, fn, target), _, _
      when token = r.token && direct ~initial:true target -> (
        let rec field_at n signature =
          Term.tick core;
          match signature with
          | Term.Pi (_, domain, _) when n = 0 ->
              fixed_head ~projection:true domain []
          | Term.Pi (_, _, body) -> field_at (n - 1) body
          | _ -> None
        in
        match Term.spine_view [] fn with
        | Term.Var index, [ _ ] -> (
            (* A function field in a generated with clause can already have
               a specialized domain in its checked closure. *)
            match e.clause_source with
            | This p
              when p.owner >= 0
                   && Session.Ids.mem e.with_parents p.owner
                   && index >= 0 && index < ctx.level -> (
                let slot = ctx.level - 1 - index in
                match Eval.force core (Context.slot_type ctx slot) with
                | Term.VPi (_, _, { body = Term.Pi (binder, domain, _); _ })
                  when binder.visibility = Term.Explicit ->
                    fixed_head domain []
                | _ -> None)
            | _ -> None)
        | Term.Var index, [] -> (
            (* The generated telescope is in slot order, unlike the source
               patterns after moving the with argument before a parameter. *)
            match e.clause_source with
            | This p
              when p.flexible = 0 && p.owner >= 0
                   && Session.Ids.mem e.with_parents p.owner
                   && Quotation.variable_slot core ctx.level ctx.env index ->
                let rec parameter_domain slot signature =
                  Term.tick core;
                  match signature with
                  | Term.Pi (_, Term.Pi (b, domain, _), _)
                    when slot = 0 && b.visibility = Term.Explicit ->
                      fixed_head domain []
                  | Term.Pi (_, _, body) when slot > 0 ->
                      parameter_domain (slot - 1) body
                  | _ -> None
                in
                parameter_domain
                  (ctx.level - 1 - index)
                  (Term.global core p.owner).type_
            | This p
              when p.flexible = 0 && p.owner >= 0 && p.boundaries = []
                   && Session.Ids.mem e.with_parents p.owner
                   && index >= 0 && index < ctx.level ->
                pattern_domain p index
            | _ -> None)
        | Term.Def id, args when id <> Term.erased -> (
            let signature = (Term.global core id).type_ in
            let reversed =
              match e.clause_source with
              | This p
                when Terms.direct_slots p && ctx.env == r.origin.env
                     && Option.is_some (Session.path_type e target) ->
                  Option.bind (Quotation.reversed_path e ctx p fn) reflect
              | _ -> None
            in
            match reversed with
            | Some _ -> reversed
            | None -> (
                match field args [] signature with
                | exception Unavailable ->
                    let rec remaining args ty =
                      Term.tick core;
                      match (args, ty) with
                      | [], _ ->
                          fixed_head ~projection:true (wrapped_domain ty) []
                      | _ :: rest, Term.Pi (_, _, body) -> remaining rest body
                      | _ -> None
                    in
                    remaining args signature
                | domain -> (
                    let depth = Term.depth core in
                    match
                      Quotation.map_variables
                        ~module_prefix:(e, r.kit, ctx.level) core
                        (fun bound index ->
                          (* A with pattern can give an earlier variable
                         another slot in the generated telescope. *)
                          let slot = ctx.level - 1 - index in
                          match variable (Context.slot_value core ctx slot) with
                          | Term.Var actual -> Term.var (bound + actual)
                          | _ -> raise Unavailable)
                        domain
                    with
                    | checked -> reflect (Quotation.path_domain e ctx checked)
                    | exception Unavailable ->
                        Term.restore_depth core depth;
                        field_at (List.length args) signature)))
        | Term.Con id, args ->
            let info = Term.constructor_info core id in
            Option.bind
              (Session.Ids.find_opt e.session.constructor_signatures id)
              (fun signature ->
                match
                  ( field_at (info.parameters + List.length args) signature,
                    args,
                    e.clause_source )
                with
                | None, [ first ], This p
                  when p.ctx.env == ctx.env && Values.restricts_functions r ->
                    Option.bind
                      (Reflected_clauses.pair_goal r p info first)
                      reflect
                | None, [], This p when p.ctx.level = ctx.level ->
                    if
                      Values.restricts_functions r
                      && p.owner >= 0 && p.flexible = ctx.level
                      && p.exposed = [] && p.boundaries = []
                    then
                      Option.bind
                        (Reflected_clauses.first_goal e ctx p info target
                           signature)
                        reflect
                    else
                      Option.bind
                        (Values.generated_parameter e p info target signature)
                        (fun term -> fixed_head term [])
                | result, _, _ -> result)
        | _ -> None)
    | _, This ({ rows = row :: _; _ } as p), _
      when p.flexible > 0 && Terms.direct_slots p && clause_goal p row
           && direct ~initial:true p.target
           && (Option.is_some (Session.path_type e type_)
              || r.excluded = Values.No_exclusions
                 && p.ctx.env == ctx.env
                 &&
                 match Eval.force core type_ with
                 | Term.VPi _ -> p.exposed <> []
                 | Term.VDef (id, _) when not e.shadowing ->
                     Session.builtin e "EQUALITY" = Some id
                     && Quotation.variable_slot core ctx.level ctx.env 0
                 | _ -> false) ->
        Option.bind (body p.owner) reflect
    | _, This ({ rows = row :: _; _ } as p), _
      when clause_goal p row
           && (p.flexible = 0 || Values.single_pattern p
              || (e.shadowing && p.flexible = ctx.level && p.exposed = []))
           && direct
                ~initial:
                  (p.flexible > 0
                  || Session.Ids.mem e.with_parents p.owner
                  || Reflection_holes.closed_alias r ctx checked p)
                p.target -> (
        let signature = (Term.global core p.owner).type_ in
        let rec lifted n signature =
          Term.tick core;
          match signature with
          | Term.Pi (_, _, body) when n > 0 -> lifted (n - 1) body
          | _ when n = 0 ->
              let projection = p.flexible > 0 && p.exposed = [] in
              fixed_head ~projection signature []
          | _ -> None
        in
        if p.flexible > 0 then lifted ctx.level signature
        else
          let exposed = List.rev p.exposed in
          let generated () =
            if not (Session.Ids.mem e.with_parents p.owner) then None
            else
              match lifted ctx.level signature with
              | Some _ as result -> result
              | None ->
                  Option.bind (Values.generated_result e p) (fun term ->
                      fixed_head term [])
          in
          match domain ~result:true [] signature exposed with
          | written -> (
              match Term.spine_view [] written with
              | Term.Def _, _ -> reflect written
              | Term.Pi _, _ -> (
                  match generated () with
                  | Some _ as result -> result
                  | None -> reflect written)
              | _ -> None)
          | exception Unavailable -> (
              match fixed_head ~projection:true signature exposed with
              | Some _ as result -> result
              | None -> generated ()))
    | _, This ({ exposed = last :: _; _ } as p), Term.Var index
      when p.owner >= 0 && p.flexible = 0 && p.boundaries = []
           && p.ctx.level <= ctx.level && last.exposed_slot >= 0
           && last.exposed_slot < p.ctx.level -> (
        match Context.slot_value core ctx last.exposed_slot with
        | Term.VCon (id, fields) ->
            let previous =
              earlier_fields last.exposed_slot p.ctx.level
                (ctx.level - 1 - index)
                fields
              |> List.rev_map (fun x -> variable (Eval.force_operand core x))
            in
            let info = Term.constructor_info core id in
            let source =
              domain ~result:false [] (Term.global core p.owner).type_
                (List.rev p.exposed)
            in
            let prefix, params = parameter_prefix info.parameters [] source in
            (match Eval.force core (Session.eval e ctx prefix) with
            | Term.VDef (d, []) when d = info.datatype -> ()
            | _ -> raise Unavailable);
            let signature =
              match
                Session.Ids.find_opt e.session.constructor_signatures id
              with
              | Some signature -> signature
              | None -> raise Unavailable
            in
            reflect (field (params @ previous) [] signature)
        | _ -> None)
    | _ -> None
  with Unavailable -> None
