module Values = Reflection_values
module Projections = Generated_projections

(* Weak head reduction reveals a rigid type head. Its arguments have
   no preserved syntax, so keep them opaque until normalisation. *)
let opaque_arguments (r : Tc_run.t) ctx type_ values =
  let e = r.e in
  let rec arguments acc type_ = function
    | [] -> List.rev acc
    | argument :: rest -> (
        Term.tick e.core;
        match Eval.force e.core type_ with
        | Term.VPi (binder, domain, closure) when not binder.Term.irrelevant ->
            let stand = Tc_run.withhold r ctx argument (lazy domain) in
            let reflected =
              Quotation.arg r.kit binder
                (Eval.quote e.core ctx.Context.level stand)
            in
            arguments (reflected :: acc)
              (Eval.instantiate e.core closure argument)
              rest
        | _ -> Session.unsupported e r.token "the telescope of a reduced type")
  in
  arguments [] type_ values

(* Reduction exposes the projection but does not normalize the arguments
   of its rigid receiver. Keep the receiver opaque with its actual type. *)
let projected_receiver (r : Tc_run.t) ctx slot spine field trailing =
  let e = r.e and core = r.e.core in
  let index = ctx.Context.level - 1 - slot in
  let type_ = List.nth ctx.types index in
  match
    Session.spine_type e type_ (Term.VRigid (slot, [])) (List.rev spine)
  with
  | None -> None
  | Some ty -> (
      let record, _ = Session.Ids.find e.session.fields field in
      let count = (Term.datatype_info core record).Term.parameters in
      let free =
        Quotation.free_parameters e { r.kit with outer = ctx.level } record
      in
      let binders, rest =
        Quotation.skip e count (Term.global core field).type_value
      in
      match Eval.force core rest with
      | Term.VPi (binder, _, _) when not binder.irrelevant ->
          let arg =
            Tc_run.withhold r ctx (Term.VRigid (slot, spine)) (lazy ty)
          in
          let omitted =
            List.map
              (fun b -> Quotation.arg r.kit b (Term.Con r.kit.unknown))
              (Context.drop free binders)
          in
          let args =
            omitted
            @ (Quotation.arg r.kit binder (Session.quote e ctx arg) :: trailing)
          in
          let name = Term.Lit (Term.Name (Term.Defined_name field)) in
          Some
            (Session.eval e ctx
               (Quotation.construct r.kit.def
                  [ name; Quotation.list r.kit args ]))
      | _ -> None)

let reduced_projection (r : Tc_run.t) ctx slot spine value type_ =
  let e = r.e in
  let rec project args = function
    | Term.EApp x :: rest ->
        Term.tick e.core;
        project (x :: args) rest
    | Term.EProj (_, field) :: receiver as prefix
      when Session.Ids.mem e.session.fields field
           && Term.rewrite_rules_for e.core field = [] -> (
        match (args, receiver) with
        | [], [] ->
            Option.map (Session.eval e ctx)
              (Quotation.reflect_tc_term ~operand:true e ctx r.kit
                 (Eval.quote e.core ctx.level value)
                 type_)
        | [], _ -> projected_receiver r ctx slot receiver field []
        | _ ->
            Option.bind
              (Session.spine_type e
                 (Context.slot_type ctx slot)
                 (Term.VRigid (slot, []))
                 (List.rev prefix))
              (fun ty ->
                let trailing =
                  opaque_arguments r ctx ty
                    (List.map (fun x -> Eval.force_operand e.core x) args)
                in
                projected_receiver r ctx slot receiver field trailing))
    | _ -> None
  in
  project [] spine

let direct_slots (p : Session.problem) =
  let rec ordered n = function
    | [] -> n = p.flexible
    | (x : Session.exposed) :: rest ->
        x.exposed_slot = n - 1 && ordered (n - 1) rest
  in
  ordered p.ctx.level p.exposed

(* Stop at an excluded head, or at a named alias for a path comparison.
   A partial application in the body keeps the caller's trailing arguments. *)
let restricted_clause ?(alias = false) e level excluded id args =
  let core = e.Session.core in
  let rec expose given args tree =
    Term.tick core;
    match (tree, args) with
    | Term.Bind next, arg :: rest -> expose (arg :: given) rest next
    | Term.Body body, _ -> (
        match Term.spine_view [] body with
        | Term.Def target, _ when alias || List.mem target excluded ->
            let partial =
              Quotation.substitute ~lambda_annotations:true core given body
            in
            let result =
              List.fold_left
                (fun fn arg ->
                  Term.tick core;
                  Term.App (fn, arg))
                partial args
            in
            Some (Unify.instantiate_solved core level result)
        | _ -> None)
    | _ -> None
  in
  if id < 0 || List.mem id excluded || Term.rewrite_rules_for core id <> [] then
    None
  else
    match Term.global core id with
    | {
     Term.definition = Term.Function { tree = Some tree; builtin = None; _ };
     sealed = false;
     _;
    } ->
        expose [] args tree
    | _ -> None

let arithmetic e ids =
  let builtin id =
    match (Term.global e.Session.core id).definition with
    | Term.Function { builtin = Some (Term.Nat_plus | Term.Nat_times); _ } ->
        true
    | _ -> id = Interface.literal_converter e.session.view Interface.From_nat
  in
  ids <> [] && List.for_all builtin ids

(* A homogeneous path and its syntax alias can each be a single
   clause. Compare the entire expanded type before conversion can
   compute an excluded operation in either endpoint. *)
let same_path (r : Tc_run.t) level ids left right =
  let e = r.e in
  let instantiate = Unify.instantiate_solved e.core level in
  let left = instantiate left in
  match Term.spine_view [] left with
  | Term.Def path, [ _; Term.Lam (_, Term.Def data); _; _ ]
    when Session.builtin e "PATHP" = Some path
         && Session.builtin e "NATURAL" = Some data
         && arithmetic e ids ->
      let rec compare n term =
        match Term.spine_view [] term with
        | Term.Def id, _ when id = path -> Term.equal_terms left term
        | Term.Def fn, args when n > 0 -> (
            match restricted_clause ~alias:true e level ids fn args with
            | Some body -> compare (n - 1) body
            | None -> false)
        | _ -> false
      in
      compare 2 (instantiate right)
  | _ -> false

let check_operand (r : Tc_run.t) type_ term =
  if Tc_run.restricts_functions r then
    let e = r.e in
    match (Eval.force e.core type_, Term.spine_view [] term) with
    | ( Term.VDef (ty, []),
        ((Term.Var _ | Term.Lit (Term.Nat _ | Term.Wide_nat _)), []) )
      when Session.builtin e "NATURAL" = Some ty ->
        ()
    | ( Term.VDef (ty, []),
        (Term.Def fn, [ _; _; _; Term.Lit (Term.Nat _ | Term.Wide_nat _); _ ]) )
      when Session.builtin e "NATURAL" = Some ty
           && fn = Interface.literal_converter e.session.view Interface.From_nat
      ->
        ()
    | _ ->
        Session.unsupported e r.token
          "restricted unquoteTC outside natural operands"

let first_goal e ctx (p : Session.problem) info target signature =
  let full = (Term.global e.Session.core p.owner).type_ in
  Option.bind (Quotation.signature_in_context e.core ctx p.ctx.level full)
    (fun written ->
      Generated_results.generated_parameter ~written e p info target signature)

(* A pair's second argument can be a tactic. Recover the written
   family from the enclosing signature, preserving arguments to a
   transparent relation. Substitute only the checked first argument. *)
let pair_goal (r : Tc_run.t) (p : Session.problem) (info : Term.constructor)
    first =
  let e = r.e and ctx = p.ctx and sigma = info.datatype in
  let family written =
    match Term.spine_view [] written with
    | Term.Def id, [ _; _; _; Term.Lam (_, body) ] when id = sigma ->
        Some
          (Quotation.substitute ~lambda_annotations:true e.core [ first ] body)
    | Term.Def id, args when id >= 0 && Term.rewrite_rules_for e.core id = []
      -> (
        (* A notation projection can produce the Sigma. Apply the
           relation to distinct rigid slots to track its arguments
           without normalising their written syntax. *)
        let rec apply fn count = function
          | [] -> Eval.force e.core fn
          | _ :: rest ->
              Term.tick e.core;
              apply
                (Eval.apply e.core fn (Term.VRigid (ctx.level + count, [])))
                (count + 1) rest
        in
        let core = e.core in
        match apply (Eval.eval core [] (Term.Def id)) 0 args with
        | Term.VDef (d, Term.EApp operand :: _) when d = sigma -> (
            match Eval.force_operand core operand with
            | Term.VLam (_, cl) ->
                let args = Array.of_list args in
                let rec collect acc operands =
                  Term.tick core;
                  match operands with
                  | [] ->
                      Some
                        (Quotation.substitute ~lambda_annotations:true core
                           (first :: List.rev acc) cl.body)
                  | operand :: rest -> (
                      match Eval.force_operand core operand with
                      | Term.VRigid (v, [])
                        when v >= ctx.level && v - ctx.level < Array.length args
                        ->
                          collect (args.(v - ctx.level) :: acc) rest
                      | _ -> None)
                in
                collect [] cl.env
            | _ -> None)
        | _ -> None)
    | _ -> None
  in
  match r.excluded with
  | Tc_run.Functions ids
    when p.owner >= 0 && p.boundaries = [] && direct_slots p
         && Session.builtin e "SIGMA" = Some sigma
         && arithmetic e ids ->
      let full = (Term.global e.core p.owner).type_ in
      Option.bind
        (Quotation.signature_in_context e.core ctx ctx.level full)
        family
  | _ -> None

let restricted_head e level ids id args =
  match Quotation.projected_product e level ids id args with
  | Some _ as product -> product
  | None -> restricted_clause e level ids id args

(* Agda exposes the still-open parameter of a local signature
   applied to its original explicit variables. Under one binder each
   outer index is shifted by one. Preserve the application for inspection
   only. The tactic does not acquire a new hole it can solve. *)
let open_product (r : Tc_run.t) (ctx : Session.ctx) ids written body sort =
  let core = r.e.core in
  let parameter m args =
    let rec slots n = function
      | [] -> n = 0
      | Term.Var i :: rest when i = n && n > 0 ->
          Term.tick core;
          slots (n - 1) rest
      | _ -> false
    in
    (not (Term.meta_solved core m || Session.Generated.mem m !(r.holes)))
    && slots ctx.level args
  in
  match Term.spine_view [] body with
  | Term.Def id, _
    when List.mem id ids
         && List.for_all
              (fun (b : Term.binder) -> b.visibility = Term.Explicit)
              ctx.binders ->
      Option.map
        (fun term -> (id, term))
        (Quotation.reflect_tc_term ~parameter r.e ctx r.kit written sort)
  | _ -> None

(* A copattern auxiliary has a read-back type. Its record constructor
   still has the checked field domains with their original names. *)
let copattern_goal e (p : Session.problem) ~argument =
  let core = e.Session.core and ctx = p.ctx in
  let recover parent extra data count auxiliary =
    let record = (Term.global core parent).type_ in
    let first = ctx.level - extra and direct = direct_slots p in
    let instantiate args ty =
      Some (Quotation.substitute ~lambda_annotations:true core args ty)
    in
    let rec parameters n given ty =
      if n = first then instantiate given ty
      else
        match ty with
        | Term.Pi (_, _, body) ->
            Term.tick core;
            parameters (n + 1) (argument n :: given) body
        | _ -> None
    in
    let result =
      if direct then Quotation.signature_in_context core ctx first record
      else if first = p.flexible && p.exposed <> [] then parameters 0 [] record
      else None
    in
    match (result, Session.datatype_of e data) with
    | Some result, Some info when Array.length info.constructors = 1 -> (
        let constructor = info.constructors.(0) in
        let parameters = (Term.constructor_info core constructor).parameters in
        match
          ( Term.spine_view [] result,
            Session.Ids.find_opt e.session.constructor_signatures constructor )
        with
        | (Term.Def head, args), Some signature
          when head = data && List.length args = parameters ->
            let rec apply self n =
              if n = extra then self
              else (
                Term.tick core;
                apply (Term.App (self, Term.var (n - 1))) (n - 1))
            in
            let self = apply (Term.Def parent) ctx.level in
            (* Keep the parent's variables for implicit module application.
               After a field split, aliases are not additional arguments. *)
            let rec goal n slots given ty =
              Term.tick core;
              match (n, slots, ty) with
              | 0, [], _ -> instantiate given ty
              | _, _, Term.Pi ({ visibility = Term.Implicit; _ }, _, body) -> (
                  match slots with
                  | []
                    when direct && n > 0
                         && Quotation.variable_slot core ctx.level ctx.env
                              (n - 1) ->
                      goal (n - 1) [] (Term.var (n - 1) :: given) body
                  | (x : Session.exposed) :: rest
                    when x.exposed_visibility = Term.Implicit
                         && x.exposed_slot >= first ->
                      goal 0 rest (argument x.exposed_slot :: given) body
                  | _ -> None)
              | _ -> None
            in
            let recover_field given ty =
              if direct then goal extra [] given ty
              else goal 0 (List.rev p.exposed) given ty
            in
            let rec field i given signature =
              Term.tick core;
              match signature with
              | Term.Pi (_, _, body) when i < 0 -> field (i + 1) given body
              | Term.Pi (_, domain, body) when i < count ->
                  if auxiliary i = p.owner then recover_field given domain
                  else
                    let earlier = Term.Proj (self, i, info.projections.(i)) in
                    field (i + 1) (earlier :: given) body
              | _ -> None
            in
            field (-parameters) (List.rev args) signature
        | _ -> None)
    | _ -> None
  in
  match e.active_copatterns with
  | parent :: _ -> (
      match Session.Ids.find_opt e.session.copattern_fields parent with
      | Some (record, fields) ->
          let rec remaining n = function
            | Term.Pi (_, _, body) when n > 0 ->
                Term.tick core;
                remaining (n - 1) body
            | _ -> n
          in
          let extra = remaining ctx.level (Term.global core parent).type_ in
          recover parent extra record (Array.length fields) (Array.get fields)
      | None -> (
          (* A lazy copattern stores the auxiliaries in its leaf. Only
             a plain binder prefix preserves the field's context. *)
          let rec leaf n tree =
            Term.tick core;
            match tree with
            | Term.Bind rest when n > 0 -> leaf (n - 1) rest
            | Term.Copattern { record; fields } ->
                recover parent n record (Iarray.length fields)
                  (Iarray.get fields)
            | _ -> None
          in
          match (Term.global core parent).definition with
          | Term.Function { tree = Some tree; _ } -> leaf ctx.level tree
          | _ -> None))
  | [] -> None

(* The names of a reflected clause telescope, outermost first, made
   distinct: a written clause binds each variable by its name. *)
let telescope_names (r : Tc_run.t) telescope =
  let used = Hashtbl.create 8 in
  List.map
    (fun entry ->
      match Values.view r entry with
      | Term.VCon (_, [ text; _ ]) ->
          let text = Eval.force_operand r.e.Session.core text in
          let written = Values.text_of r text in
          let base = if written = "" || written = "_" then "z" else written in
          let rec pick count =
            let candidate =
              if count = 0 then base else base ^ string_of_int count
            in
            if Hashtbl.mem used candidate then pick (count + 1)
            else (
              Hashtbl.replace used candidate ();
              candidate)
          in
          pick 0
      | value -> Values.non_canonical r ~value "telescope")
    (Values.items r telescope)
  |> Array.of_list

(* A nested pattern lambda sees the ordinary binders since the previous
   clause, followed by that clause's telescope. Inserted hidden lambdas
   and local definitions have no reflected index. *)
let captured (r : Tc_run.t) (outer : Session.ctx) =
  let base, slots =
    match r.clause with
    | None -> (r.origin.level, [||])
    | Some scope -> (scope.base, scope.slots)
  in
  let rec collect level env acc =
    match env with
    | top :: rest when level > base ->
        Term.tick r.e.core;
        let level = level - 1 in
        let acc =
          match Eval.force_operand r.e.core top with
          | Term.VRigid (slot, [])
            when slot = level && not (List.mem slot r.inserted) ->
              Some slot :: acc
          | _ -> acc
        in
        collect level rest acc
    | _ -> (
        match acc with
        | [] -> slots
        | _ ->
            Term.charge r.e.core (Array.length slots);
            Array.append (Array.of_list (List.rev acc)) slots)
  in
  collect outer.level outer.env []

(* A reflected clause as a written one, as Agda's [toAbstract] of
   [QNamed Clause] makes it: its patterns bind the telescope's variables by
   name, and its dot patterns and body are the reflected terms, checked
   where the clause compiler checks written ones. *)
let clause_node ~outer
    ~(unreflect :
        ?infer:bool ->
        Tc_run.t ->
        Session.ctx ->
        Term.value ->
        Term.value ->
        Term.term) (r : Tc_run.t) (generation : Tc_run.generation) value =
  let e = r.e in
  let clause = Values.need e r.token "AGDACLAUSECLAUSE"
  and absurd_clause = Values.need e r.token "AGDACLAUSEABSURD" in
  let telescope, patterns, body =
    match Values.view r value with
    | Term.VCon (id, [ telescope; patterns; body ]) when id = clause ->
        let telescope = Eval.force_operand r.e.Session.core telescope in
        let patterns = Eval.force_operand r.e.Session.core patterns in
        let body = Eval.force_operand r.e.Session.core body in
        (telescope, patterns, Some body)
    | Term.VCon (id, [ telescope; patterns ]) when id = absurd_clause ->
        let telescope = Eval.force_operand r.e.Session.core telescope in
        let patterns = Eval.force_operand r.e.Session.core patterns in
        (telescope, patterns, None)
    | value -> Values.non_canonical r ~value "clause"
  in
  let names = telescope_names r telescope in
  let register item =
    let key = generation.next_key in
    generation.next_key <- key + 1;
    r.e.Session.generated <- Session.Generated.add key item r.e.generated;
    { Parse.first = r.token; last = r.token; form = Parse.Generated key }
  in
  let inherited = captured r outer in
  let generated term =
    let check (ctx : Session.ctx) expected =
      (* The telescope is outermost first. Slots are de Bruijn indices. *)
      let count = Array.length names in
      let slots = Array.make count None in
      for index = 0 to count - 1 do
        let found = Context.lookup ctx names.(count - 1 - index) in
        if found >= 0 then
          let level = ctx.Context.level - 1 - found in
          if level >= outer.Context.level then slots.(index) <- Some level
      done;
      let slots =
        if Array.length inherited = 0 then slots
        else if count = 0 then inherited
        else (
          Term.charge e.core (Array.length inherited);
          Array.append slots inherited)
      in
      let scope = { Tc_run.slots; base = ctx.level; outer = r.origin } in
      unreflect { r with clause = Some scope } ctx term expected
    in
    register (Session.Generated_term check)
  in
  let count = Array.length names in
  let bound = Array.make count false in
  let variable index =
    if index >= count then
      Session.unsupported e r.token
        "a pattern variable outside the clause telescope";
    bound.(count - 1 - index) <- true;
    names.(count - 1 - index)
  in
  let pattern_con = Values.need e r.token "AGDAPATCON"
  and pattern_dot = Values.need e r.token "AGDAPATDOT"
  and pattern_var = Values.need e r.token "AGDAPATVAR"
  and pattern_lit = Values.need e r.token "AGDAPATLIT"
  and pattern_proj = Values.need e r.token "AGDAPATPROJ"
  and pattern_absurd = Values.need e r.token "AGDAPATABSURD" in
  let rec pattern value =
    Term.tick e.core;
    match Values.view r value with
    | Term.VCon (id, [ constructor; arguments ]) when id = pattern_con -> (
        let constructor = Eval.force_operand r.e.Session.core constructor in
        let arguments = Eval.force_operand r.e.Session.core arguments in
        let constructor = Values.name r constructor in
        match (Term.global e.core constructor).Term.definition with
        | Term.Constructor _ ->
            Session.P_con
              ( [ constructor ],
                List.map argument (Values.items r arguments),
                r.token )
        | _ ->
            raise (Tc_run.Failed "con applied to a name that is no constructor")
        )
    | Term.VCon (id, [ term ]) when id = pattern_dot ->
        let term = Eval.force_operand r.e.Session.core term in
        Session.P_dot (generated term)
    | Term.VCon (id, [ index ]) when id = pattern_var ->
        let index = Eval.force_operand r.e.Session.core index in
        Session.P_var (variable (Values.natural r index), r.token)
    | Term.VCon (id, [ index ]) when id = pattern_absurd ->
        let index = Eval.force_operand r.e.Session.core index in
        ignore (variable (Values.natural r index));
        Session.P_absurd r.token
    | Term.VCon (id, [ literal ]) when id = pattern_lit ->
        let literal = Eval.force_operand r.e.Session.core literal in
        literal_pattern literal
    | Term.VCon (id, [ _ ]) when id = pattern_proj ->
        Session.unsupported e r.token "a generated projection pattern"
    | value -> Values.non_canonical r ~value "pattern"
  and argument value =
    match Values.view r value with
    | Term.VCon (id, [ info; item ]) when id = r.kit.arg ->
        let info = Eval.force_operand r.e.Session.core info in
        let item = Eval.force_operand r.e.Session.core item in
        {
          Session.visibility = Values.argument_info r info;
          Session.argument = None;
          Session.pattern = pattern item;
          Session.origin = r.token;
        }
    | value -> Values.non_canonical r ~value "argument"
  and literal_pattern literal =
    match Values.view r literal with
    | Term.VCon (id, [ value ]) -> (
        let value = Eval.force_operand r.e.Session.core value in
        match Values.view r value with
        | Term.VLit (Term.Nat number) when id = r.kit.literal_nat -> (
            match (Session.builtin e "ZERO", Session.builtin e "SUC") with
            | Some zero, Some suc when number <= 256 ->
                let rec build count =
                  if count = 0 then Session.P_con ([ zero ], [], r.token)
                  else
                    Session.P_con
                      ( [ suc ],
                        [
                          {
                            Session.visibility = Term.Explicit;
                            Session.argument = None;
                            Session.pattern = build (count - 1);
                            Session.origin = r.token;
                          };
                        ],
                        r.token )
                in
                build number
            | _ -> Session.unsupported e r.token "this literal pattern")
        | Term.VLit ((Term.Text _ | Term.Character _ | Term.Name _) as literal)
          when id = r.kit.literal_string || id = r.kit.literal_char
               || id = r.kit.literal_name ->
            Session.P_literal (literal, r.token)
        | _ -> Session.unsupported e r.token "this literal pattern")
    | value -> Values.non_canonical r ~value "literal"
  in
  let arguments = Values.items r patterns in
  (* Keep the argument segment following each projection. The ordinary
     copattern planner peels one field at a time and checks that segment
     against the field's type, retaining its telescope bindings. *)
  let projected arg =
    let { Session.visibility; Session.pattern; _ } = argument arg in
    let expr = register (Session.Generated_pattern pattern) in
    Mixfix.Leaf
      (match visibility with
      | Term.Explicit -> expr
      | Term.Implicit -> { expr with form = Parse.Braces expr }
      | Term.Instance -> { expr with form = Parse.Double_braces expr })
  in
  let path, patterns =
    if
      List.exists
        (fun arg -> Option.is_some (Projections.projection r pattern_proj arg))
        arguments
    then
      let prepend (after, fields) arg =
        match Projections.projection r pattern_proj arg with
        | Some id -> ([], (id, after) :: fields)
        | None -> (projected arg :: after, fields)
      in
      (List.fold_left prepend ([], []) (List.rev arguments), [])
    else (([], []), List.map argument arguments)
  in
  (* Agda's [checkClauseTelescopeBindings]. *)
  (match
     List.filteri (fun index _ -> not bound.(index)) (Array.to_list names)
   with
  | [] -> ()
  | missing ->
      raise
        (Tc_run.Failed
           ("Missing bindings for telescope "
           ^ (if List.length missing = 1 then "variable " else "variables ")
           ^ String.concat ", " missing
           ^ ". All variables in the clause telescope must be bound in the \
              left-hand side.")));
  ( path,
    {
      Session.token = r.token;
      Session.catchall = Session.Unmarked;
      Session.patterns;
      Session.with_patterns = [];
      Session.rewrites = [];
      Session.using_ = [];
      Session.withs = [];
      Session.body = Option.map generated body;
      Session.where_ = None;
      Session.children = [];
      Session.used = false;
    } )
