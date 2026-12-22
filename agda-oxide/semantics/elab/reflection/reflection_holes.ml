module Values = Reflection_values

(* A macro's last explicit argument can determine the immediately
   preceding hidden type. Require this dependency in its signature. *)
let takes_inferred_type core fn =
  let rec consumes args signature =
    Term.tick core;
    match (args, signature) with
    | ( [],
        Term.Pi
          ( { visibility = Term.Implicit; _ },
            _,
            Term.Pi ({ visibility = Term.Explicit; _ }, Term.Var 0, Term.Pi _)
          ) ) ->
        true
    | _ :: rest, Term.Pi (_, _, body) -> consumes rest body
    | _ -> false
  in
  match Term.spine_view [] fn with
  | Term.Def id, args when id >= 0 -> consumes args (Term.global core id).type_
  | _ -> false

(* For quotations of an inferred product, preserve the written names
   and applications after checking conversion to the solved type. *)
let inferred_argument (e : Session.state) (ctx : Session.ctx) token arguments
    tactic =
  let core = e.core in
  let apply fn inferred arg domain =
    let source =
      try Quotation.macro_source e token ctx.level ctx.env domain
      with
      | Session.Error d
      when String.starts_with ~prefix:"unsupported:" d.Session.message
      ->
        None
    in
    match source with
    | Some ty
      when Unify.convertible core ctx.level
             (Session.eval e ctx inferred)
             (Session.eval e ctx ty) ->
        Term.App (Term.App (fn, ty), arg)
    | _ -> tactic
  in
  let rec annotation (expr : Parse.expr) =
    Term.tick core;
    match expr.form with
    | Parse.Paren inner -> annotation inner
    | Parse.Lambda
        ( [
            {
              type_ = Some ({ form = Parse.Ident; _ } as name);
              pattern = None;
              visibility = Explicit;
              _;
            };
          ],
          _ )
      when name.first = name.last
           && Context.lookup ctx (Session.text e name.first) < 0 -> (
        match Session.find_entity e name with
        | Some (Session.Global { id; _ }) when id >= 0 -> (
            match (Term.global core id).type_ with
            | Term.Sort _ -> Some (Term.Def id)
            | _ -> None)
        | _ -> None)
    | _ -> None
  in
  match (arguments, tactic) with
  | ( [ { Operators.arg_tree = Mixfix.Leaf { form = Parse.Ident; _ }; _ } ],
      Term.App (Term.App (fn, inferred), (Term.Var i as arg)) )
    when i >= 0 && i < ctx.level
         && (not (Eval.rewriting_active core))
         && takes_inferred_type core fn
         && Quotation.variable_slot core ctx.level ctx.env i -> (
      (* Use the checked domain of an unsplit clause argument. Module
         parameters precede the exposed slots in the signature. *)
      let slot = ctx.level - 1 - i in
      match (Term.spine_view [] inferred, e.clause_source) with
      | (Term.Meta m, _), This p
        when Term.meta_solved core m && p.owner >= 0 && p.ctx.env == ctx.env
             && slot >= p.flexible && p.boundaries = []
             && Reflected_clauses.direct_slots p -> (
          let signature = (Term.global core p.owner).type_ in
          match Quotation.signature_in_context core ctx slot signature with
          | Some (Term.Pi (_, (Term.Pi _ as ty), _)) -> apply fn inferred arg ty
          | _ -> tactic)
      | _ -> tactic)
  | ( [ { Operators.arg_tree = Mixfix.Leaf expr; _ } ],
      Term.App (Term.App (fn, inferred), (Term.Lam (b, Term.Var i) as arg)) )
    when i > 0 && i <= ctx.level
         && b.visibility = Term.Explicit
         && (not (Eval.rewriting_active core))
         && takes_inferred_type core fn
         && Quotation.variable_slot core ctx.level ctx.env (i - 1) -> (
      let cell = Context.drop (i - 1) ctx.env in
      match
        ( Term.spine_view [] inferred,
          List.assq_opt cell e.parameter_domains,
          annotation expr )
      with
      | (Term.Meta m, _), Some source, Some domain
        when Term.meta_solved core m && source.env == List.tl cell ->
          let codomain =
            Quotation.map_variables ~lambda_annotations:true core
              (fun bound index -> Term.var (bound + index + i + 1))
              source.body
          in
          apply fn inferred arg (Term.Pi (b, domain, codomain))
      | _ -> tactic)
  | _ -> tactic

let declared_type core = function
  | Term.Def id when id >= 0 ->
      Some (Unify.instantiate_solved core 0 (Term.global core id).type_)
  | Term.App (Term.Def id, (Term.Def arg as value)) when id >= 0 && arg >= 0
    -> (
      match Unify.instantiate_solved core 0 (Term.global core id).type_ with
      | Term.Pi ({ visibility = Term.Explicit; _ }, _, ty) ->
          Some (Quotation.substitute ~lambda_annotations:true core [ value ] ty)
      | _ -> None)
  | Term.Lam _ as term ->
      let rec eta n = function
        | Term.Lam ({ visibility = Term.Implicit; _ }, body) ->
            Term.tick core;
            eta (n + 1) body
        | body -> head n 0 body
      and head n i = function
        | Term.App (fn, Term.Var slot) when i < n && slot = i ->
            Term.tick core;
            head n (i + 1) fn
        | Term.Def id when id >= 0 && i = n && n > 0 ->
            Some (Unify.instantiate_solved core 0 (Term.global core id).type_)
        | _ -> None
      in
      eta 0 term
  | _ -> None

let receiver_type core ~level ~rigid receiver =
  if level = 0 then declared_type core receiver
  else
    match Term.spine_view [] receiver with
    | Term.Def id, (_ :: _ as args) when id >= 0 && List.for_all rigid args ->
        let rec apply rest ty =
          Term.tick core;
          match (rest, ty) with
          | [], _ ->
              Some
                (Quotation.substitute ~lambda_annotations:true core
                   (List.rev args) ty)
          | _ :: xs, Term.Pi (_, _, body) -> apply xs body
          | _ -> None
        in
        apply args (Unify.instantiate_solved core 0 (Term.global core id).type_)
    | _ -> None

(* A declaration helper can quote both a named argument and the type
   inferred for it. Recover the syntax of the inferred type only from
   that argument's checked signature and verify it against the solution. *)
let declaration (e : Session.state) (ctx : Session.ctx) term =
  let core = e.core in
  let ordinary () = Session.eval e ctx term in
  let rec domain args ty tree rev =
    Term.tick core;
    match (args, ty, tree) with
    | ( [],
        Term.Pi ({ visibility = Term.Explicit; _ }, Term.Var i, _),
        Term.Bind (Term.Body _) ) -> (
        match List.nth_opt rev i with
        | Some (Term.Implicit, (Term.Meta id as hole))
          when Term.meta_solved core id ->
            Some (i, hole)
        | _ -> None)
    | x :: xs, Term.Pi (b, _, rest), Term.Bind tree ->
        domain xs rest tree ((b.visibility, x) :: rev)
    | _ -> None
  in
  match term with
  | Term.App (fn, last)
    when core.operand_capture <> None && not (Eval.rewriting_active core) -> (
      match Term.spine_view [] fn with
      | Term.Def head, args
        when head >= 0 && Term.rewrite_rules_for core head = [] -> (
          let callee = Term.global core head in
          match callee.definition with
          | Term.Function { tree = Some tree; builtin = None; _ }
            when not callee.sealed -> (
              match domain args callee.type_ tree [] with
              | Some (index, hole) -> (
                  let syntax =
                    match last with
                    | Term.Lam _ -> Unify.instantiate_solved core ctx.level last
                    | _ -> last
                  in
                  match declared_type core syntax with
                  | Some ty
                    when Unify.convertible core ctx.level
                           (Session.eval e ctx hole) (Session.eval e ctx ty) ->
                      Eval.apply_tactic ~last:(syntax, index, ty) core ctx.env
                        fn (Session.eval e ctx last)
                  | _ -> ordinary ())
              | None -> ordinary ())
          | _ -> ordinary ())
      | _ -> ordinary ())
  | _ -> ordinary ()

(* [checkType unknown] under an extended telescope reflects the arguments
   of its fresh meta. Keep their original visibility and order. *)
let syntax (r : Values.run) (scope : Session.ctx) id term =
  let unsupported () =
    Session.unsupported r.e r.token "a non-variable telescope for a local hole"
  in
  if r.clause <> None || r.inserted <> [] || r.kit.order <> None then
    unsupported ();
  let kit = r.kit in
  let rec args i acc binders env bound terms =
    Term.tick r.e.core;
    match (binders, env, bound, terms) with
    | [], [], [], [] when i = scope.level -> acc
    | ( (binder : Term.binder) :: bs,
        { Term.operand_raw = Term.VRigid (slot, []) } :: es,
        true :: rest,
        Term.Var j :: ts )
      when i = j
           && slot = scope.level - 1 - i
           && (not binder.erased) && not binder.irrelevant ->
        let var =
          Quotation.construct kit.var
            [ Term.Lit (Term.Nat i); Term.Con kit.nil ]
        in
        args (i + 1) (Quotation.arg kit binder var :: acc) bs es rest ts
    | _ -> unsupported ()
  in
  let _, spine = Term.spine_view [] term in
  let fields = args 0 [] scope.binders scope.env scope.bound (List.rev spine) in
  Quotation.construct kit.meta
    [ Term.Lit (Term.Metavariable id); Quotation.list kit fields ]

(* Keep the checked endpoints of an equality created by checkType unknown.
   Only expose a local spine when each argument is its original variable. *)
let checked_source (r : Values.run) (ctx : Session.ctx) domain =
  let e = r.e in
  let rec variables level binders env bound =
    Term.tick e.core;
    match (binders, env, bound) with
    | [], [], [] -> level = 0
    | ( (binder : Term.binder) :: bs,
        { Term.operand_raw = Term.VRigid (slot, []) } :: es,
        true :: rest ) ->
        slot = level - 1
        && (not (binder.erased || binder.irrelevant))
        && variables slot bs es rest
    | _ -> false
  in
  if ctx.level > r.origin.level then Some domain
  else
    match Term.spine_view [] domain with
    | Term.Def id, [ level; _; _; _ ]
      when Session.builtin e "EQUALITY" = Some id
           && ctx.env == r.origin.env && r.clause = None && r.inserted = []
           && r.excluded = Values.No_exclusions
           && r.kit.order = None && (not r.speculating)
           && (not (Eval.rewriting_active e.core))
           && variables ctx.level ctx.binders ctx.env ctx.bound ->
        (* The checked type argument can determine an omitted universe. *)
        (match Term.spine_view [] level with
        | Term.Meta m, _ when not (Term.meta_solved e.core m) -> Metas.settle e
        | _ -> ());
        Some (Unify.instantiate_solved e.core ctx.level domain)
    | _ -> None

let local_hole (r : Values.run) ctx hole type_ source =
  let meta =
    match Term.spine_view [] hole with
    | Term.Meta meta, _ -> meta
    | _ -> raise (Term.Internal "a tactic's hole is a metavariable")
  in
  r.holes := Session.Generated.add meta (hole, type_, ctx, source) !(r.holes);
  let reflected =
    if ctx.level > r.origin.level || Option.is_some source then
      syntax r ctx meta hole
    else
      Term.App
        ( Term.App (Term.Con r.kit.meta, Term.Lit (Term.Metavariable meta)),
          Term.Con r.kit.nil )
  in
  Session.eval r.e ctx reflected

let reflect_hole r ctx hole type_ = local_hole r ctx hole type_ None

(* An extended context may be reconstructed under a lambda. Require the
   original prefix by identity. Every new slot must bind itself at the
   same domain and modality, and the domain can only use earlier slots. *)
let equivalent ?(product = false) (r : Values.run) (scope : Session.ctx)
    (ctx : Session.ctx) =
  let core = r.e.core in
  let closed i ty =
    let safe = ref true in
    let term = Eval.quote core i ty in
    Context.iter_free_levels i
      (fun j -> if j < 0 || j >= i then safe := false)
      term;
    !safe && not (Instances.exists_meta (fun _ -> true) term)
  in
  let rec loop i xs ys =
    Term.tick core;
    if i = r.origin.level then
      xs.Context.env == r.origin.env
      && ys.Context.env == r.origin.env
      && xs.types == r.origin.types && ys.types == r.origin.types
      && xs.binders == r.origin.binders
      && ys.binders == r.origin.binders
      && xs.bound == r.origin.bound && ys.bound == r.origin.bound
      && xs.telescope == r.origin.telescope
      && ys.telescope == r.origin.telescope
    else
      match (xs, ys) with
      | ( {
            env = { operand_raw = Term.VRigid (s, []) } :: _;
            bound = true :: _;
            binders = a :: _;
            types = t :: _;
            _;
          },
          {
            env = { operand_raw = Term.VRigid (d, []) } :: _;
            bound = true :: _;
            binders = b :: _;
            types = u :: _;
            _;
          } )
        when s = i - 1
             && d = s
             && a.visibility = b.visibility
             && (not (a.irrelevant || b.irrelevant || a.erased || b.erased))
             && (if product then
                   Term.equal_terms (Eval.quote core s t) (Eval.quote core s u)
                 else closed s t && closed s u)
             && Unify.convertible core s t u ->
          loop s (Context.truncate xs s) (Context.truncate ys s)
      | _ -> false
  in
  scope.level = ctx.level
  && scope.level > r.origin.level
  && r.clause = None && r.inserted = [] && r.kit.order = None
  && loop scope.level scope ctx

(* Only the original scope and a single extension with the exact same
   domain can replay an open product. Conversion alone could identify
   two distinct implicit parameters after further solving. *)
let check_scope (r : Values.run) (ctx : Session.ctx) = function
  | Values.Instance_body scope when not (equivalent r scope ctx) ->
      Session.unsupported r.e r.token "an instance body outside its binder"
  | Values.Product_component scope ->
      let valid =
        if scope.env == r.origin.env then
          ctx.env == scope.env && ctx.types == scope.types
          && ctx.binders == scope.binders
        else
          scope.level = r.origin.level + 1
          && equivalent ~product:true r scope ctx
      in
      if not valid then
        Session.unsupported r.e r.token "a product component outside its binder"
  | _ -> ()

let trial_hole (r : Values.run) (ctx : Session.ctx) domain =
  Quotation.reflect r.e r.kit ctx.level ctx.env
    (List.map Option.some ctx.types)
    domain None

let matches (r : Values.run) (ctx : Session.ctx) value id args
    (domain, _, (scope : Session.ctx), source) =
  let exact term = Term.equal_terms (Session.quote r.e ctx value) term in
  if Session.Generated.mem id !(r.local_domains) then
    scope.env == ctx.env
    && (not (Term.meta_solved r.e.core id))
    && exact (trial_hole r ctx domain)
  else if scope.level > r.origin.level then
    (scope.env == ctx.env || equivalent r scope ctx)
    && exact (syntax r scope id domain)
  else if Option.is_some source then
    scope.env == ctx.env && exact (syntax r scope id domain)
  else args = [] && scope.env == ctx.env

(* Forcing a closed goal through an alias loses pointer identity. *)
let closed_alias (r : Values.run) (ctx : Session.ctx) checked
    (p : Session.problem) =
  let e, core = (r.e, r.e.core) in
  ctx.level = 0 && p.exposed = [] && e.operand_goal = None
  && r.excluded = Values.No_exclusions
  && r.clause = None && r.inserted = [] && r.kit.order = None
  &&
  match (checked, Session.Generated.min_binding_opt !(r.holes)) with
  | Term.Meta m, Some (first, (hole, _, _, _))
    when m = first && hole == checked && not (Term.meta_solved core m) -> (
      match Term.spine_view [] (Term.global core p.owner).type_ with
      | Term.Def fn, args ->
          Option.is_some
            (Reflected_clauses.restricted_clause ~alias:true e 0 [] fn args)
      | _ -> false)
  | _ -> false

(* A solved hole made under extendContext can supply a generated branch's
   body. Only replay an exact projection of one field. The original spine
   has no clause slots, and the compiler inserts a scrutinee and its
   fields before introducing the telescope aliases. *)
let generated (r : Values.run) (ctx : Session.ctx) value id
    (domain, target, (scope : Session.ctx), source) =
  let e = r.e and root = r.origin in
  let width = scope.level - root.level in
  let rigid value =
    match Eval.force e.core value with
    | Term.VRigid (slot, []) -> slot
    | _ -> -1
  in
  let slot ctx i =
    rigid (Eval.force_operand e.core (List.nth ctx.Context.env i))
  in
  let explicit (b : Term.binder) =
    b.visibility = Term.Explicit && not (b.irrelevant || b.erased)
  in
  let prefix () =
    let outer = Context.truncate scope root.level in
    let copy = Context.truncate ctx root.level in
    let same a b =
      Term.tick e.core;
      a == b
    in
    let rec direct level = function
      | [] -> level = 0
      | v :: vs ->
          Term.tick e.core;
          rigid (Eval.force_operand e.core v) = level - 1
          && direct (level - 1) vs
    in
    outer.env == root.env && outer.types == root.types
    && outer.binders == root.binders
    && outer.bound == root.bound
    && List.for_all2 same root.types copy.types
    && List.for_all2 same root.bound copy.bound
    && List.for_all2
         (fun a b -> explicit a && explicit b)
         root.binders copy.binders
    && direct root.level copy.env
  in
  let rec projection n = function
    | Term.Lam (_, body) when n > 0 ->
        Term.tick e.core;
        projection (n - 1) body
    | Term.Var i when n = 0 && i >= 0 && i < width -> Some i
    | _ -> None
  in
  match (r.clause, source) with
  | Some clause, Some _
    when width > 0 && width <= 8
         && Array.length clause.slots = width
         && clause.base = ctx.level
         && ctx.level = root.level + 1 + (2 * width)
         && clause.outer.env == root.env
         && !(r.catching) = 0 && (not r.speculating) && r.inserted = []
         && r.kit.order = None
         && (not (Eval.rewriting_active e.core))
         && r.excluded = Values.No_exclusions
         && id >= 0
         && id < Term.meta_count e.core
         && not (Session.Generated.mem id !(r.local_domains)) -> (
      let rec slots i =
        if i = width then true
        else
          let level = root.level + width - i in
          let t = rigid (List.nth scope.types i) in
          clause.slots.(i) = Some (ctx.level - i - 1)
          && t >= 0 && t < root.level
          && rigid (List.nth ctx.types i) = t
          && rigid (List.nth ctx.types (width + i)) = t
          && slot ctx i = level
          && slot ctx (width + i) = level
          && slot scope i = scope.level - i - 1
          && List.nth scope.bound i
          && (not (List.nth ctx.bound i))
          && List.nth ctx.bound (width + i)
          && explicit (List.nth scope.binders i)
          && explicit (List.nth ctx.binders i)
          && explicit (List.nth ctx.binders (width + i))
          && slots (i + 1)
      in
      let index =
        match e.core.metas.(id).solution with
        | Some (Term.VLam (_, { env = []; body })) ->
            projection (scope.level - 1) body
        | _ -> None
      in
      match index with
      | Some i
        when slots 0 && prefix ()
             && Term.equal_terms
                  (Session.quote e ctx value)
                  (syntax { r with clause = None } scope id domain)
             && rigid (Session.eval e scope domain) = scope.level - 1 - i
             && Unify.convertible e.core ctx.level (List.nth ctx.types i) target
        ->
          Heads.relevant_use e ctx r.token i;
          Some (Term.Var i, List.nth ctx.types i, ctx, None)
      | _ -> None)
  | _ -> None
