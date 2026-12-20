module Values = Reflection_values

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
let equivalent (r : Values.run) (scope : Session.ctx) (ctx : Session.ctx) =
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
             && closed s t && closed s u
             && Unify.convertible core s t u ->
          loop s (Context.truncate xs s) (Context.truncate ys s)
      | _ -> false
  in
  scope.level = ctx.level
  && scope.level > r.origin.level
  && r.clause = None && r.inserted = [] && r.kit.order = None
  && loop scope.level scope ctx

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
