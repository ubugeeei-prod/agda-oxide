(* The holes that a run makes: how each is shown to the metaprogram, and
   whether syntax that names one is still valid where it is used. *)

(* [checkType unknown] under an extended telescope reflects the arguments
   of its fresh meta. Keep their original visibility and order. *)
let syntax (r : Tc_run.t) (scope : Session.ctx) id term =
  let kit = r.kit in
  let unsupported () =
    Session.unsupported r.e r.token "a non-variable telescope for a local hole"
  in
  if not (Tc_run.plain_numbering r) then unsupported ();
  let rec arguments index shown binders env bound terms =
    Term.tick r.e.core;
    match (binders, env, bound, terms) with
    | [], [], [], [] when index = scope.level -> shown
    | ( (binder : Term.binder) :: binders,
        { Term.operand_raw = Term.VRigid (slot, []) } :: env,
        true :: bound,
        Term.Var variable :: terms )
      when index = variable
           && slot = scope.level - 1 - index
           && (not binder.erased) && not binder.irrelevant ->
        let reflected =
          Quotation.construct kit.var
            [ Term.Lit (Term.Nat index); Term.Con kit.nil ]
        in
        arguments (index + 1)
          (Quotation.arg kit binder reflected :: shown)
          binders env bound terms
    | _ -> unsupported ()
  in
  let _, spine = Term.spine_view [] term in
  let shown =
    arguments 0 [] scope.binders scope.env scope.bound (List.rev spine)
  in
  Quotation.construct kit.meta
    [ Term.Lit (Term.Metavariable id); Quotation.list kit shown ]

(* Whether every position of the context is an ordinary variable. *)
let only_variables core (ctx : Session.ctx) =
  let rec check level binders env bound =
    Term.tick core;
    match (binders, env, bound) with
    | [], [], [] -> level = 0
    | ( (binder : Term.binder) :: binders,
        { Term.operand_raw = Term.VRigid (slot, []) } :: env,
        true :: bound ) ->
        slot = level - 1
        && (not (binder.erased || binder.irrelevant))
        && check slot binders env bound
    | _ -> false
  in
  check ctx.level ctx.binders ctx.env ctx.bound

(* Keep the checked endpoints of an equality created by checkType unknown.
   Only expose a local spine when each argument is its original variable. *)
let checked_source (r : Tc_run.t) (ctx : Session.ctx) domain =
  let e = r.e in
  if ctx.level > r.origin.level then Some domain
  else
    match Term.spine_view [] domain with
    | Term.Def id, [ level; _; _; _ ]
      when Session.builtin e "EQUALITY" = Some id
           && Tc_run.at_origin r ctx && Tc_run.unrestricted r
           && Tc_run.plain_numbering r && (not r.speculating)
           && (not (Eval.rewriting_active e.core))
           && only_variables e.core ctx ->
        (* The checked type argument can determine an omitted universe. *)
        (match Term.spine_view [] level with
        | Term.Meta meta, _ when not (Term.meta_solved e.core meta) ->
            Metas.settle e
        | _ -> ());
        Some (Unify.instantiate_solved e.core ctx.level domain)
    | _ -> None

let local_hole (r : Tc_run.t) (ctx : Session.ctx) hole type_ source =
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
      Quotation.construct r.kit.meta
        [ Term.Lit (Term.Metavariable meta); Term.Con r.kit.nil ]
  in
  Session.eval r.e ctx reflected

let reflect_hole r ctx hole type_ = local_hole r ctx hole type_ None

let trial_hole (r : Tc_run.t) (ctx : Session.ctx) domain =
  Quotation.reflect r.e r.kit ctx domain None

(* Whether [value] is the syntax that the run gave for the hole [id], applied
   to [arguments], in a context where it still means the same. *)
let matches (r : Tc_run.t) (ctx : Session.ctx) value id arguments
    ((hole, _, scope, source) : Tc_run.hole) =
  let is_same term = Term.equal_terms (Session.quote r.e ctx value) term in
  if Session.Generated.mem id !(r.local_domains) then
    scope.env == ctx.env
    && (not (Term.meta_solved r.e.core id))
    && is_same (trial_hole r ctx hole)
  else if scope.level > r.origin.level then
    (scope.env == ctx.env || Hole_scopes.equivalent r scope ctx)
    && is_same (syntax r scope id hole)
  else if Option.is_some source then
    scope.env == ctx.env && is_same (syntax r scope id hole)
  else arguments = [] && scope.env == ctx.env

(* Forcing a closed goal through an alias loses pointer identity. *)
let closed_alias (r : Tc_run.t) (ctx : Session.ctx) checked
    (p : Session.problem) =
  let e = r.e in
  ctx.level = 0 && p.exposed = [] && e.operand_goal = None
  && Tc_run.unrestricted r && Tc_run.plain_numbering r
  &&
  match (checked, Session.Generated.min_binding_opt !(r.holes)) with
  | Term.Meta meta, Some (first, (hole, _, _, _))
    when meta = first && hole == checked && not (Term.meta_solved e.core meta)
    -> (
      match Term.spine_view [] (Term.global e.core p.owner).type_ with
      | Term.Def id, arguments ->
          Option.is_some
            (Restricted_clauses.unfolded ~alias:true e 0 [] id arguments)
      | _ -> false)
  | _ -> false
