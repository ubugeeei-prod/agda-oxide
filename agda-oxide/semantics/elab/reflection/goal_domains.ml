(* The written form of a goal's type, where evaluating it would unfold the
   definitions that a metaprogram can observe. *)

let substitute = Written_terms.substitute

(* Read a solved binary relation at fresh endpoints before substituting
   the written operands. Evaluating the whole application would unfold
   definitions that a proof macro can observe inside its path. *)
let path_domain ?(builtin = false) e ctx term =
  let core = e.Session.core and level = ctx.Context.level in
  let known relation =
    match Term.spine_view [] relation with
    | Term.Meta meta, _ -> Term.meta_solved core meta
    | Term.Def id, _ -> builtin && Session.builtin e "PATH" = Some id
    | _ -> false
  in
  match term with
  | Term.App (Term.App (relation, left), right)
    when Options.cubical e.options <> `None && known relation -> (
      let first =
        Eval.apply core (Session.eval e ctx relation) (Term.VRigid (level, []))
      in
      let both = Eval.apply core first (Term.VRigid (level + 1, [])) in
      match Eval.force core both with
      | Term.VDef (id, _) as path when Session.builtin e "PATHP" = Some id ->
          substitute core [ right; left ] (Eval.quote core (level + 2) path)
      | _ -> term)
  | _ -> term

(* A notation field can be a product former. Contract the projection
   on an actual constructor and the plain clause implementing that field.
   In particular do not evaluate the family under the product binder. *)
let projected_product e level excluded id args =
  let core = e.Session.core in
  let exception Stuck in
  let plain id =
    id >= 0
    && (not (Term.global core id).sealed)
    && (not (List.mem id excluded))
    && Term.rewrite_rules_for core id = []
  in
  let rec apply args body =
    Term.tick core;
    match (args, body) with
    | arg :: rest, Term.Lam (_, body) ->
        apply rest (substitute core [ arg ] body)
    | [], Term.Pi (b, dom, Term.App (Term.Lam (_, body), Term.Var 0)) ->
        Term.Pi (b, dom, substitute core [ Term.var 0 ] body)
    | [], Term.Pi _ -> body
    | _ -> raise Stuck
  in
  let rec clause env args tree =
    Term.tick core;
    match (args, tree) with
    | arg :: rest, Term.Bind next -> clause (arg :: env) rest next
    | _, Term.Body body -> apply args (substitute core env body)
    | _ -> raise Stuck
  in
  let implement impl args =
    match Term.spine_view [] impl with
    | Term.Def fn, params when plain fn -> (
        match (Term.global core fn).definition with
        | Term.Function { tree = Some tree; builtin = None; _ } ->
            clause [] (params @ args) tree
        | _ -> raise Stuck)
    | _ -> apply args impl
  in
  let need = function Some x -> x | None -> raise Stuck in
  try
    if not (plain id) then raise Stuck;
    let origin, width = need (Session.projection_site e id) in
    let record, field = need (Session.Ids.find_opt e.session.fields origin) in
    if not (plain origin) then raise Stuck;
    match Context.drop width args with
    | receiver :: rest -> (
        match Term.spine_view [] receiver with
        | Term.Con ctor, fields
          when (Term.constructor_info core ctor).datatype = record ->
            let result = implement (need (List.nth_opt fields field)) rest in
            Some (Unify.instantiate_solved core level result)
        | _ -> None)
    | [] -> None
  with Stuck -> None

(* A transparent arrow wrapper may put its last parameter directly in
   domain position. Never unfold an arbitrary field type here. *)
let wrapped_domain core term =
  let rec arrow args tree =
    Term.tick core;
    match (args, tree) with
    | _ :: rest, Term.Bind body -> arrow rest body
    | [], Term.Body (Term.Pi (b, Term.Var 0, _))
      when b.visibility = Term.Explicit ->
        true
    | _ -> false
  in
  match Term.spine_view [] term with
  | Term.Def wrapper, args when wrapper <> Term.erased -> (
      match (Term.global core wrapper).definition with
      | Term.Function { tree = Some tree; _ } -> (
          match List.rev args with
          | arg :: _ when arrow args tree -> Some arg
          | _ -> None)
      | _ -> None)
  | _ -> None

(* When an application wrapper hides the domain of a reversal,
   recover the endpoints from the written result. The caller must
   compare the reconstructed domain with the actual hole type. *)
let reversed_path e (ctx : Context.t) (p : Session.problem) fn =
  let core = e.Session.core in
  let rec reversal args signature =
    Term.tick core;
    match (args, signature) with
    | _ :: rest, Term.Pi (_, _, body) -> reversal rest body
    | ( [],
        Term.Pi
          ( binder,
            Term.App (Term.App (Term.Var r, Term.Var 1), Term.Var 0),
            Term.App (Term.App (Term.Var s, Term.Var 1), Term.Var 2) ) ) ->
        binder.visibility = Term.Explicit && r >= 2 && s = r + 1
    | _ -> false
  in
  match fn with
  | Term.App (_, arg)
    when p.owner >= 0 && p.boundaries = [] && p.ctx.level = ctx.level -> (
      match Term.spine_view [] arg with
      | Term.Def id, args
        when id >= 0 && reversal args (Term.global core id).type_ -> (
          match
            Written_terms.signature_in_context core ctx ctx.level
              (Term.global core p.owner).type_
          with
          | Some (Term.App (Term.App (rel, left), right)) -> (
              match Term.spine_view [] rel with
              | Term.Def path, [ _; _ ]
                when Session.builtin e "PATH" = Some path ->
                  Some
                    (path_domain ~builtin:true e ctx
                       (Term.App (Term.App (rel, right), left)))
              | _ -> None)
          | _ -> None)
      | _ -> None)
  | _ -> None
