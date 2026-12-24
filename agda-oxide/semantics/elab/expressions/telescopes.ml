(* The parameters of a module, a datatype, or a record. The generalizable
   variables their types mention are bound before them, as hidden
   parameters. Unlike in a signature this is decided before the types are
   elaborated: a variable is bound once for the telescope, except that a
   level which a variable's type mentions is that variable's own. *)

(* Whether a generalizable variable is declared to be a level. *)
let is_level e (ctx : Session.ctx) index =
  let variable = e.Session.session.generalizables.(index) in
  match variable.Session.variable_type.form with
  | Parse.Ident -> (
      match
        Eval.force e.core
          (Session.eval e ctx
             (Generalization.in_source e variable (fun origin ->
                  let captured =
                    Generalization.captured_context origin variable ctx
                  in
                  fst
                    (Expression.check_type origin captured
                       variable.variable_type))))
      with
      | Term.VDef (id, []) -> id = Term.level_type
      | _ -> false)
  | _ -> false

(* Whether the type of a variable is written with a hole, as in [d : D _].
   Only the parameters together show whether they determine it. *)
let has_hole e variable =
  let type_ = variable.Session.variable_type in
  Generalization.in_source e variable (fun origin ->
      let rec search token =
        token <= type_.Parse.last
        && (Lex.kind origin.Session.tokens token = Lex.Underscore
           || search (token + 1))
      in
      search type_.first)

let dependencies e ctx variable =
  Generalization.in_source e variable (fun origin ->
      let captured = Generalization.captured_context origin variable ctx in
      List.rev
        (Generalization.generalized origin captured []
           variable.Session.variable_type []))

let hidden_level e ctx name =
  Session.bind e ctx ""
    {
      Term.name;
      visibility = Term.Implicit;
      irrelevant = false;
      erased = false;
      flat = false;
      tactic = None;
      transport_levels = Term.Unknown_levels;
    }
    (Term.VDef (Term.level_type, []))

(* The metavariables that stand for levels a type checked since [mark]
   leaves open, each with its obligation. *)
let open_levels e ctx mark =
  List.filter_map
    (fun obligation ->
      Option.map
        (fun (meta, _) -> (meta, obligation))
        (Generalization.open_level e ctx mark obligation))
    e.Session.obligations
  |> List.sort_uniq (fun (left, _) (right, _) -> Int.compare left right)

(* The type of a generalizable variable in a context that binds what it
   mentions, given as slots by name. A level that the type leaves open, as
   in [Whatever : Set _], is generalized as well: it becomes a hidden level
   before the variable. *)
let generalized_type (e : Session.state) (ctx : Context.t) variable dependencies
    =
  let mark = Term.meta_count e.core in
  let type_ =
    Generalization.in_source e variable (fun origin ->
        let captured =
          Generalization.captured_context ~dependencies origin variable ctx
        in
        fst
          (Expression.check_type origin captured variable.Session.variable_type))
  in
  Metas.settle e;
  match open_levels e ctx mark with
  | [] -> (ctx, Session.eval e ctx type_)
  | levels ->
      let term =
        Generalization.abstract_metas
          ~arity:(Generalization.bound_arity ctx)
          (List.map fst levels)
          (Session.quote_type e ctx (Session.eval e ctx type_))
      in
      (* The metavariables themselves are of no further use. *)
      List.iter
        (fun (_, obligation) ->
          Unify.equate e.core obligation.Session.obligation_ctx.level
            (Eval.force e.core obligation.obligation_meta)
            Term.zero_level)
        levels;
      let ctx =
        List.fold_left (fun ctx _ -> hidden_level e ctx "ℓ") ctx levels
      in
      (ctx, Session.eval e ctx term)

(* Bind a generalizable variable once for the telescope, after the variables
   that its type mentions. [bound] maps variables to their slots. A variable
   that only the type of [owner] mentions belongs to it, as in [Δ.n]. The
   plain name stays free for a declaration to generalize again. *)
let rec bind_generalized ?owner e (ctx : Context.t) ~written aliases bound index
    =
  if List.mem_assoc index !bound then ctx
  else
    let variables = e.Session.session.generalizables in
    let variable = variables.(index) in
    (* Even a level explicitly mentioned earlier in the telescope is
       instantiated afresh when it occurs in a variable's type. *)
    let own, shared =
      List.partition
        (fun (index, _) -> is_level e ctx index)
        (dependencies e ctx variable)
    in
    let spelling =
      let name = Generalization.variable_spelling aliases index variable in
      match owner with
      | Some owner when not (List.mem_assoc index written) -> owner ^ "." ^ name
      | _ -> name
    in
    let ctx =
      List.fold_left
        (fun ctx (index, _) ->
          bind_generalized ~owner:spelling e ctx ~written aliases bound index)
        ctx shared
    in
    let first_own = ctx.level in
    let ctx =
      List.fold_left
        (fun ctx (index, _) ->
          let level = variables.(index).Session.variable in
          hidden_level e ctx (spelling ^ "." ^ level))
        ctx own
    in
    let own =
      List.mapi (fun offset (_, name) -> (first_own + offset, name)) own
    in
    let shared =
      List.map (fun (index, name) -> (List.assoc index !bound, name)) shared
    in
    let ctx, type_ = generalized_type e ctx variable (own @ shared) in
    bound := (index, ctx.level) :: !bound;
    Session.bind e ctx spelling
      { variable.variable_binder with Term.name = spelling }
      type_

(* A relation defined over precisely the module parameters can be
   opened once without substitution. Keep its field calls, but compare
   the fields rather than inferring discarded indices from the name. *)
let relation_body core term =
  let rec expose count = function
    | Term.Bind rest when count > 0 -> expose (count - 1) rest
    | Term.Body body when count = 0 -> Some body
    | _ -> None
  in
  let rec application count = function
    | Term.App (f, Term.Var i) when i = count ->
        Term.tick core;
        application (count + 1) f
    | Term.Def id when id >= 0 && count >= 2 -> (
        match Term.global core id with
        | {
         Term.definition = Term.Function { tree = Some tree; builtin = None; _ };
         sealed = false;
         _;
        } ->
            expose count tree
        | _ -> None)
    | _ -> None
  in
  application 0 term

(* Keep checked syntax only under an unchanged telescope. An importer
   can compare by arguments even when this module uses unique inference. *)
let relation_domain e (ctx : Session.ctx) body type_ =
  let core = e.Session.core in
  let rec variables level = function
    | [] -> level = 0
    | { Term.operand_raw = Term.VRigid (i, []) } :: rest when i = level - 1 ->
        Term.tick core;
        variables i rest
    | _ -> false
  in
  let stable () =
    ctx.level <= 64
    && variables ctx.level ctx.env
    && core.operand_capture = None
    && not (Eval.rewriting_active core)
  in
  match body with
  | Term.App
      ( Term.App (_, Term.Var 2),
        Term.App
          (Term.App (_, (Term.Var 1 | Term.Lam (_, Term.Var 2))), Term.Var 0) )
    when stable () -> (
      (* For [f ~ g ∘ h], reading the pointwise relation back can
         erase the application of [h] before the client sees it. *)
      match Eval.force core type_ with Term.VPi _ -> Some body | _ -> None)
  | Term.App (Term.App (_, Term.Var 1), Term.Var 0) when stable () -> (
      match Eval.force core type_ with
      | Term.VDef (id, _)
        when id >= 0 && Term.eta_record core id
             && Array.length (Term.datatype_info core id).projections = 2 ->
          relation_body core body
      | _ -> None)
  | _ -> None

(* What the telescope of a module, a datatype or a record allows. *)
type telescope = {
  patterns : bool;
  local : (Session.ctx -> Parse.telescope_declaration -> Session.ctx) option;
      (** Elaborates a declaration among the parameters of a module. *)
  checks_instances : bool;
      (** Whether to warn when instance search cannot use a parameter. *)
}

(* Agda's [TacticAttributeNotAllowed], after ignoring a tactic on
   an explicit or instance parameter. *)
let refuse_tactic e (binding : Parse.binding) =
  match
    Metas.hidden_tactic e
      (Operators.visibility_of binding.visibility)
      binding.tactic
  with
  | None -> ()
  | Some (tactic : Parse.expr) ->
      Session.fail e tactic.first "The @tactic attribute is not allowed here"

let bind_name ?written (e : Session.state) ctx (binding : Parse.binding)
    spelling type_ =
  let label =
    match binding.pattern with
    | Some { form = Parse.Named (label, _); _ } -> Session.text e label
    | _ -> spelling
  in
  Context.bind ?written e.core ctx
    (if spelling = "_" then "" else spelling)
    {
      (Term.explicit label) with
      visibility = Operators.visibility_of binding.visibility;
      irrelevant = binding.irrelevant;
      erased = Parse.is_erased binding.erasure;
      flat = Parse.is_flat binding.erasure;
    }
    type_

(* The type of a parameter. [shared] is the annotation of the previous
   binding with its value. *)
let parameter_type telescope (e : Session.state) ctx shared
    (binding : Parse.binding) origin =
  Term.set_origin e.core origin;
  match binding.type_ with
  | Some type_ -> (
      match shared with
      | Some (previous, value) when previous == type_ -> value
      (* In a module, a later parameter or the body may force the
         shared hole to Level. Leave it due at module close. *)
      | _
        when e.core.level_universe
             && Option.is_some telescope.local
             && type_.form = Parse.Underscore ->
          Term.set_origin e.core type_.first;
          Session.eval e ctx (Context.fresh_meta e.core ctx)
      | _ -> Expression.annotation_type e ctx type_)
  | None -> Session.eval e ctx (Context.fresh_meta e.core ctx)

(* Keep the domain of a module parameter as it was written. *)
let remember_domain (e : Session.state) (ctx : Session.ctx)
    (inner : Session.ctx) body =
  e.parameter_domains <-
    (inner.env, { Term.env = ctx.env; body }) :: e.parameter_domains

(* [((a , b) : T)] and [(p@(a , b) : T)]: one parameter, and names
   for its parts that are definitions inside the module. *)
let bind_pattern (e : Session.state) ctx (binding : Parse.binding) pattern type_
    =
  let spelling =
    match binding.names with
    | name :: _ -> Operators.binder_spelling e name
    | [] -> "_"
  in
  let inner = bind_name e ctx binding spelling type_ in
  let private_ = e.private_ and defined = e.defined in
  e.private_ <- true;
  e.defined <- [];
  Binders.bind_pattern e inner
    (Operators.tree_of ~sections:false e inner pattern)
    (Term.Var 0) type_;
  let inner = Context.hide e.defined inner in
  e.private_ <- private_;
  e.defined <- defined;
  inner

(* A module parameter whose annotation belongs to it alone. *)
let bind_annotated (e : Session.state) ctx (binding : Parse.binding)
    (annotation : Parse.expr) name =
  Term.set_origin e.core name;
  let body, type_ =
    Session.erased_position e true (fun () ->
        let body, _ = Expression.check_type e ctx annotation in
        (body, Session.eval e ctx body))
  in
  let written =
    if
      Option.is_some (Session.builtin e "AGDATCMINFERTYPE")
      || Option.is_some e.generalizing
      || binding.visibility <> Parse.Explicit
      || e.core.call_inference <> Term.Unique
    then None
    else
      match annotation.form with
      | Parse.Ident | Parse.Raw_app _ -> relation_domain e ctx body type_
      | _ -> None
  in
  let inner =
    bind_name ?written e ctx binding (Operators.binder_spelling e name) type_
  in
  (* Reflection may be imported after the module header. *)
  remember_domain e ctx inner body;
  (inner, type_)

(* An inferred domain is a type. Like a written
   annotation it can depend on erased parameters. *)
let bind_untyped telescope (e : Session.state) (binding : Parse.binding) ctx
    name =
  Term.set_origin e.core name;
  let body = Context.fresh_meta e.core ctx in
  let type_ = Session.eval e ctx body in
  let inner =
    bind_name e ctx binding (Operators.binder_spelling e name) type_
  in
  if Option.is_some telescope.local then remember_domain e ctx inner body;
  inner

(* Bind the names of one binding. Also return the type of its annotation,
   which the next binding may share. *)
let bind_one telescope (e : Session.state) ctx shared (binding : Parse.binding)
    =
  let parameter_type = parameter_type telescope e ctx shared binding in
  match (binding.local, binding.pattern, binding.type_, binding.names) with
  | Some declaration, _, _, _ -> (
      match telescope.local with
      | Some elaborate -> (elaborate ctx declaration, None)
      | None ->
          let token =
            match declaration with
            | Local_open { token; _ } | Local_let (token, _) -> token
          in
          Session.unsupported e token "a declaration in this telescope")
  | None, Some { form = Parse.Named (_, inner); _ }, _, _ ->
      let type_ = parameter_type inner.first in
      let spelling = Operators.binder_spelling e inner.first in
      (bind_name e ctx binding spelling type_, Some type_)
  | None, Some pattern, _, _ ->
      if not telescope.patterns then
        Session.unsupported e pattern.first "a pattern in a parameter telescope";
      let type_ = parameter_type pattern.first in
      (bind_pattern e ctx binding pattern type_, Some type_)
  | None, None, Some annotation, [ name ]
    when Option.is_some telescope.local
         && Option.is_none shared
         && (annotation.form <> Parse.Underscore
            || (not e.core.level_universe)
            || Option.is_some (Session.builtin e "AGDATCMINFERTYPE")) ->
      let inner, type_ = bind_annotated e ctx binding annotation name in
      (inner, Some type_)
  | None, None, Some _, first :: _ ->
      let type_ = parameter_type first in
      let bind ctx name =
        bind_name e ctx binding (Operators.binder_spelling e name) type_
      in
      (List.fold_left bind ctx binding.names, Some type_)
  | None, None, _, names ->
      (List.fold_left (bind_untyped telescope e binding) ctx names, None)

let rec bind_bindings telescope e ctx shared = function
  | [] -> ctx
  | (binding : Parse.binding) :: rest ->
      refuse_tactic e binding;
      let inner, type_ = bind_one telescope e ctx shared binding in
      (* Each shared domain is checked once, in the context before
         the parameter enters scope. *)
      (match (binding.type_, type_) with
      | Some annotation, Some type_
        when binding.visibility = Parse.Instance
             && telescope.checks_instances && Option.is_none shared ->
          Expression.parameter_instance_domain e ctx annotation type_
      | _ -> ());
      let shared =
        match (binding.type_, type_, rest) with
        | Some previous, Some type_, { Parse.type_ = Some next; _ } :: _
          when previous == next ->
            Some (previous, type_)
        | _ -> None
      in
      bind_bindings telescope e inner shared rest

(* The generalizable variables that the parameters mention, in order. *)
let mentioned_variables e ctx (params : Parse.binding list) signature =
  let mentioned bound type_ found =
    match type_ with
    | Some type_ -> Generalization.generalized e ctx bound type_ found
    | None -> found
  in
  let bound, found =
    List.fold_left
      (fun (bound, found) (binding : Parse.binding) ->
        let found = mentioned bound binding.type_ found in
        (List.map (Session.text e) binding.names @ bound, found))
      ([], []) params
  in
  (* A record has no indices: what its sort mentions is a parameter too. *)
  List.rev (mentioned bound signature found)

(* A trailing pattern needs its projections in the final telescope.
   When all generalized variables already occur in the typed prefix,
   infer that prefix first and bind the pattern in the resulting scope. *)
let split_trailing_pattern e ctx (params : Parse.binding list) =
  match List.rev params with
  | ({ Parse.pattern = Some _; type_ = Some type_; local = None; _ } as last)
    :: (_ :: _ as reversed) ->
      let bound =
        List.concat_map
          (fun (binding : Parse.binding) ->
            List.map (Session.text e) binding.names)
          reversed
      in
      if Generalization.generalized e ctx bound type_ [] = [] then
        (List.rev reversed, [ last ])
      else (params, [])
  | _ -> (params, [])

(* Quantify [tail] over the parameters of [inner] that [ctx] lacks. *)
let close_parameters (e : Session.state) (ctx : Session.ctx)
    (inner : Session.ctx) tail =
  let rec close level binders types tail =
    if level = ctx.level then tail
    else
      match (binders, types) with
      | binder :: binders, type_ :: types ->
          Term.tick e.core;
          let level = level - 1 in
          (* Generalization exposes the parameter's head. Keep family
             applications below it, such as the predicate of a Sigma,
             available to lossy comparison under the binder. *)
          let domain =
            if e.core.call_inference = Term.Lossy then
              Eval.quote_signature e.core level (Eval.force e.core type_)
            else Eval.quote e.core level type_
          in
          close level binders types (Term.Pi (binder, domain, tail))
      | _ -> raise (Term.Internal "module parameter telescope")
  in
  close inner.level inner.binders inner.types tail

let rec open_parameters (e : Session.state) (ctx : Session.ctx) type_ =
  Term.tick e.core;
  match Eval.force e.core type_ with
  | Term.VPi (binder, domain, body) ->
      let spelling = if binder.Term.name = "_" then "" else binder.name in
      let inner = Session.bind e ctx spelling binder domain in
      open_parameters e inner
        (Eval.instantiate e.core body (Term.VRigid (ctx.level, [])))
  | Term.VSort _ -> ctx
  | _ -> raise (Term.Internal "generalized parameter telescope")

(* A parameter such as [Reflexive R] can equate the types of the
   arguments of [R] before they become module parameters. Infer all
   of [params] together, then generalize what they leave open. *)
let bind_inferred telescope (e : Session.state) ctx ~aliases token params
    signature =
  let mark = Term.meta_count e.core in
  let scope =
    Generalization.new_scope ~telescope_aliases:aliases ~mark ctx token
  in
  let previous = e.generalizing in
  e.generalizing <- Some scope;
  let inner = bind_bindings telescope e ctx None params in
  let tail =
    match signature with
    | Some type_ -> fst (Expression.check_type e inner type_)
    | None -> Term.Sort (Term.Omega 0)
  in
  Metas.finish_declaration ~defer:true e mark;
  e.generalizing <- previous;
  let closed = close_parameters e ctx inner tail in
  let generalized, _ = Generalization.generalize e ctx scope closed in
  open_parameters e ctx (Session.eval e ctx generalized)

(* Bind the parameters of a module or a datatype. With [generalize], the
   generalizable variables that the parameters' types mention become hidden
   parameters before all of them, as they would become hidden arguments of a
   signature. A name that an earlier parameter binds is that parameter. *)
let bind_parameters ?(generalize = false) ?(infer_generalized = false)
    ?(data_parameters = false) ?(patterns = false) ?local ?signature
    (e : Session.state) (ctx : Session.ctx) (params : Parse.binding list) =
  Session.note_binders e params;
  let telescope =
    {
      patterns;
      local;
      checks_instances =
        Option.is_some local || data_parameters || Option.is_some signature;
    }
  in
  let variable index = e.session.generalizables.(index) in
  let found =
    if generalize then mentioned_variables e ctx params signature else []
  in
  (* Resolve renamings by declaration identity. Two imports may have
     declared different variables with the same original spelling. *)
  let aliases =
    List.filter
      (fun (index, spelling) -> spelling <> (variable index).Session.variable)
      found
  in
  (* Keep direct binding for simple datatype parameters such as [n : Nat].
     Applied domains such as [c : C _ _] need the constraints from the
     whole parameter list before choosing their hidden arguments. *)
  let needs_inference (index, _) =
    match (variable index).Session.variable_type.form with
    | Parse.Ident -> false
    | _ -> true
  in
  (* A mixed record telescope may still have to infer the carrier of a
     generalized variable. Bind closed named domains directly instead.
     Instance goals waiting for an untyped parameter then keep the same
     context as the fields that will determine its type. A module does the
     same unless a variable has a hole for the parameters to fill. *)
  let infer_mixed =
    lazy
      (List.exists (fun (index, _) -> has_hole e (variable index)) found
      || Option.is_some signature
         && List.exists
              (fun ((index, _) as entry) ->
                needs_inference entry
                || dependencies e ctx (variable index) <> [])
              found)
  in
  let prefix, trailing =
    if infer_generalized && patterns && found <> [] && Option.is_none signature
    then split_trailing_pattern e ctx params
    else (params, [])
  in
  match (found, prefix) with
  | [], _ -> bind_bindings telescope e ctx None params
  | _, { names = token :: _; _ } :: _
    when (infer_generalized || Option.is_some signature
         || (data_parameters && List.exists needs_inference found))
         && List.for_all
              (fun (binding : Parse.binding) ->
                binding.local = None && binding.pattern = None
                && (binding.type_ <> None || Lazy.force infer_mixed))
              prefix ->
      let inner =
        bind_inferred telescope e ctx ~aliases token prefix signature
      in
      bind_bindings telescope e inner None trailing
  | _ ->
      let bound = ref [] in
      let outer =
        List.fold_left
          (fun ctx (index, _) ->
            bind_generalized e ctx ~written:found aliases bound index)
          ctx found
      in
      bind_bindings telescope e outer None params
