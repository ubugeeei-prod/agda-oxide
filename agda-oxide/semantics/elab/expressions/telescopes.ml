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

let dependencies e ctx variable =
  Generalization.in_source e variable (fun origin ->
      let captured = Generalization.captured_context origin variable ctx in
      List.rev
        (Generalization.generalized origin captured []
           variable.Session.variable_type []))

let rec bind_generalized e (ctx : Context.t) aliases bound index =
  if List.exists (fun (other, _) -> Int.equal other index) !bound then ctx
  else
    let variable = e.Session.session.generalizables.(index) in
    let dependencies = dependencies e ctx variable in
    (* Even a level explicitly mentioned earlier in the telescope is
       instantiated afresh when it occurs in a variable's type. *)
    let own, shared =
      List.partition (fun (index, _) -> is_level e ctx index) dependencies
    in
    let spelling = Generalization.variable_spelling aliases index variable in
    let ctx =
      List.fold_left
        (fun ctx (index, _) -> bind_generalized e ctx aliases bound index)
        ctx shared
    in
    let first_own = ctx.level in
    let ctx =
      List.fold_left
        (fun ctx (index, _) ->
          let level = e.session.generalizables.(index) in
          Session.bind e ctx ""
            {
              Term.name = spelling ^ "." ^ level.Session.variable;
              visibility = Term.Implicit;
              irrelevant = false;
              erased = false;
              tactic = None;
              transport_levels = Term.Unknown_levels;
            }
            (Term.VDef (Term.level_type, [])))
        ctx own
    in
    let shared =
      List.map (fun (index, name) -> (List.assoc index !bound, name)) shared
    in
    let own =
      List.mapi (fun offset (_, name) -> (first_own + offset, name)) own
    in
    let mark = Term.meta_count e.core in
    let type_ =
      Generalization.in_source e variable (fun origin ->
          let captured =
            Generalization.captured_context ~dependencies:(own @ shared) origin
              variable ctx
          in
          fst (Expression.check_type origin captured variable.variable_type))
    in
    Metas.settle e;
    (* A level that the type leaves open, as in [Whatever : Set _], is
       generalized as well: it becomes a hidden level before the variable. *)
    let open_levels =
      List.filter_map
        (fun obligation ->
          Option.map
            (fun (meta, _) -> (meta, obligation))
            (Generalization.open_level e ctx mark obligation))
        e.obligations
      |> List.sort_uniq (fun (left, _) (right, _) -> Int.compare left right)
    in
    let binder name : Term.binder =
      {
        name;
        visibility = Term.Implicit;
        irrelevant = false;
        erased = false;
        tactic = None;
        transport_levels = Term.Unknown_levels;
      }
    in
    let bind_variable (ctx : Session.ctx) type_ =
      bound := (index, ctx.level) :: !bound;
      Session.bind e ctx spelling
        { variable.variable_binder with Term.name = spelling }
        type_
    in
    match open_levels with
    | [] -> bind_variable ctx (Session.eval e ctx type_)
    | levels ->
        let term =
          Generalization.abstract_metas
            ~arity:(Generalization.bound_arity ctx)
            (List.map fst levels)
            (Session.quote e ctx (Session.eval e ctx type_))
        in
        (* The metavariables themselves are of no further use. *)
        List.iter
          (fun (_, obligation) ->
            Unify.equate e.core obligation.Session.obligation_ctx.level
              (Eval.force e.core obligation.obligation_meta)
              Term.zero_level)
          levels;
        let ctx =
          List.fold_left
            (fun ctx _ ->
              Session.bind e ctx "" (binder "ℓ")
                (Term.VDef (Term.level_type, [])))
            ctx levels
        in
        bind_variable ctx (Session.eval e ctx term)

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

(* Bind the parameters of a module or a datatype. With [generalize], the
   generalizable variables that the parameters' types mention become hidden
   parameters before all of them, as they would become hidden arguments of a
   signature. A name that an earlier parameter binds is that parameter. *)
let bind_parameters ?(generalize = false) ?(infer_generalized = false)
    ?(data_parameters = false) ?(patterns = false) ?local ?signature e
    (ctx : Session.ctx) (params : Parse.binding list) =
  Session.note_binders e params;
  let found =
    if not generalize then []
    else
      let bound, found =
        List.fold_left
          (fun (bound, found) (binding : Parse.binding) ->
            let found =
              match binding.type_ with
              | Some type_ -> Generalization.generalized e ctx bound type_ found
              | None -> found
            in
            (List.map (Session.text e) binding.names @ bound, found))
          ([], []) params
      in
      (* A record has no indices: what its sort mentions is a parameter too. *)
      let found =
        match signature with
        | Some type_ -> Generalization.generalized e ctx bound type_ found
        | None -> found
      in
      List.rev found
  in
  (* Resolve renamings by declaration identity. Two imports may have
     declared different variables with the same original spelling. *)
  let aliases =
    List.filter
      (fun (index, spelling) ->
        spelling <> e.Session.session.generalizables.(index).Session.variable)
      found
  in
  let rec bind_group ctx shared = function
    | [] -> ctx
    | (binding : Parse.binding) :: rest -> (
        (* Agda's [TacticAttributeNotAllowed], after ignoring a tactic on
           an explicit or instance parameter. *)
        Option.iter
          (fun (tactic : Parse.expr) ->
            Session.fail e tactic.first
              "The @tactic attribute is not allowed here")
          (Metas.hidden_tactic e
             (Operators.visibility_of binding.visibility)
             binding.tactic);
        let bind_one ?written ctx spelling type_ =
          Context.bind ?written e.core ctx
            (if spelling = "_" then "" else spelling)
            {
              Term.name =
                (match binding.pattern with
                | Some { form = Parse.Named (label, _); _ } ->
                    Session.text e label
                | _ -> spelling);
              visibility = Operators.visibility_of binding.visibility;
              irrelevant = binding.irrelevant;
              erased = Parse.is_erased binding.erasure;
              tactic = None;
              transport_levels = Term.Unknown_levels;
            }
            type_
        in
        let annotation origin =
          Term.set_origin e.core origin;
          match binding.type_ with
          | Some type_ -> (
              match shared with
              | Some (previous, value) when previous == type_ -> value
              (* In a module, a later parameter or the body may force the
                 shared hole to Level. Leave it due at module close. *)
              | _
                when e.core.level_universe && Option.is_some local
                     && type_.form = Parse.Underscore ->
                  Term.set_origin e.core type_.first;
                  Session.eval e ctx (Context.fresh_meta e.core ctx)
              | _ -> Expression.annotation_type e ctx type_)
          | None -> Session.eval e ctx (Context.fresh_meta e.core ctx)
        in
        let continue_with_type inner type_ =
          (* Each shared domain is checked once, in the context before
             the parameter enters scope. *)
          (match binding.type_ with
          | Some annotation
            when binding.visibility = Parse.Instance
                 && (Option.is_some local || data_parameters
                   || Option.is_some signature)
                 && Option.is_none shared ->
              Expression.parameter_instance_domain e ctx annotation type_
          | _ -> ());
          let shared =
            match (binding.type_, rest) with
            | Some previous, { Parse.type_ = Some next; _ } :: _
              when previous == next ->
                Some (previous, type_)
            | _ -> None
          in
          bind_group inner shared rest
        in
        match (binding.local, binding.pattern) with
        | Some declaration, _ -> (
            match local with
            | Some elaborate -> bind_group (elaborate ctx declaration) None rest
            | None ->
                let token =
                  match declaration with
                  | Local_open { token; _ } | Local_let (token, _) -> token
                in
                Session.unsupported e token "a declaration in this telescope")
        | None, Some { form = Parse.Named (_, inner); _ } ->
            let type_ = annotation inner.first in
            continue_with_type
              (bind_one ctx (Operators.binder_spelling e inner.first) type_)
              type_
        | None, Some pattern when not patterns ->
            Session.unsupported e pattern.first
              "a pattern in a parameter telescope"
        | None, Some pattern ->
            (* [((a , b) : T)] and [(p@(a , b) : T)]: one parameter, and names
             for its parts that are definitions inside the module. *)
            let type_ = annotation pattern.first in
            let inner =
              bind_one ctx
                (match binding.names with
                | name :: _ -> Operators.binder_spelling e name
                | [] -> "_")
                type_
            in
            let private_ = e.private_ and defined = e.defined in
            e.private_ <- true;
            e.defined <- [];
            Binders.bind_pattern e inner
              (Operators.tree_of ~sections:false e inner pattern)
              (Term.Var 0) type_;
            let inner = Context.hide e.defined inner in
            e.private_ <- private_;
            e.defined <- defined;
            continue_with_type inner type_
        | None, None -> (
            match (binding.type_, binding.names) with
            | Some annotation, [ name ]
              when Option.is_some local && Option.is_none shared
                   && (annotation.form <> Parse.Underscore
                      || (not e.core.level_universe)
                      || Option.is_some (Session.builtin e "AGDATCMINFERTYPE"))
              ->
                Term.set_origin e.core name;
                let body, type_ =
                  Session.erased_position e true (fun () ->
                      let body, _ = Expression.check_type e ctx annotation in
                      (body, Session.eval e ctx body))
                in
                let reflect =
                  Option.is_some (Session.builtin e "AGDATCMINFERTYPE")
                in
                let written =
                  if
                    reflect
                    || Option.is_some e.generalizing
                    || binding.visibility <> Parse.Explicit
                    || e.core.call_inference <> Term.Unique
                  then None
                  else
                    match annotation.form with
                    | Parse.Ident | Parse.Raw_app _ ->
                        relation_domain e ctx body type_
                    | _ -> None
                in
                let inner =
                  bind_one ?written ctx (Operators.binder_spelling e name) type_
                in
                (* Reflection may be imported after the module header. *)
                e.parameter_domains <-
                  (inner.env, { Term.env = ctx.env; body })
                  :: e.parameter_domains;
                continue_with_type inner type_
            | Some _, first :: _ ->
                let type_ = annotation first in
                let inner =
                  List.fold_left
                    (fun ctx name ->
                      bind_one ctx (Operators.binder_spelling e name) type_)
                    ctx binding.names
                in
                continue_with_type inner type_
            | None, _ ->
                let inner =
                  List.fold_left
                    (fun ctx name ->
                      Term.set_origin e.core name;
                      (* An inferred domain is a type. Like a written
                         annotation it can depend on erased parameters. *)
                      let body = Context.fresh_meta e.core ctx in
                      let type_ = Session.eval e ctx body in
                      let inner =
                        bind_one ctx (Operators.binder_spelling e name) type_
                      in
                      if Option.is_some local then
                        e.parameter_domains <-
                          (inner.env, { Term.env = ctx.env; body })
                          :: e.parameter_domains;
                      inner)
                    ctx binding.names
                in
                bind_group inner None rest
            | Some _, [] -> bind_group ctx None rest))
  in
  (* Keep direct binding for simple datatype parameters such as [n : Nat].
     Applied domains such as [c : C _ _] need the constraints from the
     whole parameter list before choosing their hidden arguments. *)
  let needs_inference (index, _) =
    let variable = e.session.generalizables.(index) in
    match variable.Session.variable_type.form with
    | Parse.Ident -> false
    | _ -> true
  in
  (* A mixed record telescope may still have to infer the carrier of a
     generalized variable. Bind closed named domains directly instead.
     Instance goals waiting for an untyped parameter then keep the same
     context as the fields that will determine its type. *)
  let infer_mixed =
    lazy
      (Option.is_some signature
      && List.exists
           (fun ((index, _) as entry) ->
             needs_inference entry
             || dependencies e ctx e.session.generalizables.(index) <> [])
           found)
  in
  (* A trailing pattern needs its projections in the final telescope.
     When all generalized variables already occur in the typed prefix,
     infer that prefix first and bind the pattern in the resulting scope. *)
  let prefix, trailing =
    if infer_generalized && patterns && found <> [] && Option.is_none signature
    then
      match List.rev params with
      | ({ Parse.pattern = Some _; type_ = Some ty; local = None; _ } as last)
        :: (_ :: _ as reversed) ->
          let bound =
            List.concat_map
              (fun (p : Parse.binding) -> List.map (Session.text e) p.names)
              reversed
          in
          if Generalization.generalized e ctx bound ty [] = [] then
            (List.rev reversed, [ last ])
          else (params, [])
      | _ -> (params, [])
    else (params, [])
  in
  match (found, prefix) with
  | [], _ -> bind_group ctx None params
  | _, { names = token :: _; _ } :: _
    when (infer_generalized || Option.is_some signature
         || (data_parameters && List.exists needs_inference found))
         && List.for_all
              (fun (binding : Parse.binding) ->
                binding.local = None && binding.pattern = None
                && (binding.type_ <> None || Lazy.force infer_mixed))
              prefix ->
      (* A parameter such as [Reflexive R] can equate the types of the
         arguments of [R] before they become module parameters. *)
      let mark = Term.meta_count e.core in
      let scope =
        Generalization.new_scope ~telescope_aliases:aliases ~mark ctx token
      in
      let previous = e.generalizing in
      e.generalizing <- Some scope;
      let inner = bind_group ctx None prefix in
      let tail =
        match signature with
        | Some type_ -> fst (Expression.check_type e inner type_)
        | None -> Term.Sort (Term.Omega 0)
      in
      Metas.finish_declaration ~defer:true e mark;
      e.generalizing <- previous;
      let rec wrap level binders types tail =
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
              wrap level binders types (Term.Pi (binder, domain, tail))
          | _ -> raise (Term.Internal "module parameter telescope")
      in
      let telescope = wrap inner.Context.level inner.binders inner.types tail in
      let telescope, _ = Generalization.generalize e ctx scope telescope in
      let rec bind_telescope (ctx : Session.ctx) telescope =
        Term.tick e.core;
        match Eval.force e.core telescope with
        | Term.VPi (binder, domain, body) ->
            let spelling = if binder.Term.name = "_" then "" else binder.name in
            let inner = Session.bind e ctx spelling binder domain in
            let rest =
              Eval.instantiate e.core body (Term.VRigid (ctx.level, []))
            in
            bind_telescope inner rest
        | Term.VSort _ -> ctx
        | _ -> raise (Term.Internal "generalized parameter telescope")
      in
      let inner = bind_telescope ctx (Session.eval e ctx telescope) in
      bind_group inner None trailing
  | _, _ ->
      let bound = ref [] in
      let outer =
        List.fold_left
          (fun ctx (index, _) -> bind_generalized e ctx aliases bound index)
          ctx found
      in
      bind_group outer None params
