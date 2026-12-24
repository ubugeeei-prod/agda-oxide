let share_annotation = Expression_context.share_annotation
let pending_interval_argument = Lambda_waits.pending_interval_argument
let annotation_type = Expression_binders.annotation_type
let postpone_lambda = Expression_waiting.postpone_lambda

(* What stays the same from one name of a lambda to the next. *)
type lambda = {
  rules : Expression_context.checker;
  token : int;
  body : Parse.expr;
  continuation : (Session.ctx -> Term.value -> Term.term) option;
      (** Checks the body in place of [rules]. *)
}

(* Agda's [TacticAttributeNotAllowed]: only a function type's binders take
   a tactic. One on an explicit or instance binder is ignored first. *)
let refuse_tactic e (name : Operators.bound_name) =
  match Metas.hidden_tactic e name.visibility name.tactic with
  | None -> ()
  | Some (tactic : Parse.expr) ->
      Session.fail e tactic.first "The @tactic attribute is not allowed here"

(* [λ {A = X} → …] binds the hidden argument named [A]. Any other pattern
   takes the argument apart. *)
let argument_or_pattern e (name : Operators.bound_name) =
  match name.pattern with
  | Some { Parse.form = Parse.Named (argument, _); _ } ->
      (Some (Session.text e argument), None)
  | pattern -> (None, pattern)

let bind_name e ctx spelling binder domain =
  Session.bind e ctx (if spelling = "_" then "" else spelling) binder domain

let check_modalities e (name : Operators.bound_name) (binder : Term.binder) =
  if
    Option.is_some name.quantity
    && Parse.is_erased name.quantity <> binder.erased
  then
    Session.fail e name.token
      (if binder.erased then
         "[WrongQuantityInLambda] an unrestricted lambda binder cannot bind an \
          erased argument"
       else
         "[WrongQuantityInLambda] an erased lambda binder for an argument that \
          is not erased");
  if Parse.is_flat name.quantity && not binder.flat then
    Session.fail e name.token
      "[WrongCohesionInLambda] a flat lambda binder for an argument that is \
       not flat";
  if name.irrelevant && not binder.irrelevant then
    Session.fail e name.token
      "[WrongIrrelevanceInLambda] an irrelevant lambda binder cannot bind a \
       relevant argument"

(* Check a lambda one name at a time. [shared] is the annotation of the
   previous name with its type, when this name has the same one. *)
let rec check_names lambda ~shared e (ctx : Session.ctx) names expected =
  match names with
  | [] -> (
      match lambda.continuation with
      | None -> lambda.rules.check e ctx lambda.body expected
      | Some continuation -> continuation ctx expected)
  | (name : Operators.bound_name) :: rest -> (
      refuse_tactic e name;
      let argument, pattern = argument_or_pattern e name in
      let cannot_have type_ =
        Session.fail e name.token
          ("a lambda cannot have the type " ^ Session.show e ctx type_)
      in
      match Eval.force e.Session.core expected with
      | Term.VPi (binder, domain, closure)
        when binder.visibility = name.visibility
             && Option.fold ~none:true ~some:(String.equal binder.name) argument
        ->
          check_modalities e name binder;
          check_name lambda ~shared e ctx name pattern rest binder domain
            closure
      | Term.VPi (binder, domain, closure)
        when binder.visibility <> Term.Explicit ->
          let inner = Session.bind e ctx "" binder domain in
          let codomain =
            Eval.instantiate e.core closure (Term.VRigid (ctx.level, []))
          in
          Term.Lam (binder, check_names lambda ~shared e inner names codomain)
      | Term.VPi _ ->
          Session.fail e name.token
            "this binder is hidden but the expected argument is not"
      | Term.VBlocked (_, _, blocker)
        when blocker >= 0
             && (Instances.resolve_blocker e blocker
                || name.visibility = Term.Explicit
                   && Metas.function_clause e ctx blocker expected) ->
          check_names lambda ~shared e ctx names expected
      | Term.VFlex _ as flexible -> (
          (* The function type exposes the argument label. [check_name]
             binds the spelling on the right of the equals sign. *)
          let label = Option.value argument ~default:name.spelling in
          let binder =
            {
              (Term.explicit label) with
              visibility = name.visibility;
              erased = Parse.is_erased name.quantity;
              flat = Parse.is_flat name.quantity;
            }
          in
          match Metas.refine_to_function e ctx name.token binder flexible with
          | Some expected -> check_names lambda ~shared e ctx names expected
          | None -> cannot_have flexible)
      | other -> (
          match Session.path_type e other with
          | None -> cannot_have other
          | Some (_, family, left, right) ->
              if name.annotation <> None then
                Session.fail e name.token
                  ("a lambda with a typed binder is a function, but the \
                    expected type is the path type " ^ Session.show e ctx other
                  );
              if
                name.visibility <> Term.Explicit
                || name.irrelevant || Option.is_some argument
                || Option.is_some pattern
              then
                Session.fail e name.token
                  "a path lambda binds one explicit interval variable";
              check_path_name lambda ~shared e ctx name rest family left right))

(* Bind [name] as the interval variable of a path between [left] and
   [right]. *)
and check_path_name lambda ~shared e ctx (name : Operators.bound_name) rest
    family left right =
  let binder = Term.explicit name.spelling in
  let inner =
    bind_name e ctx name.spelling binder (Session.interval_type e name.token)
  in
  let target = Eval.apply e.core family (Term.VRigid (ctx.level, [])) in
  let body = check_rest lambda ~shared e inner rest target in
  Expression_boundaries.path_boundary e ctx name.token family body left right;
  Term.Lam (binder, body)

(* Bind [name] as the argument of a function type. *)
and check_name lambda ~shared e ctx (name : Operators.bound_name) pattern rest
    (binder : Term.binder) domain closure =
  let shared =
    match name.annotation with
    | None -> None
    | Some annotation ->
        let written =
          match shared with
          | Some (previous, written) when previous == annotation -> written
          | _ -> annotation_type lambda.rules e ctx annotation
        in
        Session.unify e ctx name.token written domain;
        share_annotation annotation written rest
  in
  Sizes.require_inhabited_domain e ctx lambda.token domain;
  let bound = { binder with name = name.spelling } in
  let inner = bind_name e ctx name.spelling bound domain in
  let codomain =
    Eval.instantiate e.core closure (Term.VRigid (ctx.level, []))
  in
  let body =
    match pattern with
    | None -> check_rest lambda ~shared e inner rest codomain
    | Some pattern ->
        if name.irrelevant || binder.irrelevant then
          Session.unsupported e name.token
            "an irrelevant pattern in a lambda binder";
        Binders.scoped_pattern ~lambda:true e inner pattern domain (fun inner ->
            check_names lambda ~shared e inner rest codomain)
  in
  Term.Lam (bound, body)

(* Check [λ i j k → t] like [λ i → λ j k → t]. A later
   operand may determine the dimension of the entire tail. *)
and check_rest lambda ~shared e inner rest target =
  match rest with
  | first :: more
    when Operators.is_plain_name first
         && Options.cubical e.Session.options <> `None
         && Option.is_none lambda.continuation
         && tail_can_wait lambda e inner first more target
         && List.for_all
              (fun name ->
                Term.tick e.core;
                Operators.is_plain_name name)
              more ->
      let body = lambda.body in
      let binding : Parse.binding =
        {
          visibility = Explicit;
          names = List.map (fun name -> name.Operators.token) rest;
          type_ = None;
          irrelevant = false;
          erasure = None;
          tactic = None;
          pattern = None;
          local = None;
        }
      in
      let tail : Parse.expr =
        {
          first = first.token;
          last = body.last;
          form = Lambda ([ binding ], body);
        }
      in
      postpone_lambda e inner tail target
  | _ -> check_names lambda ~shared e inner rest target

and tail_can_wait lambda e inner (first : Operators.bound_name) more target =
  match Eval.force e.core target with
  | Term.VFlex _ -> true
  | type_ when more = [] && Option.is_some (Session.path_type e type_) -> (
      (* A grouped [λ p i → f (p i)] needs the same check as
         [λ p → λ i → f (p i)]. Its result is already a path,
         but a later operand can decide whether [p] is one too. *)
      match lambda.body.form with
      | Parse.Raw_app ({ form = Parse.Ident; _ } :: args) ->
          let pending =
            pending_interval_argument e inner (Session.text e first.token)
          in
          pending lambda.body || List.exists pending args
      | _ -> false)
  | _ -> false

let check rules ?continuation e ctx token names body expected =
  check_names
    { rules; token; body; continuation }
    ~shared:None e ctx names expected

let rec infer_names lambda ~shared e (ctx : Session.ctx) names =
  let { rules; token; body; _ } = lambda in
  match names with
  | [] -> (
      (* Agda checks the body against a new metavariable, which inserts the
         trailing hidden and instance arguments of a name or application. *)
      let term, type_ = rules.infer e ctx body in
      match body.form with
      | Parse.Ident | Parse.Raw_app _ -> Heads.insert_implicit e ctx term type_
      | _ -> (term, type_))
  | (name : Operators.bound_name) :: rest ->
      refuse_tactic e name;
      Term.set_origin e.Session.core name.token;
      let domain, shared =
        match name.annotation with
        | Some annotation ->
            let domain =
              match shared with
              | Some (previous, domain) when previous == annotation -> domain
              | _ -> annotation_type rules e ctx annotation
            in
            (domain, share_annotation annotation domain rest)
        | None -> (Session.eval e ctx (Context.fresh_meta e.core ctx), None)
      in
      Sizes.require_inhabited_domain e ctx token domain;
      let binder =
        {
          (Term.explicit name.spelling) with
          visibility = name.visibility;
          irrelevant = name.irrelevant;
          erased = Parse.is_erased name.quantity;
          flat = Parse.is_flat name.quantity;
        }
      in
      let inner = bind_name e ctx name.spelling binder domain in
      let argument, pattern = argument_or_pattern e name in
      let binder =
        match argument with
        | Some argument -> { binder with name = argument }
        | None -> binder
      in
      let body_term, body_type =
        match pattern with
        | None -> infer_names lambda ~shared e inner rest
        | Some pattern ->
            if binder.irrelevant then
              Session.unsupported e name.token
                "an irrelevant pattern in a lambda binder";
            Binders.scoped_pattern ~lambda:true e inner pattern domain
              (fun inner -> infer_names lambda ~shared e inner rest)
      in
      let codomain =
        { Term.env = ctx.env; body = Binders.lambda_codomain e inner body_type }
      in
      (Term.Lam (binder, body_term), Term.VPi (binder, domain, codomain))

let infer rules e ctx token names body =
  infer_names
    { rules; token; body; continuation = None }
    ~shared:None e ctx names

(* Infer a transported lambda before inserting hidden arguments. *)
let check_operand (rules : Expression_context.checker) (e : Session.state) ctx
    tree expected =
  let hidden (expr : Parse.expr) =
    match expr.form with
    | Parse.Paren
        { form = Parse.Lambda ({ visibility = Implicit; _ } :: _, _); _ } ->
        true
    | _ -> false
  in
  let transport = function
    | Mixfix.Leaf { Parse.form = Parse.Paren call; _ } -> (
        match call.form with
        | Parse.Raw_app
            [ { form = Parse.Ident; _ }; { form = Parse.Underscore; _ }; _; fn ]
          ->
            hidden fn
        | _ -> false)
    | Mixfix.Apply
        ( Mixfix.Leaf { form = Parse.Ident; _ },
          [ Mixfix.Leaf { form = Parse.Underscore; _ }; _; Mixfix.Leaf fn ] ) ->
        hidden fn
    | _ -> false
  in
  let implicit = function
    | Term.VPi ({ visibility = Term.Implicit; _ }, _, _) -> true
    | _ -> false
  in
  if transport tree && implicit (Eval.force e.core expected) then (
    let term, inferred = rules.infer_tree e ctx tree in
    Session.unify e ctx (Operators.tree_token e tree) inferred expected;
    term)
  else
    match Heads.pending_macro e ctx tree expected with
    | Some atom -> postpone_lambda ~tree e ctx atom expected
    | None ->
        Heads.await_use e ctx tree expected;
        rules.check_tree ~as_operand:true e ctx tree expected
